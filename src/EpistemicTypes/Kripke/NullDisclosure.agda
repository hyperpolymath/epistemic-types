{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Observational Null Disclosure (OND), restated, with a proved link to the
-- grades `Blind` and `ClassBlind` of Kripke/Socratic.agda.
--
-- Part 1 restates the definition `is-OND` of absolute-zero
-- (proofs/agda/OND.agda at 00ae6fb462ebf50866eac9821f9b61bc8a72f307) with
-- builtins only.  The restatement was made by hand.  This repository does
-- not import absolute-zero, and no tool compares the two texts.
--
-- Part 2 reads an operation as a query on the input (secret , public).
-- For every recovery of that query:
--   * a declared model `O` is OND exactly when the view `mapMaybe O` is
--     noninterferent;
--   * `Blind` is OND under every model, and OND under the model that shows
--     the whole execution gives `Blind` back;
--   * `ClassBlind` for a class that contains `mapMaybe O` gives OND under `O`.
--
-- Not claimed: OND-2 to OND-6 of absolute-zero; any composition of
-- operations; a persistent observer; a machine check that Part 1 equals the
-- original text.
module EpistemicTypes.Kripke.NullDisclosure where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import EpistemicTypes.EchoBridge using (Retention; Impossible)
open import EpistemicTypes.PartialRecovery using (withDefault)
open import EpistemicTypes.QueryRecovery using (QueryRecovery; mapMaybe)
open import EpistemicTypes.ObserverSafety
  using (ObservationNI; releaseInvariantToNI; niToReleaseInvariant)
open import EpistemicTypes.Kripke.Socratic
  using (ViewClass; Blind; ClassBlind; transparent→blind)

private
  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  justInjective : {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  justInjective {x = x} = cong (withDefault x)

----------------------------------------------------------------------
-- Part 1.  The restatement.

Memory : Set
Memory = Nat → Nat

output-cell : Nat
output-cell = 2

-- Inject (secret, public): cell 0 is the secret, cell 1 is the public
-- input, and the output cell and the rest start at 0.
inj : Nat → Nat → Memory
inj s p zero          = s
inj s p (suc zero)    = p
inj s p (suc (suc _)) = 0

record Op : Set where
  constructor mkOp
  field
    step : Memory → Memory
    time : Memory → Nat

record Exec : Set where
  constructor mkExec
  field
    out  : Nat
    time : Nat

run : Op → Nat → Nat → Exec
run o s p = mkExec (Op.step o (inj s p) output-cell) (Op.time o (inj s p))

-- OND-1: the definition, relative to a declared observation model `O`.
is-OND : {Obs : Set} → (Exec → Obs) → Op → Set
is-OND O o = ∀ (s1 s2 pub : Nat) → O (run o s1 pub) ≡ O (run o s2 pub)

O-out : Exec → Nat
O-out = Exec.out

O-time : Exec → Nat
O-time = Exec.time

O-all : Exec → Σ Nat (λ _ → Nat)
O-all e = Exec.out e , Exec.time e

----------------------------------------------------------------------
-- Part 2.  The link to the safety grades.

-- An input is a pair (secret , public).
Input : Set
Input = Σ Nat (λ _ → Nat)

-- The operation as a query on its input.
exec : Op → Input → Exec
exec o x = run o (fst x) (snd x)

-- Two inputs are related when their public parts are equal.
SamePublic : Input → Input → Set
SamePublic x z = snd x ≡ snd z

private
  agree : (o : Op) {Obs : Set} (O : Exec → Obs) → is-OND O o →
    (x z : Input) → SamePublic x z → O (exec o x) ≡ O (exec o z)
  agree o O ond (s1 , pub) (s2 , .pub) refl = ond s1 s2 pub

  whole : (o : Op) → is-OND O-all o →
    (x z : Input) → SamePublic x z → exec o x ≡ exec o z
  whole o ond x z same =
    cong (λ pair → mkExec (fst pair) (snd pair)) (agree o O-all ond x z same)

module _ (o : Op) {B R : Set} {C : Retention Input B R}
         (rec : QueryRecovery C (exec o)) where

  -- A declared model is OND exactly when its view is noninterferent.
  ond→ni : {Obs : Set} (O : Exec → Obs) →
    is-OND O o → ObservationNI rec (mapMaybe O) SamePublic
  ond→ni O ond {x} {z} related =
    releaseInvariantToNI rec (mapMaybe O) SamePublic
      (λ {u} {v} same → cong just (agree o O ond u v same)) {x} {z} related

  ni→ond : {Obs : Set} (O : Exec → Obs) →
    ObservationNI rec (mapMaybe O) SamePublic → is-OND O o
  ni→ond O ni s1 s2 pub = justInjective
    (niToReleaseInvariant rec (mapMaybe O) SamePublic ni {s1 , pub} {s2 , pub} refl)

  -- Blind is OND under every observation model.
  blind→ond : Blind rec SamePublic → {Obs : Set} (O : Exec → Obs) → is-OND O o
  blind→ond blind O = ni→ond O (blind (mapMaybe O))

  -- OND under the model that shows the whole execution gives Blind back.
  ond-all→blind : is-OND O-all o → Blind rec SamePublic
  ond-all→blind ond = transparent→blind rec SamePublic
    (λ {x} {z} related →
      releaseInvariantToNI rec (λ result → result) SamePublic
        (λ {u} {v} same → cong just (whole o ond u v same)) {x} {z} related)

  -- A class-level claim gives OND for each model whose view is in the class.
  classBlind→ond : (𝒞 : ViewClass Exec) {Obs : Set} (O : Exec → Obs) →
    𝒞 (mapMaybe O) → ClassBlind 𝒞 rec SamePublic → is-OND O o
  classBlind→ond 𝒞 O member classBlind = ni→ond O (classBlind (mapMaybe O) member)

----------------------------------------------------------------------
-- Part 3.  Every operation has a recovery, so Part 2 is not empty.

-- The public input is visible and the secret is the residue.
split : Retention Input Nat Nat
Retention.observe split = snd
Retention.retain split = fst
Retention.Cert split _ _ = ⊤
Retention.sound split _ = tt

execRecovery : (o : Op) → QueryRecovery split (exec o)
QueryRecovery.answer (execRecovery o) pub s = just (run o s pub)
QueryRecovery.adequate (execRecovery o) x = refl

-- The operation that does nothing is Blind.
skip-op : Op
skip-op = mkOp (λ m → m) (λ _ → 0)

skipBlind : Blind (execRecovery skip-op) SamePublic
skipBlind = ond-all→blind skip-op (execRecovery skip-op) (λ s1 s2 pub → refl)

-- An operation that changes no state and takes a time equal to the secret.
leaky-cno : Op
leaky-cno = mkOp (λ m → m) (λ m → m 0)

-- A declared model that omits the time accepts it.
leakyOutOND : is-OND O-out leaky-cno
leakyOutOND s1 s2 pub = refl

private
  zeroNotOne : 0 ≡ 1 → Impossible
  zeroNotOne ()

-- It is not OND for the time model, so it is not Blind.
leakyNotTimeOND : is-OND O-time leaky-cno → Impossible
leakyNotTimeOND ond = zeroNotOne (ond 0 1 0)

leakyNotBlind : Blind (execRecovery leaky-cno) SamePublic → Impossible
leakyNotBlind blind =
  leakyNotTimeOND (blind→ond leaky-cno (execRecovery leaky-cno) blind O-time)

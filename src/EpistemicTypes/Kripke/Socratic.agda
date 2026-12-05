{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- The Socratic standpoint.  A standpoint knows THAT something observes it,
-- knows that it cannot say WHICH view that is, and so must be safe against
-- every view.
--
-- Part 1 is modal.  Every residual frame is Euclidean, so axiom 5 holds
-- there: what the standpoint does not know, it knows that it does not know.
-- On the three-world model of Kripke.Residual, read a world as "who watches
-- me": the standpoint knows that some observer is present, and for each
-- candidate it knows that it has not identified that candidate.
--
-- Part 2 turns that ignorance into two safety grades over ObserverSafety.
-- Blind is noninterference against every view.  ClassBlind is
-- noninterference against a declared class of views.  Blind is equivalent to
-- noninterference against the transparent view, and it implies ClassBlind
-- for every class.  A class that contains the transparent view gives Blind
-- back.  The class of constant views is safe for every recovery, so a
-- class-level claim is only as strong as its declared class.
--
-- Not claimed: Holds is not factive (a residual frame need not be
-- reflexive); nothing here counts or identifies observers; nothing here
-- covers an observer that persists across observations.  The declared
-- observation model of absolute-zero's OND is cited in
-- docs/socratic-standpoint.adoc as a documentary link, not as an import.
module EpistemicTypes.Kripke.Socratic where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (tt)
open import EpistemicTypes.EchoBridge using (Retention; Impossible)
open import EpistemicTypes.QueryRecovery using (QueryRecovery)
open import EpistemicTypes.ObserverSafety
open import EpistemicTypes.ObserverSafetyExamples
  using (privateRecovery; LowRelated; noTransparentNI)
open import EpistemicTypes.Kripke.Frame
open import EpistemicTypes.Kripke.Residual

private
  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

----------------------------------------------------------------------
-- Part 1.  Negative introspection at a residual standpoint.

-- Accessibility ignores the base world, so every residual frame is Euclidean.
residual-euclidean : {W' O' : Set} (obs : W' → O') (r : O') (Ev : W' → Set) →
  Euclidean (residualFrame obs r Ev)
residual-euclidean obs r Ev _ _ candidate = candidate

-- "I know that I do not know": axiom 5 for Holds.
knows-not-knowing : {W' O' : Set} (obs : W' → O') (r : O') (Ev : W' → Set)
  (P : W' → Set) (w : W') →
  ¬ Holds obs r Ev P w → Holds obs r Ev (λ w' → ¬ Holds obs r Ev P w') w
knows-not-knowing obs r Ev P w =
  Five (residualFrame obs r Ev) (residual-euclidean obs r Ev) tt P w

-- The Socratic standpoint on the three-world model: it knows an observer is
-- present, and it knows of each candidate that it has not identified it.
socratic : ∀ w → Σ (Holds observe seen E Present w)
  (λ _ → ∀ x → Holds observe seen E (λ w' → ¬ Holds observe seen E (Is x) w') w)
socratic w = presence w ,
  (λ x → knows-not-knowing observe seen E (Is x) w (no-identification x w))

----------------------------------------------------------------------
-- Part 2.  Two safety grades for a view the standpoint cannot inspect.

-- A declared class of views of a recovery result.
ViewClass : Set → Set₁
ViewClass T = {O' : Set} → (Maybe T → O') → Set

-- Blind: noninterference against every view.  It quantifies over every
-- observation type, so it lives in Set₁.
Blind : {A B R T : Set} {C : Retention A B R} {q : A → T} →
  QueryRecovery C q → (A → A → Set) → Set₁
Blind {T = T} rec Rel = {O' : Set} (see : Maybe T → O') → ObservationNI rec see Rel

-- ClassBlind: noninterference against each view in a declared class.
ClassBlind : {A B R T : Set} {C : Retention A B R} {q : A → T} →
  ViewClass T → QueryRecovery C q → (A → A → Set) → Set₁
ClassBlind {T = T} 𝒞 rec Rel =
  {O' : Set} (see : Maybe T → O') → 𝒞 see → ObservationNI rec see Rel

-- The transparent view is the worst case: Blind is equivalent to it.
blind→transparent : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (rec : QueryRecovery C q) (Rel : A → A → Set) →
  Blind rec Rel → ObservationNI rec (λ result → result) Rel
blind→transparent rec Rel blind = blind (λ result → result)

transparent→blind : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (rec : QueryRecovery C q) (Rel : A → A → Set) →
  ObservationNI rec (λ result → result) Rel → Blind rec Rel
transparent→blind rec Rel ni see {x} {z} related = cong see (ni {x} {z} related)

-- So an unknown view forces the query to respect the hidden relation.
blindForcesQueryAgreement : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (rec : QueryRecovery C q) (Rel : A → A → Set) →
  Blind rec Rel → ∀ {x z} → Rel x z → q x ≡ q z
blindForcesQueryAgreement rec Rel blind =
  transparentNIForcesQueryAgreement rec Rel (blind→transparent rec Rel blind)

-- Blind is the stronger grade: it gives ClassBlind for every class.
blind→classBlind : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (𝒞 : ViewClass T) (rec : QueryRecovery C q) (Rel : A → A → Set) →
  Blind rec Rel → ClassBlind 𝒞 rec Rel
blind→classBlind 𝒞 rec Rel blind see _ = blind see

-- A class that contains the transparent view gives Blind back.
classBlind→blind : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (𝒞 : ViewClass T) (rec : QueryRecovery C q) (Rel : A → A → Set) →
  𝒞 (λ result → result) → ClassBlind 𝒞 rec Rel → Blind rec Rel
classBlind→blind 𝒞 rec Rel member classBlind =
  transparent→blind rec Rel (classBlind (λ result → result) member)

-- The grades are strictly apart.  A constant view shows nothing, so every
-- recovery is safe against the class of constant views, for every relation.
Constant : {T : Set} → ViewClass T
Constant {T} see = (result result' : Maybe T) → see result ≡ see result'

constantClassBlind : {A B R T : Set} {C : Retention A B R} {q : A → T}
  (rec : QueryRecovery C q) (Rel : A → A → Set) → ClassBlind Constant rec Rel
constantClassBlind rec Rel see constant _ = constant _ _

-- The private-bit recovery of ObserverSafetyExamples is ClassBlind for the
-- constant class by the lemma above, and it is not Blind.
privateNotBlind : Blind privateRecovery LowRelated → Impossible
privateNotBlind blind =
  noTransparentNI (blind→transparent privateRecovery LowRelated blind)

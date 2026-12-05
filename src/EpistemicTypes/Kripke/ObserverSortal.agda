{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- An observer sortal: a criterion of identity and a principle of counting
-- for the observers of a frame.
--
-- A frame says what each standpoint can tell apart.  It does not say how
-- many observers there are.  Two standpoints with equal views can be one
-- observer that is presented twice, or two observers.  The sortal settles
-- this with a declared identity token: two standpoints are the same
-- observer exactly when their tokens are equal.
--
-- Identity implies equal views (the field `coherent`).  The converse is
-- not a theorem: on one frame with two standpoints and equal views, one
-- sortal counts two observers and another sortal counts one.  So the count
-- comes from the declared tokens, not from the views.
--
-- "Sortal" follows invariant-path ADR-0001; see docs/socratic-standpoint.adoc.
-- Not claimed: that a token is honest or unforgeable; any count beyond two
-- presentations; any link to programs or to a persistent observer.
module EpistemicTypes.Kripke.ObserverSortal where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import EpistemicTypes.EchoBridge using (Impossible)
open import EpistemicTypes.PartialRecovery using (Decision; yes; no)
open import EpistemicTypes.Kripke.Frame using (Frame)

private
  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl p = p

-- The weight of two presentations: 1 when they are one thing, else 2.
weightOf : {A : Set} → Decision A → Nat
weightOf (yes _) = 1
weightOf (no _)  = 2

weightOf-yes : {A : Set} (d : Decision A) → A → weightOf d ≡ 1
weightOf-yes (yes _) _ = refl
weightOf-yes (no n)  a with n a
... | ()

weightOf-no : {A : Set} (d : Decision A) → (A → Impossible) → weightOf d ≡ 2
weightOf-no (yes a) n with n a
... | ()
weightOf-no (no _)  _ = refl

-- Two standpoints have equal views when each cannot tell apart exactly what
-- the other cannot tell apart.
ViewEquivalent : {K W : Set} (F : Frame K W) → K → K → Set
ViewEquivalent {W = W} F κ κ' =
  Σ ((w w' : W) → Frame._∼[_]_ F w κ w' → Frame._∼[_]_ F w κ' w')
    (λ _ → (w w' : W) → Frame._∼[_]_ F w κ' w' → Frame._∼[_]_ F w κ w')

record ObserverSortal {K W : Set} (F : Frame K W) : Set₁ where
  open Frame F
  field
    Token    : Set
    token    : K → Token
    decide   : (t t' : Token) → Decision (t ≡ t')
    -- One observer has one view.
    coherent : ∀ {κ κ'} → token κ ≡ token κ' → ∀ {w w'} → w ∼[ κ ] w' → w ∼[ κ' ] w'

  -- The criterion of identity.
  Same : K → K → Set
  Same κ κ' = token κ ≡ token κ'

  same-refl : ∀ κ → Same κ κ
  same-refl _ = refl

  same-sym : ∀ {κ κ'} → Same κ κ' → Same κ' κ
  same-sym = sym

  same-trans : ∀ {κ₀ κ₁ κ₂} → Same κ₀ κ₁ → Same κ₁ κ₂ → Same κ₀ κ₂
  same-trans = trans

  -- Identity implies equal views.
  same→view : ∀ {κ κ'} → Same κ κ' → ViewEquivalent F κ κ'
  same→view s = (λ _ _ r → coherent s r) , (λ _ _ r → coherent (sym s) r)

  -- The principle of counting, for two presentations.
  weight : K → K → Nat
  weight κ κ' = weightOf (decide (token κ) (token κ'))

  -- One observer that is presented twice has weight 1.
  same-weight : ∀ {κ κ'} → Same κ κ' → weight κ κ' ≡ 1
  same-weight {κ} {κ'} s = weightOf-yes (decide (token κ) (token κ')) s

  doubling-adds-nothing : ∀ κ → weight κ κ ≡ 1
  doubling-adds-nothing κ = same-weight (same-refl κ)

  -- Two observers have weight 2.
  distinct-weight : ∀ {κ κ'} → (Same κ κ' → Impossible) → weight κ κ' ≡ 2
  distinct-weight {κ} {κ'} n = weightOf-no (decide (token κ) (token κ')) n

----------------------------------------------------------------------
-- Equal views do not make two observers one.

-- Two standpoints over one world.  Their views are equal.
twins : Frame Bool ⊤
twins = record { _∼[_]_ = λ _ _ _ → ⊤ }

twins-view-equal : ViewEquivalent twins false true
twins-view-equal = (λ _ _ r → r) , (λ _ _ r → r)

decideBool : (t t' : Bool) → Decision (t ≡ t')
decideBool false false = yes refl
decideBool false true  = no (λ ())
decideBool true  false = no (λ ())
decideBool true  true  = yes refl

decideUnit : (t t' : ⊤) → Decision (t ≡ t')
decideUnit tt tt = yes refl

-- One sortal declares two tokens: the twins are two observers.
twoObservers : ObserverSortal twins
twoObservers = record
  { Token = Bool ; token = λ κ → κ ; decide = decideBool ; coherent = λ _ r → r }

-- Another sortal declares one token: the twins are one observer.
oneObserver : ObserverSortal twins
oneObserver = record
  { Token = ⊤ ; token = λ _ → tt ; decide = decideUnit ; coherent = λ _ r → r }

twins-not-same : ObserverSortal.Same twoObservers false true → Impossible
twins-not-same ()

-- The same frame, the same views, and two different counts.
counted-as-two : ObserverSortal.weight twoObservers false true ≡ 2
counted-as-two = refl

counted-as-one : ObserverSortal.weight oneObserver false true ≡ 1
counted-as-one = refl

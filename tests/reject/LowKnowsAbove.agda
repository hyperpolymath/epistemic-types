{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

module LowKnowsAbove where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import EpistemicTypes.Kripke.Frame
open import EpistemicTypes.Kripke.Observers

control : Box twoRanks high (λ u → u mine ≡ true) (λ _ → true)
control = above-knows-mine (λ _ → true)

-- EXPECTED-REJECTION
-- Must fail: the low rank does not see the high cell, so it cannot know it.
forged : Box twoRanks low (λ u → u theirs ≡ true) (λ _ → true)
forged u r = refl

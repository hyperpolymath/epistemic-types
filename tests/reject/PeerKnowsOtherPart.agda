{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

module PeerKnowsOtherPart where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import EpistemicTypes.Kripke.Frame
open import EpistemicTypes.Kripke.Observers

control : Box (peerFrame {Bool} {Bool}) left (λ u → fst u ≡ true) (true , true)
control = left-knows-own (true , true)

-- EXPECTED-REJECTION
-- Must fail: the left role sees the first part only, so it cannot know the
-- second part.
forged : Box (peerFrame {Bool} {Bool}) left (λ u → snd u ≡ true) (true , true)
forged u r = refl

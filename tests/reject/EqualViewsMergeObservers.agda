{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

module EqualViewsMergeObservers where

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Equality using (refl)
open import EpistemicTypes.Kripke.ObserverSortal

control : ViewEquivalent twins false true
control = twins-view-equal

-- EXPECTED-REJECTION
-- Must fail: equal views do not make two observers one; the declared tokens
-- differ.
forged : ObserverSortal.Same twoObservers false true
forged = refl

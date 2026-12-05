{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

module OutputModelProvesTimeModel where

open import Agda.Builtin.Equality using (refl)
open import EpistemicTypes.Kripke.NullDisclosure

control : is-OND O-out leaky-cno
control s1 s2 pub = refl

-- EXPECTED-REJECTION
-- Must fail: a claim for the declared output model says nothing about the
-- time model; the time of this operation is the secret.
forged : is-OND O-time leaky-cno
forged s1 s2 pub = refl

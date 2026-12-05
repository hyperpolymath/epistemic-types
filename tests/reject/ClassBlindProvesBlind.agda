{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell

module ClassBlindProvesBlind where

open import Agda.Builtin.Equality using (refl)
open import EpistemicTypes.ObserverSafetyExamples using (privateRecovery; LowRelated)
open import EpistemicTypes.Kripke.Socratic

control : ClassBlind Constant privateRecovery LowRelated
control = constantClassBlind privateRecovery LowRelated

-- EXPECTED-REJECTION
-- Must fail: an unknown view need not be in the declared class, so safety
-- against the class does not give safety against every view.
forged : Blind privateRecovery LowRelated
forged see = control see (λ result result' → refl)

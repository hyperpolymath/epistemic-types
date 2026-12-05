{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Two models of who observes a Socratic standpoint (Kripke.Socratic).
--
-- Model 1, the observer above.  Cells carry a label in a preorder of ranks.
-- A rank sees the cells at or below it.  A higher rank sees all that a lower
-- rank sees and knows all that it knows.  The lower rank does not know a
-- cell that it does not see, and it knows that it does not know.
--
-- Model 2, the peer.  A world is a pair.  The left role sees the first
-- part and the right role sees the second part.  Each role knows its own
-- part and cannot know the part of the other.  Neither role is above the
-- other.  The two parts together fix the world.
--
-- Both frames are reflexive, transitive and Euclidean, so knowledge here is
-- factive, unlike Holds on a residual frame.  The frames compare states
-- only: no programs, no persistent observer, no count of observers.
module EpistemicTypes.Kripke.Observers where

open import Agda.Primitive using (lzero)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import EpistemicTypes.Access using (Preorder)
open import EpistemicTypes.Kripke.Frame

private
  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl p = p

  pair≡ : {A B : Set} {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' →
    _≡_ {A = Σ A (λ _ → B)} (a , b) (a' , b')
  pair≡ refl refl = refl

  false≢true : ¬ (false ≡ true)
  false≢true ()

----------------------------------------------------------------------
-- Model 1.  The observer above, over an abstract preorder of ranks.

module _ {L X V : Set} (P : Preorder {rℓ = lzero} L) (label : X → L) where
  open Preorder P

  -- A rank sees the cells at or below it.
  sees : L → X → Set
  sees l x = label x ≤κ l

  above-sees-mine : ∀ {l₁ l₂ x} → l₁ ≤κ l₂ → sees l₁ x → sees l₂ x
  above-sees-mine up mine = trans≤ mine up

  -- A rank cannot tell two states apart when they agree on every cell it sees.
  rankFrame : Frame L (X → V)
  rankFrame = record { _∼[_]_ = λ w l w' → ∀ x → sees l x → w x ≡ w' x }

  rank-reflexive : Reflexive rankFrame
  rank-reflexive _ _ _ _ = refl

  rank-transitive : Transitive rankFrame
  rank-transitive _ r r' x s = trans (r x s) (r' x s)

  rank-euclidean : Euclidean rankFrame
  rank-euclidean _ r r' x s = trans (sym (r x s)) (r' x s)

  -- Looking down: the rank above tells apart all that the rank below does,
  -- so it knows all that the rank below knows.
  above-refines : ∀ {l₁ l₂ w w'} → l₁ ≤κ l₂ →
    Frame._∼[_]_ rankFrame w l₂ w' → Frame._∼[_]_ rankFrame w l₁ w'
  above-refines up r x s = r x (above-sees-mine up s)

  knows-mono : ∀ {l₁ l₂} → l₁ ≤κ l₂ → ∀ φ w → Box rankFrame l₁ φ w → Box rankFrame l₂ φ w
  knows-mono up φ w b w' r = b w' (above-refines up r)

  -- Looking up: a cell on which two states that the rank cannot tell apart
  -- disagree is a cell whose value the rank does not know.
  hidden-not-known : ∀ l x (w w' : X → V) → Frame._∼[_]_ rankFrame w l w' →
    ¬ (w x ≡ w' x) → ∀ v → ¬ Box rankFrame l (λ u → u x ≡ v) w
  hidden-not-known l x w w' r apart v b =
    apart (trans (b w (rank-reflexive l w)) (sym (b w' r)))

-- The two-rank instance: my cell is low and their cell is high.
data Rank : Set where low high : Rank
data Cell : Set where mine theirs : Cell

_⊑_ : Rank → Rank → Set
low  ⊑ low  = ⊤
low  ⊑ high = ⊤
high ⊑ low  = ⊥
high ⊑ high = ⊤

⊑-refl : ∀ l → l ⊑ l
⊑-refl low  = tt
⊑-refl high = tt

⊑-trans : ∀ l₀ l₁ l₂ → l₀ ⊑ l₁ → l₁ ⊑ l₂ → l₀ ⊑ l₂
⊑-trans low  low  low  _ _ = tt
⊑-trans low  low  high _ _ = tt
⊑-trans low  high low  _ ()
⊑-trans low  high high _ _ = tt
⊑-trans high low  low  () _
⊑-trans high low  high () _
⊑-trans high high low  _ ()
⊑-trans high high high _ _ = tt

ranks : Preorder Rank
ranks = record
  { _≤κ_ = _⊑_
  ; refl≤ = λ {l} → ⊑-refl l
  ; trans≤ = λ {l₀} {l₁} {l₂} → ⊑-trans l₀ l₁ l₂
  }

label : Cell → Rank
label mine   = low
label theirs = high

twoRanks : Frame Rank (Cell → Bool)
twoRanks = rankFrame ranks label

-- The same state with their cell set to a given value.
withTheirs : Bool → (Cell → Bool) → Cell → Bool
withTheirs b w mine   = w mine
withTheirs b w theirs = b

low-cannot-tell : ∀ b w → Frame._∼[_]_ twoRanks w low (withTheirs b w)
low-cannot-tell b w mine   _ = refl
low-cannot-tell b w theirs ()

-- The observer above knows my cell.
above-knows-mine : ∀ w → Box twoRanks high (λ u → u mine ≡ w mine) w
above-knows-mine w u r = sym (r mine tt)

-- I cannot know their cell ...
cannot-know-above : ∀ w v → ¬ Box twoRanks low (λ u → u theirs ≡ v) w
cannot-know-above w v b = false≢true
  (trans (b (withTheirs false w) (low-cannot-tell false w))
    (sym (b (withTheirs true w) (low-cannot-tell true w))))

-- ... I know that I do not know it ...
socratic-above : ∀ w v →
  Box twoRanks low (λ u → ¬ Box twoRanks low (λ u' → u' theirs ≡ v) u) w
socratic-above w v = Five twoRanks (rank-euclidean ranks label) low
  (λ u → u theirs ≡ v) w (cannot-know-above w v)

-- ... and the observer above knows that I do not know it.
above-knows-my-ignorance : ∀ w v →
  Box twoRanks high (λ u → ¬ Box twoRanks low (λ u' → u' theirs ≡ v) u) w
above-knows-my-ignorance w v u _ = cannot-know-above u v

----------------------------------------------------------------------
-- Model 2.  Peers: two roles, each sees one part of a shared state.

data Role : Set where left right : Role

module _ {A B : Set} where
  private
    World : Set
    World = Σ A (λ _ → B)

  sameView : World → Role → World → Set
  sameView w left  w' = fst w ≡ fst w'
  sameView w right w' = snd w ≡ snd w'

  peerFrame : Frame Role World
  peerFrame = record { _∼[_]_ = sameView }

  peer-reflexive : Reflexive peerFrame
  peer-reflexive left  _ = refl
  peer-reflexive right _ = refl

  peer-transitive : Transitive peerFrame
  peer-transitive left  r r' = trans r r'
  peer-transitive right r r' = trans r r'

  peer-euclidean : Euclidean peerFrame
  peer-euclidean left  r r' = trans (sym r) r'
  peer-euclidean right r r' = trans (sym r) r'

  -- Each role knows its own part.
  left-knows-own : ∀ w → Box peerFrame left (λ u → fst u ≡ fst w) w
  left-knows-own w u r = sym r

  right-knows-own : ∀ w → Box peerFrame right (λ u → snd u ≡ snd w) w
  right-knows-own w u r = sym r

  -- Neither role can know the part of the other, when that part has two
  -- distinct possible values.
  left-cannot-know-right : (b₀ b₁ : B) → ¬ (b₀ ≡ b₁) →
    ∀ w v → ¬ Box peerFrame left (λ u → snd u ≡ v) w
  left-cannot-know-right b₀ b₁ apart w v k =
    apart (trans (k (fst w , b₀) refl) (sym (k (fst w , b₁) refl)))

  right-cannot-know-left : (a₀ a₁ : A) → ¬ (a₀ ≡ a₁) →
    ∀ w v → ¬ Box peerFrame right (λ u → fst u ≡ v) w
  right-cannot-know-left a₀ a₁ apart w v k =
    apart (trans (k (a₀ , snd w) refl) (sym (k (a₁ , snd w) refl)))

  -- Each role knows that it does not know the part of the other.
  socratic-left : (b₀ b₁ : B) → ¬ (b₀ ≡ b₁) → ∀ w v →
    Box peerFrame left (λ u → ¬ Box peerFrame left (λ u' → snd u' ≡ v) u) w
  socratic-left b₀ b₁ apart w v = Five peerFrame peer-euclidean left
    (λ u → snd u ≡ v) w (left-cannot-know-right b₀ b₁ apart w v)

  socratic-right : (a₀ a₁ : A) → ¬ (a₀ ≡ a₁) → ∀ w v →
    Box peerFrame right (λ u → ¬ Box peerFrame right (λ u' → fst u' ≡ v) u) w
  socratic-right a₀ a₁ apart w v = Five peerFrame peer-euclidean right
    (λ u → fst u ≡ v) w (right-cannot-know-left a₀ a₁ apart w v)

  -- Peers: neither role knows all that the other knows.
  left-not-above-right : (b₀ b₁ : B) → ¬ (b₀ ≡ b₁) → ∀ w →
    ((φ : World → Set) → Box peerFrame right φ w → Box peerFrame left φ w) → ⊥
  left-not-above-right b₀ b₁ apart w mono =
    left-cannot-know-right b₀ b₁ apart w (snd w)
      (mono (λ u → snd u ≡ snd w) (right-knows-own w))

  right-not-above-left : (a₀ a₁ : A) → ¬ (a₀ ≡ a₁) → ∀ w →
    ((φ : World → Set) → Box peerFrame left φ w → Box peerFrame right φ w) → ⊥
  right-not-above-left a₀ a₁ apart w mono =
    right-cannot-know-left a₀ a₁ apart w (fst w)
      (mono (λ u → fst u ≡ fst w) (left-knows-own w))

  -- Together the two views fix the state.
  jointly-fixed : ∀ w w' → sameView w left w' → sameView w right w' → w ≡ w'
  jointly-fixed w w' p q = pair≡ p q

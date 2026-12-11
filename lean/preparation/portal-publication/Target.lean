import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (R : Type*) [Ring R],
    letI : DecidableEq R := Classical.decEq R
    ∀ (m : ℕ) (E : Finset R),
      let n : ℕ := 2 * m
      E.card = 2 ^ n →
      ∀ (a : R), a ∈ E →
        let Vertex := Finset (Fin n)
        let faceMagic (f : Vertex → R) : Prop :=
          ∃ C : R, ∀ (S : Vertex) (i j : Fin n),
            i ∉ S → j ∉ S → i ≠ j →
              f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C
        let hasEntries (f : Vertex → R) : Prop :=
          Function.Injective f ∧ Finset.univ.image f = E
        let sameOrbit (f g : Vertex → R) : Prop :=
          ∃ (t : Vertex) (σ : Equiv.Perm (Fin n)),
            ∀ S : Vertex,
              let U := S.map σ.toEmbedding
              g S = f ((U \ t) ∪ (t \ U))
        let value (C : R) (T : Finset R) : R :=
          (-1 : R) ^ T.card *
            ((1 - (T.card : R)) * a - Finset.sum T (fun x => x) +
              ((T.card / 2 : ℕ) : R) * C)
        let admissible (B : Finset R) (C : R) : Prop :=
          B ⊆ E ∧ a ∉ B ∧ B.card = n ∧
            (∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ E,
              x ≠ y ∧ z ≠ a ∧ z ∉ B ∧ C = a + x + y + z) ∧
            B.powerset.image (value C) = E
        (∃ f g : Vertex → R,
          faceMagic f ∧ hasEntries f ∧ faceMagic g ∧ hasEntries g ∧ ¬ sameOrbit f g) ↔
        (0 < m ∧ ∃ (B₁ B₂ : Finset R) (C₁ C₂ : R),
          admissible B₁ C₁ ∧ admissible B₂ C₂ ∧ (B₁ ≠ B₂ ∨ C₁ ≠ C₂))

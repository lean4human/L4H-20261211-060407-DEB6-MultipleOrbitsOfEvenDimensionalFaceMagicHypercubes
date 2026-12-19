import Mathlib
import Target

private def cubeSymDiff {n : ℕ} (T S : Finset (Fin n)) : Finset (Fin n) :=
  (S \ T) ∪ (T \ S)

private lemma cubeSymDiff_involutive {n : ℕ} (T S : Finset (Fin n)) :
    cubeSymDiff T (cubeSymDiff T S) = S := by
  ext x
  simp only [cubeSymDiff, Finset.mem_union, Finset.mem_sdiff]
  tauto

private lemma cubeSymDiff_empty {n : ℕ} (T : Finset (Fin n)) :
    cubeSymDiff T ∅ = T := by
  ext x
  simp only [cubeSymDiff, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty]
  tauto

private lemma cubeSymDiff_comp_map {n : ℕ} (T₁ T₂ S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    cubeSymDiff T₁ ((cubeSymDiff T₂ S).map σ.toEmbedding) =
      cubeSymDiff (cubeSymDiff T₁ (T₂.map σ.toEmbedding)) (S.map σ.toEmbedding) := by
  ext x
  simp only [cubeSymDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · rintro (⟨⟨y, hy, rfl⟩, hx1⟩ | ⟨hx1, hnot⟩)
    · rcases hy with ⟨hyS, hnot2⟩ | ⟨hy2, hnotS⟩
      · have hnotT2m : ¬ ∃ z ∈ T₂, σ z = σ y := by
          rintro ⟨z, hz2, heq⟩
          exact hnot2 (σ.injective heq ▸ hz2)
        exact Or.inl ⟨⟨y, hyS, rfl⟩, fun h => h.elim (fun h => hnotT2m h.1) (fun h => hx1 h.1)⟩
      · have hnotSm : ¬ ∃ z ∈ S, σ z = σ y := by
          rintro ⟨z, hzS, heq⟩
          exact hnotS (σ.injective heq ▸ hzS)
        exact Or.inr ⟨Or.inl ⟨⟨y, hy2, rfl⟩, hx1⟩, hnotSm⟩
    · by_cases h2 : ∃ y ∈ T₂, σ y = x
      · rcases h2 with ⟨y, hy2, rfl⟩
        have hyS : y ∈ S := by
          by_contra hnotS
          exact hnot ⟨y, Or.inr ⟨hy2, hnotS⟩, rfl⟩
        exact Or.inl ⟨⟨y, hyS, rfl⟩, fun h => h.elim (fun h => h.2 hx1) (fun h => h.2 ⟨y, hy2, rfl⟩)⟩
      · have hnotS : ¬ ∃ y ∈ S, σ y = x := by
          rintro ⟨y, hyS, rfl⟩
          exact hnot ⟨y, Or.inl ⟨hyS, fun hy2 => h2 ⟨y, hy2, rfl⟩⟩, rfl⟩
        exact Or.inr ⟨Or.inr ⟨hx1, h2⟩, hnotS⟩
  · rintro (⟨⟨y, hyS, rfl⟩, hnot12⟩ | ⟨h12, hnotS⟩)
    · by_cases hx1 : σ y ∈ T₁
      · have hy2 : y ∈ T₂ := by
          by_contra hnot2
          have hnot2m : ¬ ∃ z ∈ T₂, σ z = σ y := by
            rintro ⟨z, hz2, heq⟩
            exact hnot2 (σ.injective heq ▸ hz2)
          exact hnot12 (Or.inr ⟨hx1, hnot2m⟩)
        refine Or.inr ⟨hx1, ?_⟩
        rintro ⟨z, hz, heq⟩
        have hzy : z = y := σ.injective heq
        subst hzy
        rcases hz with ⟨_, hnot2⟩ | ⟨_, hnotS⟩
        · exact hnot2 hy2
        · exact hnotS hyS
      · have hyNot2 : y ∉ T₂ := fun hy2 => hnot12 (Or.inl ⟨⟨y, hy2, rfl⟩, hx1⟩)
        exact Or.inl ⟨⟨y, Or.inl ⟨hyS, hyNot2⟩, rfl⟩, hx1⟩
    · rcases h12 with ⟨⟨y, hy2, rfl⟩, hnot1⟩ | ⟨hx1, hnot2⟩
      · have hyNotS : y ∉ S := fun hyS => hnotS ⟨y, hyS, rfl⟩
        exact Or.inl ⟨⟨y, Or.inr ⟨hy2, hyNotS⟩, rfl⟩, hnot1⟩
      · refine Or.inr ⟨hx1, ?_⟩
        rintro ⟨z, hz, rfl⟩
        rcases hz with ⟨hzS, _⟩ | ⟨hz2, _⟩
        · exact hnotS ⟨z, hzS, rfl⟩
        · exact hnot2 ⟨z, hz2, rfl⟩

private def cubeFormula {R : Type*} [Ring R] (a C : R) (k : ℕ) (s : R) : R :=
  (-1 : R) ^ k * ((1 - (k : R)) * a - s + ((k / 2 : ℕ) : R) * C)

private lemma cubeFormula_zero {R : Type*} [Ring R] (a C : R) :
    cubeFormula a C 0 0 = a := by
  simp [cubeFormula]

private lemma cubeFormula_one {R : Type*} [Ring R] (a C b : R) :
    cubeFormula a C 1 b = b := by
  simp [cubeFormula]

private lemma cubeFormula_face {R : Type*} [Ring R] (a C : R) (k : ℕ) (s bi bj : R) :
    cubeFormula a C k s +
      cubeFormula a C (k + 1) (s + bi) +
      cubeFormula a C (k + 1) (s + bj) +
      cubeFormula a C (k + 2) (s + bi + bj) = C := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hdiv0 : (2 * m) / 2 = m := by omega
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hdiv2 : (2 * m + 2) / 2 = m + 1 := by omega
    have hp0 : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hp1 : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, hp0]; norm_num
    have hp2 : (-1 : R) ^ (2 * m + 2) = 1 := by rw [pow_succ, hp1]; norm_num
    simp only [cubeFormula, hdiv0, hdiv1, hdiv2, hp0, hp1, hp2]
    push_cast
    noncomm_ring
  · have hdiv0 : (2 * m + 1) / 2 = m := by omega
    have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hdiv2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    have hp0 : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp1 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, hp0]; norm_num
    have hp2 : (-1 : R) ^ (2 * m + 1 + 2) = -1 := by rw [pow_succ, hp1]; norm_num
    simp only [cubeFormula, hdiv0, hdiv1, hdiv2, hp0, hp1, hp2]
    push_cast
    noncomm_ring

private lemma faceMagic_shift {R : Type*} [Ring R] {n : ℕ}
    {f : Finset (Fin n) → R} {C : R}
    (hf : ∀ (S : Finset (Fin n)) (i j : Fin n),
      i ∉ S → j ∉ S → i ≠ j →
        f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C)
    (T : Finset (Fin n)) :
    ∀ (S : Finset (Fin n)) (i j : Fin n),
      i ∉ S → j ∉ S → i ≠ j →
        f (cubeSymDiff T S) + f (cubeSymDiff T (insert i S)) +
          f (cubeSymDiff T (insert j S)) + f (cubeSymDiff T (insert i (insert j S))) = C := by
  intro S i j hi hj hij
  set U := ((cubeSymDiff T S).erase i).erase j with hU
  have hiU : i ∉ U := by simp [hU, hij]
  have hjU : j ∉ U := by simp [hU]
  have hface := hf U i j hiU hjU hij
  by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T
  · have h1 : cubeSymDiff T S = insert i (insert j U) := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT]
        · simp [hxi, hxj]
    have h2 : cubeSymDiff T (insert i S) = insert j U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h3 : cubeSymDiff T (insert j S) = insert i U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h4 : cubeSymDiff T (insert i (insert j S)) = U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    rw [h1, h2, h3, h4, ← hface]; abel
  · have h1 : cubeSymDiff T S = insert i U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h2 : cubeSymDiff T (insert i S) = U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h3 : cubeSymDiff T (insert j S) = insert i (insert j U) := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h4 : cubeSymDiff T (insert i (insert j S)) = insert j U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    rw [h1, h2, h3, h4, ← hface]; abel
  · have h1 : cubeSymDiff T S = insert j U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT]
        · simp [hxi, hxj]
    have h2 : cubeSymDiff T (insert i S) = insert i (insert j U) := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h3 : cubeSymDiff T (insert j S) = U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h4 : cubeSymDiff T (insert i (insert j S)) = insert i U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    rw [h1, h2, h3, h4, ← hface]; abel
  · have h1 : cubeSymDiff T S = U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT]
        · simp [hxi, hxj]
    have h2 : cubeSymDiff T (insert i S) = insert i U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h3 : cubeSymDiff T (insert j S) = insert j U := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    have h4 : cubeSymDiff T (insert i (insert j S)) = insert i (insert j U) := by
      ext x; simp only [hU, cubeSymDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases hxi : x = i
      · subst hxi; simp [hi, hiT, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, hjT, hij.symm]
        · simp [hxi, hxj]
    rw [h1, h2, h3, h4, ← hface]

private lemma faceMagic_eq_formula {R : Type*} [Ring R] {n : ℕ}
    {f : Finset (Fin n) → R} {C : R}
    (hf : ∀ (S : Finset (Fin n)) (i j : Fin n),
      i ∉ S → j ∉ S → i ≠ j →
        f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C) :
    ∀ S : Finset (Fin n),
      f S = cubeFormula (f ∅) C S.card (S.sum fun i => f {i}) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    match m with
    | 0 =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      simp [cubeFormula_zero]
    | 1 =>
      rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
      simp [cubeFormula_one]
    | m' + 2 =>
      have hgt1 : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp hgt1 with ⟨i, hiS, j, hjS, hij⟩
      set S' := (S.erase i).erase j with hS'
      have hiS' : i ∉ S' := by simp [hS', hij]
      have hjS' : j ∉ S' := by simp [hS']
      have hS_eq : S = insert i (insert j S') := by
        ext x
        simp only [hS', Finset.mem_insert, Finset.mem_erase]
        by_cases hxi : x = i
        · subst hxi; simp [hiS]
        · by_cases hxj : x = j
          · subst hxj; simp [hjS]
          · simp [hxi, hxj]
      have hcardS' : S'.card = m' := by
        have h1 : (insert j S').card = S'.card + 1 := Finset.card_insert_of_notMem hjS'
        have hi_ins : i ∉ insert j S' := by simp [hiS', hij]
        have h2 : (insert i (insert j S')).card = (insert j S').card + 1 :=
          Finset.card_insert_of_notMem hi_ins
        rw [← hS_eq] at h2
        omega
      have hcard_i : (insert i S').card = m' + 1 := by
        rw [Finset.card_insert_of_notMem hiS', hcardS']
      have hcard_j : (insert j S').card = m' + 1 := by
        rw [Finset.card_insert_of_notMem hjS', hcardS']
      have h0 := ih m' (by omega) S' hcardS'
      have hi_eq := ih (m' + 1) (by omega) (insert i S') hcard_i
      have hj_eq := ih (m' + 1) (by omega) (insert j S') hcard_j
      have hsum_i : (insert i S').sum (fun x => f {x}) = S'.sum (fun x => f {x}) + f {i} := by
        rw [Finset.sum_insert hiS', add_comm]
      have hsum_j : (insert j S').sum (fun x => f {x}) = S'.sum (fun x => f {x}) + f {j} := by
        rw [Finset.sum_insert hjS', add_comm]
      have hi_ins : i ∉ insert j S' := by simp [hiS', hij]
      have hsum_S : S.sum (fun x => f {x}) = S'.sum (fun x => f {x}) + f {i} + f {j} := by
        rw [hS_eq, Finset.sum_insert hi_ins, Finset.sum_insert hjS']
        abel
      have hface := hf S' i j hiS' hjS' hij
      rw [← hS_eq] at hface
      have hform := cubeFormula_face (f ∅) C m' (S'.sum fun x => f {x}) (f {i}) (f {j})
      rw [hsum_i] at hi_eq
      rw [hsum_j] at hj_eq
      rw [h0, hi_eq, hj_eq] at hface
      rw [hsum_S]
      exact add_left_cancel (hface.trans hform.symm)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro R _ m E n hEcard a haE
  dsimp only
  constructor
  · rintro ⟨f, g, ⟨Cf, hfm⟩, ⟨hfInj, hfImg⟩, ⟨Cg, hgm⟩, ⟨hgInj, hgImg⟩, hNotSame⟩
    have hmPos : 0 < m := by
      by_contra hle
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by dsimp only [n]; omega
      apply hNotSame
      refine ⟨∅, Equiv.refl _, fun S => ?_⟩
      have hS0 : S = ∅ := by
        ext x; exact absurd x.isLt (by omega)
      have hf0_mem : f ∅ ∈ E := by
        rw [← hfImg]; exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, rfl⟩
      have hg0_mem : g ∅ ∈ E := by
        rw [← hgImg]; exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, rfl⟩
      have hE1 : E.card = 1 := by rw [hEcard, hn0]; norm_num
      rcases Finset.card_eq_one.mp hE1 with ⟨e, he⟩
      rw [he] at hf0_mem hg0_mem
      have hfg0 : g ∅ = f ∅ := by
        rw [Finset.mem_singleton.mp hg0_mem, Finset.mem_singleton.mp hf0_mem]
      subst hS0
      simpa using hfg0
    have hfMem : ∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), f S = r := fun r => by
      rw [← hfImg]; simp
    have hgMem : ∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), g S = r := fun r => by
      rw [← hgImg]; simp
    rcases (hfMem a).mp haE with ⟨Tf, hTf⟩
    rcases (hgMem a).mp haE with ⟨Tg, hTg⟩
    let f' : Finset (Fin n) → R := fun S => f (cubeSymDiff Tf S)
    let g' : Finset (Fin n) → R := fun S => g (cubeSymDiff Tg S)
    have hf'0 : f' ∅ = a := by simp [f', cubeSymDiff_empty, hTf]
    have hg'0 : g' ∅ = a := by simp [g', cubeSymDiff_empty, hTg]
    have hf'm := faceMagic_shift hfm Tf
    have hg'm := faceMagic_shift hgm Tg
    have hf'Inj : Function.Injective f' := fun S₁ S₂ h => by
      have h1 := hfInj h
      simpa [cubeSymDiff_involutive] using congrArg (cubeSymDiff Tf) h1
    have hg'Inj : Function.Injective g' := fun S₁ S₂ h => by
      have h1 := hgInj h
      simpa [cubeSymDiff_involutive] using congrArg (cubeSymDiff Tg) h1
    have hf'Mem : ∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), f' S = r := fun r => by
      rw [hfMem r]
      exact ⟨fun ⟨S, hS⟩ => ⟨cubeSymDiff Tf S, by simp [f', cubeSymDiff_involutive, hS]⟩,
        fun ⟨S, hS⟩ => ⟨cubeSymDiff Tf S, hS⟩⟩
    have hg'Mem : ∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), g' S = r := fun r => by
      rw [hgMem r]
      exact ⟨fun ⟨S, hS⟩ => ⟨cubeSymDiff Tg S, by simp [g', cubeSymDiff_involutive, hS]⟩,
        fun ⟨S, hS⟩ => ⟨cubeSymDiff Tg S, hS⟩⟩
    let B₁ : Finset R := Finset.univ.image fun i : Fin n => f' {i}
    let B₂ : Finset R := Finset.univ.image fun i : Fin n => g' {i}
    have mk_adm : ∀ (h : Finset (Fin n) → R) (C : R),
        h ∅ = a →
        (∀ (S : Finset (Fin n)) (i j : Fin n),
          i ∉ S → j ∉ S → i ≠ j →
            h S + h (insert i S) + h (insert j S) + h (insert i (insert j S)) = C) →
        Function.Injective h →
        (∀ r : R, r ∈ E ↔ ∃ S : Finset (Fin n), h S = r) →
        let B : Finset R := Finset.univ.image fun i : Fin n => h {i}
        B ⊆ E ∧ a ∉ B ∧ B.card = n ∧
          (∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ E,
            x ≠ y ∧ z ≠ a ∧ z ∉ B ∧ C = a + x + y + z) ∧
          B.powerset.image (fun T =>
            (-1 : R) ^ T.card *
              ((1 - (T.card : R)) * a - Finset.sum T (fun x => x) +
                ((T.card / 2 : ℕ) : R) * C)) = E := by
      intro h C hh0 hhm hhInj hhMem B
      have hInj1 : Function.Injective (fun i : Fin n => h {i}) := fun i j hij =>
        Finset.singleton_injective (hhInj hij)
      have hBsub : B ⊆ E := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact (hhMem _).mpr ⟨{i}, rfl⟩
      have haNotB : a ∉ B := by
        intro haB
        rcases Finset.mem_image.mp haB with ⟨i, _, hi⟩
        have := hhInj (hi.trans hh0.symm)
        exact absurd (Finset.mem_singleton_self i) (this ▸ Finset.notMem_empty i)
      have hBcard : B.card = n := by
        rw [Finset.card_image_of_injective _ hInj1, Finset.card_univ, Fintype.card_fin]
      have hCeq : ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ E, x ≠ y ∧ z ≠ a ∧ z ∉ B ∧ C = a + x + y + z := by
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
        have hface := hhm ∅ i0 i1 (Finset.notMem_empty _) (Finset.notMem_empty _) h01
        refine ⟨h {i0}, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩,
          h {i1}, Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, rfl⟩,
          h (insert i0 {i1}), (hhMem _).mpr ⟨insert i0 {i1}, rfl⟩,
          fun heq => h01 (hInj1 heq),
          fun heq => by
            have := hhInj (heq.trans hh0.symm)
            exact absurd (Finset.mem_insert_self i0 {i1}) (this ▸ Finset.notMem_empty i0),
          fun hzB => by
            rcases Finset.mem_image.mp hzB with ⟨k, _, hk⟩
            have hset := hhInj hk
            have hcard1 : ({k} : Finset (Fin n)).card = 1 := Finset.card_singleton k
            have hcard2 : (insert i0 ({i1} : Finset (Fin n))).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
            rw [hset] at hcard1
            omega,
          ?_⟩
        rw [← hface, hh0]
        rfl
      have hformula := faceMagic_eq_formula hhm
      have himg : B.powerset.image (fun T =>
          (-1 : R) ^ T.card *
            ((1 - (T.card : R)) * a - Finset.sum T (fun x => x) +
              ((T.card / 2 : ℕ) : R) * C)) = E := by
        ext r
        rw [Finset.mem_image, hhMem r]
        constructor
        · rintro ⟨T, hTpow, rfl⟩
          have hTsub : T ⊆ B := Finset.mem_powerset.mp hTpow
          let S : Finset (Fin n) := Finset.univ.filter fun i => h {i} ∈ T
          have hSimg : S.image (fun i => h {i}) = T := by
            ext x
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              rcases Finset.mem_image.mp (hTsub hx) with ⟨i, _, rfl⟩
              exact ⟨i, hx, rfl⟩
          have hScard : S.card = T.card := by
            rw [← hSimg, Finset.card_image_of_injective _ hInj1]
          have hSsum : S.sum (fun i => h {i}) = T.sum (fun x => x) := by
            rw [← hSimg, Finset.sum_image (fun i _ j _ hij => hInj1 hij)]
          refine ⟨S, ?_⟩
          rw [hformula S, hh0, hScard, hSsum]
          rfl
        · rintro ⟨S, rfl⟩
          let T : Finset R := S.image fun i => h {i}
          have hTsub : T ⊆ B := Finset.image_subset_image (Finset.subset_univ S)
          have hTcard : T.card = S.card := Finset.card_image_of_injective _ hInj1
          have hTsum : T.sum (fun x => x) = S.sum (fun i => h {i}) :=
            Finset.sum_image (fun i _ j _ hij => hInj1 hij)
          refine ⟨T, Finset.mem_powerset.mpr hTsub, ?_⟩
          rw [hformula S, hh0, hTcard, hTsum]
          rfl
      exact ⟨hBsub, haNotB, hBcard, hCeq, himg⟩
    refine ⟨hmPos, B₁, B₂, Cf, Cg, mk_adm f' Cf hf'0 hf'm hf'Inj hf'Mem,
      mk_adm g' Cg hg'0 hg'm hg'Inj hg'Mem, ?_⟩
    by_contra hsame
    push Not at hsame
    rcases hsame with ⟨hBeq, hCeq⟩
    have hf'1Inj : Function.Injective (fun i : Fin n => f' {i}) := fun i j hij =>
      Finset.singleton_injective (hf'Inj hij)
    have hg'1Inj : Function.Injective (fun i : Fin n => g' {i}) := fun i j hij =>
      Finset.singleton_injective (hg'Inj hij)
    have hex : ∀ i : Fin n, ∃ j : Fin n, f' {j} = g' {i} := by
      intro i
      have hmem : g' {i} ∈ B₁ := by
        rw [hBeq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let σfun : Fin n → Fin n := fun i => Classical.choose (hex i)
    have hσspec : ∀ i : Fin n, f' {σfun i} = g' {i} := fun i => Classical.choose_spec (hex i)
    have hσInj : Function.Injective σfun := fun i₁ i₂ h => by
      have : g' {i₁} = g' {i₂} := (hσspec i₁).symm.trans ((congrArg (fun j => f' {j}) h).trans (hσspec i₂))
      exact hg'1Inj this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσInj)
    have hg'eq : ∀ S : Finset (Fin n), g' S = f' (S.map σ.toEmbedding) := by
      intro S
      rw [faceMagic_eq_formula (f := g') hg'm S, faceMagic_eq_formula (f := f') hf'm (S.map σ.toEmbedding),
        hg'0, hf'0, hCeq, Finset.card_map, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (hσspec i).symm
    apply hNotSame
    refine ⟨cubeSymDiff Tf (Tg.map σ.toEmbedding), σ, fun S => ?_⟩
    have h1 : g S = g' (cubeSymDiff Tg S) := by simp [g', cubeSymDiff_involutive]
    rw [h1, hg'eq (cubeSymDiff Tg S)]
    exact congrArg f (cubeSymDiff_comp_map Tf Tg S σ)
  · rintro ⟨hmPos, B₁, B₂, C₁, C₂, hadm1, hadm2, hneq⟩
    have mk_cube : ∀ (B : Finset R) (C : R),
        (B ⊆ E ∧ a ∉ B ∧ B.card = n ∧
          (∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ E,
            x ≠ y ∧ z ≠ a ∧ z ∉ B ∧ C = a + x + y + z) ∧
          B.powerset.image (fun T =>
            (-1 : R) ^ T.card *
              ((1 - (T.card : R)) * a - Finset.sum T (fun x => x) +
                ((T.card / 2 : ℕ) : R) * C)) = E) →
        ∃ f : Finset (Fin n) → R,
          (∀ (S : Finset (Fin n)) (i j : Fin n),
            i ∉ S → j ∉ S → i ≠ j →
              f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C) ∧
          Function.Injective f ∧
          Finset.univ.image f = E ∧
          f ∅ = a ∧
          (Finset.univ.image fun i : Fin n => f {i}) = B := by
      intro B C ⟨_, _, hBcard, _, himg⟩
      have hcardB : Fintype.card {b : R // b ∈ B} = n := by
        rw [Fintype.card_coe, hBcard]
      let e : Fin n ≃ {b : R // b ∈ B} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardB])
      have heInj : Function.Injective (fun i : Fin n => (e i).val) := fun i j hij =>
        e.injective (Subtype.ext hij)
      let f : Finset (Fin n) → R := fun S =>
        cubeFormula a C S.card (S.sum fun i => (e i).val)
      have hfm : ∀ (S : Finset (Fin n)) (i j : Fin n),
          i ∉ S → j ∉ S → i ≠ j →
            f S + f (insert i S) + f (insert j S) + f (insert i (insert j S)) = C := by
        intro S i j hi hj hij
        have hi_ins : i ∉ insert j S := by simp [hi, hij]
        have hci : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
        have hcj : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj
        have hcij : (insert i (insert j S)).card = S.card + 2 := by
          rw [Finset.card_insert_of_notMem hi_ins, hcj]
        have hsi : (insert i S).sum (fun x => (e x).val) = S.sum (fun x => (e x).val) + (e i).val := by
          rw [Finset.sum_insert hi, add_comm]
        have hsj : (insert j S).sum (fun x => (e x).val) = S.sum (fun x => (e x).val) + (e j).val := by
          rw [Finset.sum_insert hj, add_comm]
        have hsij : (insert i (insert j S)).sum (fun x => (e x).val) =
            S.sum (fun x => (e x).val) + (e i).val + (e j).val := by
          rw [Finset.sum_insert hi_ins, Finset.sum_insert hj]; abel
        simp only [f, hci, hcj, hcij, hsi, hsj, hsij]
        exact cubeFormula_face a C S.card (S.sum fun x => (e x).val) (e i).val (e j).val
      have hfImg : Finset.univ.image f = E := by
        rw [← himg]
        ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset]
        constructor
        · rintro ⟨S, rfl⟩
          let T : Finset R := S.image fun i => (e i).val
          have hTsub : T ⊆ B := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact (e i).property
          have hTcard : T.card = S.card := Finset.card_image_of_injective _ heInj
          have hTsum : T.sum (fun x => x) = S.sum (fun i => (e i).val) :=
            Finset.sum_image (fun i _ j _ hij => heInj hij)
          refine ⟨T, hTsub, ?_⟩
          rw [hTcard, hTsum]
          rfl
        · rintro ⟨T, hTsub, rfl⟩
          let S : Finset (Fin n) := Finset.univ.filter fun i => (e i).val ∈ T
          have hSimg : S.image (fun i => (e i).val) = T := by
            ext x
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              refine ⟨e.symm ⟨x, hTsub hx⟩, ?_, ?_⟩
              · have := congrArg Subtype.val (e.apply_symm_apply ⟨x, hTsub hx⟩)
                simpa [this] using hx
              · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hTsub hx⟩)
          have hScard : S.card = T.card := by
            rw [← hSimg, Finset.card_image_of_injective _ heInj]
          have hSsum : S.sum (fun i => (e i).val) = T.sum (fun x => x) := by
            rw [← hSimg, Finset.sum_image (fun i _ j _ hij => heInj hij)]
          refine ⟨S, ?_⟩
          simp only [f, cubeFormula, hScard, hSsum]
      have hfInj : Function.Injective f := by
        have hcardEq : (Finset.univ.image f).card = (Finset.univ : Finset (Finset (Fin n))).card := by
          rw [hfImg, hEcard, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        have hInjOn := Finset.injOn_of_card_image_eq hcardEq
        intro S₁ S₂ h
        exact hInjOn (Finset.mem_univ S₁) (Finset.mem_univ S₂) h
      have hf0 : f ∅ = a := by simp [f, cubeFormula_zero]
      have hfB : (Finset.univ.image fun i : Fin n => f {i}) = B := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have : f {i} = (e i).val := by simp [f, cubeFormula_one]
          rw [this]
          exact (e i).property
        · intro hx
          refine ⟨e.symm ⟨x, hx⟩, ?_⟩
          simp only [f, Finset.card_singleton, Finset.sum_singleton, cubeFormula_one]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      exact ⟨f, hfm, hfInj, hfImg, hf0, hfB⟩
    rcases mk_cube B₁ C₁ hadm1 with ⟨f₁, hf₁m, hf₁Inj, hf₁Img, hf₁0, hf₁B⟩
    rcases mk_cube B₂ C₂ hadm2 with ⟨f₂, hf₂m, hf₂Inj, hf₂Img, hf₂0, hf₂B⟩
    refine ⟨f₁, f₂, ⟨C₁, hf₁m⟩, ⟨hf₁Inj, hf₁Img⟩, ⟨C₂, hf₂m⟩, ⟨hf₂Inj, hf₂Img⟩, ?_⟩
    rintro ⟨T, σ, hsame⟩
    have hT0 : T = ∅ := by
      have h0 := hsame ∅
      simp only [Finset.map_empty, Finset.sdiff_empty, Finset.empty_sdiff, Finset.empty_union] at h0
      exact (hf₁Inj (hf₁0.trans (hf₂0.symm.trans h0))).symm
    subst hT0
    have hsame' : ∀ S : Finset (Fin n), f₂ S = f₁ (S.map σ.toEmbedding) := by
      intro S
      simpa using hsame S
    have hBeq : B₁ = B₂ := by
      rw [← hf₁B, ← hf₂B]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨σ.symm j, ?_⟩
        rw [hsame' {σ.symm j}]
        simp
      · rintro ⟨i, rfl⟩
        refine ⟨σ i, ?_⟩
        rw [hsame' {i}]
        simp
    have hCeq : C₁ = C₂ := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
      have hσ01 : σ i0 ≠ σ i1 := fun h => h01 (σ.injective h)
      have h1 := hf₁m ∅ (σ i0) (σ i1) (Finset.notMem_empty _) (Finset.notMem_empty _) hσ01
      have h2 := hf₂m ∅ i0 i1 (Finset.notMem_empty _) (Finset.notMem_empty _) h01
      rw [← h1, ← h2, hsame' ∅, hsame' (insert i0 ∅), hsame' (insert i1 ∅),
        hsame' (insert i0 (insert i1 ∅))]
      simp
    rcases hneq with hB | hC
    · exact hB hBeq
    · exact hC hCeq

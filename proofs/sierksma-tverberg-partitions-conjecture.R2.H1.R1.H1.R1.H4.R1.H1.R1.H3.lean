import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H3

private theorem sector_covers_bound (r : ℕ) (hr : 4 ≤ r) :
    let n := (r - 1) * (2 + 1) + 1
    ∀ (t : Fin n → Fin n → Fin n → Bool)
      (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool),
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers : Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    (∃ (p : Fin n) (f : Fin (r - 1) → Fin 3 → Fin n),
      (∀ i a, f i a ≠ p) ∧
      (∀ i j a b, f i a = f j b → i = j ∧ a = b) ∧
      (∀ i j k, t (f i 0) (f j 1) p ∧ t (f j 1) (f k 2) p ∧ t (f k 2) (f i 0) p)) →
    (r - 1).factorial ^ 2 ≤ Set.ncard covers := by
  classical
  dsimp only
  intro t s ⟨p, f, hfp, hfinj, hturn⟩
  let m := r - 1
  let n := m * (2 + 1) + 1
  let g : Fin m × Fin 3 → Fin n := fun x => f x.1 x.2
  have hg_inj : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨rfl, rfl⟩ := hfinj i j a b h
    rfl
  have hp_not_mem : p ∉ Finset.univ.image g := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro ⟨i, a⟩; exact hfp i a
  have hcard_all : (insert p (Finset.univ.image g)).card = n := by
    rw [Finset.card_insert_of_notMem hp_not_mem, Finset.card_image_of_injective _ hg_inj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have huniv : insert p (Finset.univ.image g) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard_all)
  let Params := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
  let tri (π : Params) (i : Fin m) : Finset (Fin n) :=
    {f i 0, f (π.1 i) 1, f (π.2 i) 2}
  let B (π : Params) : Finset (Finset (Fin n)) :=
    insert {p} (Finset.univ.image (tri π))
  have hmem_tri (π : Params) (i : Fin m) (u : Fin n) :
      u ∈ tri π i ↔ u = f i 0 ∨ u = f (π.1 i) 1 ∨ u = f (π.2 i) 2 := by simp [tri]
  have hp_notin_tri (π : Params) (i : Fin m) : p ∉ tri π i := by
    rw [hmem_tri]
    rintro (h | h | h)
    · exact hfp i 0 h.symm
    · exact hfp (π.1 i) 1 h.symm
    · exact hfp (π.2 i) 2 h.symm
  have hsing_notin (π : Params) : ({p} : Finset (Fin n)) ∉ Finset.univ.image (tri π) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i heq
    exact hp_notin_tri π i (by rw [heq]; simp)
  have htri_inj (π : Params) : Function.Injective (tri π) := by
    intro i j heq
    have h0 : f i 0 ∈ tri π j := by rw [← heq]; simp [tri]
    rw [hmem_tri] at h0
    rcases h0 with h | h | h
    · exact (hfinj i j 0 0 h).1
    · exfalso; exact absurd (hfinj i (π.1 j) 0 1 h).2 (by decide)
    · exfalso; exact absurd (hfinj i (π.2 j) 0 2 h).2 (by decide)
  let covers : Set (Finset (Finset (Fin n))) :=
    {C | C.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ C ∧ u ∈ b) ∧
      ((∃ q, {q} ∈ C ∧ ∀ b ∈ C, b = {q} ∨
          (∃ i j k, b = {i,j,k} ∧ t i j q ∧ t j k q ∧ t k i q)) ∨
       (∃ a b c d, {a,b} ∈ C ∧ {c,d} ∈ C ∧
          t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
          ∀ w ∈ C, w = {a,b} ∨ w = {c,d} ∨
            (∃ i j k, w = {i,j,k} ∧ s a b c d i j ∧ s a b c d j k ∧ s a b c d k i)))}
  have hB_mem (π : Params) : B π ∈ covers := by
    refine ⟨?_, ?_, Or.inl ⟨p, by simp [B], ?_⟩⟩
    · rw [Finset.card_insert_of_notMem (hsing_notin π),
        Finset.card_image_of_injective _ (htri_inj π), Finset.card_univ, Fintype.card_fin]
      dsimp [m]; omega
    · intro u
      have hu : u ∈ insert p (Finset.univ.image g) := by rw [huniv]; exact Finset.mem_univ u
      rcases Finset.mem_insert.mp hu with hup | hu_img
      · rw [hup]
        refine ⟨{p}, ⟨by simp [B], by simp⟩, ?_⟩
        rintro b ⟨hbB, hpb⟩
        rcases Finset.mem_insert.mp hbB with rfl | hb_img
        · rfl
        · rcases Finset.mem_image.mp hb_img with ⟨i, _, rfl⟩
          exact False.elim (hp_notin_tri π i hpb)
      · rcases Finset.mem_image.mp hu_img with ⟨⟨idx, col⟩, _, hgu⟩
        rw [← hgu]
        fin_cases col
        · refine ⟨tri π idx, ⟨by simp [B], by simp [tri, g]⟩, ?_⟩
          rintro b ⟨hbB, hub⟩
          rcases Finset.mem_insert.mp hbB with rfl | hb_img
          · exfalso; exact hfp idx 0 (Finset.mem_singleton.mp hub)
          · rcases Finset.mem_image.mp hb_img with ⟨j, _, rfl⟩
            rw [hmem_tri] at hub
            rcases hub with h | h | h
            · rw [(hfinj idx j 0 0 h).1]
            · exfalso; exact absurd (hfinj idx (π.1 j) 0 1 h).2 (by decide)
            · exfalso; exact absurd (hfinj idx (π.2 j) 0 2 h).2 (by decide)
        · let i0 := π.1.symm idx
          refine ⟨tri π i0, ⟨by simp [B], by simp [tri, g, i0]⟩, ?_⟩
          rintro b ⟨hbB, hub⟩
          rcases Finset.mem_insert.mp hbB with rfl | hb_img
          · exfalso; exact hfp idx 1 (Finset.mem_singleton.mp hub)
          · rcases Finset.mem_image.mp hb_img with ⟨j, _, rfl⟩
            rw [hmem_tri] at hub
            rcases hub with h | h | h
            · exfalso; exact absurd (hfinj idx j 1 0 h).2 (by decide)
            · have heq : i0 = j := by
                dsimp [i0]; rw [(hfinj idx (π.1 j) 1 1 h).1, Equiv.symm_apply_apply]
              rw [heq]
            · exfalso; exact absurd (hfinj idx (π.2 j) 1 2 h).2 (by decide)
        · let i0 := π.2.symm idx
          refine ⟨tri π i0, ⟨by simp [B], by simp [tri, g, i0]⟩, ?_⟩
          rintro b ⟨hbB, hub⟩
          rcases Finset.mem_insert.mp hbB with rfl | hb_img
          · exfalso; exact hfp idx 2 (Finset.mem_singleton.mp hub)
          · rcases Finset.mem_image.mp hb_img with ⟨j, _, rfl⟩
            rw [hmem_tri] at hub
            rcases hub with h | h | h
            · exfalso; exact absurd (hfinj idx j 2 0 h).2 (by decide)
            · exfalso; exact absurd (hfinj idx (π.1 j) 2 1 h).2 (by decide)
            · have heq : i0 = j := by
                dsimp [i0]; rw [(hfinj idx (π.2 j) 2 2 h).1, Equiv.symm_apply_apply]
              rw [heq]
    · intro b hbB
      rcases Finset.mem_insert.mp hbB with rfl | hb_img
      · exact Or.inl rfl
      · rcases Finset.mem_image.mp hb_img with ⟨i, _, rfl⟩
        right
        obtain ⟨h1, h2, h3⟩ := hturn i (π.1 i) (π.2 i)
        exact ⟨f i 0, f (π.1 i) 1, f (π.2 i) 2, rfl, h1, h2, h3⟩
  have hB_inj : Function.Injective B := by
    intro π σ heq
    have hpair (i : Fin m) : π.1 i = σ.1 i ∧ π.2 i = σ.2 i := by
      have hmem : tri π i ∈ B σ := by rw [← heq]; simp [B]
      rcases Finset.mem_insert.mp hmem with hsing | himg
      · exfalso
        have h0 : f i 0 ∈ ({p} : Finset (Fin n)) := by rw [← hsing]; simp [tri]
        exact hfp i 0 (Finset.mem_singleton.mp h0)
      · rcases Finset.mem_image.mp himg with ⟨j, _, htri_eq⟩
        have h0 : f i 0 ∈ tri σ j := by rw [htri_eq]; simp [tri]
        rw [hmem_tri] at h0
        have hij : i = j := by
          rcases h0 with h | h | h
          · exact (hfinj i j 0 0 h).1
          · exfalso; exact absurd (hfinj i (σ.1 j) 0 1 h).2 (by decide)
          · exfalso; exact absurd (hfinj i (σ.2 j) 0 2 h).2 (by decide)
        subst j
        have h1 : f (π.1 i) 1 ∈ tri σ i := by rw [htri_eq]; simp [tri]
        have h2 : f (π.2 i) 2 ∈ tri σ i := by rw [htri_eq]; simp [tri]
        rw [hmem_tri] at h1 h2
        refine ⟨?_, ?_⟩
        · rcases h1 with h | h | h
          · exfalso; exact absurd (hfinj (π.1 i) i 1 0 h).2 (by decide)
          · exact (hfinj (π.1 i) (σ.1 i) 1 1 h).1
          · exfalso; exact absurd (hfinj (π.1 i) (σ.2 i) 1 2 h).2 (by decide)
        · rcases h2 with h | h | h
          · exfalso; exact absurd (hfinj (π.2 i) i 2 0 h).2 (by decide)
          · exfalso; exact absurd (hfinj (π.2 i) (σ.1 i) 2 1 h).2 (by decide)
          · exact (hfinj (π.2 i) (σ.2 i) 2 2 h).1
    refine Prod.ext (Equiv.ext fun i => (hpair i).1) (Equiv.ext fun i => (hpair i).2)
  have hsub : Set.range B ⊆ covers := by rintro _ ⟨π, rfl⟩; exact hB_mem π
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hB_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, ← sq] at hle
  exact hle

private theorem crossing_grid_bound (r : ℕ) (hr : 4 ≤ r) :
    let n := (r - 1) * (2 + 1) + 1
    ∀ (t : Fin n → Fin n → Fin n → Bool)
      (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool),
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers : Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    (∃ (c0 b0 : Fin n) (X0 : Fin (r - 1) → Fin n) (X1 : Fin (r - 2) → Fin n)
        (X2 : Fin (r - 1) → Fin n),
      c0 ≠ b0 ∧
      Function.Injective X0 ∧ Function.Injective X1 ∧ Function.Injective X2 ∧
      (∀ i, X0 i ≠ c0 ∧ X0 i ≠ b0) ∧
      (∀ u, X1 u ≠ c0 ∧ X1 u ≠ b0) ∧
      (∀ j, X2 j ≠ c0 ∧ X2 j ≠ b0) ∧
      (∀ i u, X0 i ≠ X1 u) ∧ (∀ i j, X0 i ≠ X2 j) ∧ (∀ u j, X1 u ≠ X2 j) ∧
      (∀ i j, ∃ a b c d,
        ({a, b} : Finset (Fin n)) = {X0 i, b0} ∧
        ({c, d} : Finset (Fin n)) = {c0, X2 j} ∧
        t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
        ∀ i' u j', i' ≠ i → j' ≠ j →
          s a b c d (X0 i') (X1 u) ∧
          s a b c d (X1 u) (X2 j') ∧
          s a b c d (X2 j') (X0 i'))) →
    (r - 1).factorial ^ 2 ≤ Set.ncard covers := by
  classical
  dsimp only
  intro t s ⟨c0, b0, X0, X1, X2, hcb, hX0, hX1, hX2, h0cb, h1cb, h2cb, h01, h02, h12, hgrid⟩
  let n := (r - 1) * (2 + 1) + 1
  let skip (i : Fin (r - 1)) (u : Fin (r - 2)) : Fin (r - 1) :=
    if u.val < i.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
  have hskip_ne (i : Fin (r - 1)) (u : Fin (r - 2)) : skip i u ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [skip] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  have hskip_inj (i : Fin (r - 1)) : Function.Injective (skip i) := by
    intro u1 u2 h
    have hv := congrArg Fin.val h
    dsimp [skip] at hv
    by_cases h1 : u1.val < i.val <;> by_cases h2 : u2.val < i.val <;>
      simp only [h1, h2, ↓reduceIte] at hv <;> ext <;> omega
  have hskip_surj (i i' : Fin (r - 1)) (hne : i' ≠ i) : ∃ u : Fin (r - 2), skip i u = i' := by
    have hne_v : i'.val ≠ i.val := fun h => hne (Fin.ext h)
    by_cases hlt : i'.val < i.val
    · refine ⟨⟨i'.val, by omega⟩, ?_⟩
      ext; dsimp [skip]; rw [if_pos hlt]
    · refine ⟨⟨i'.val - 1, by omega⟩, ?_⟩
      have hgt : ¬ (i'.val - 1 < i.val) := by omega
      ext; dsimp [skip]; rw [if_neg hgt]; dsimp; omega
  let S_piv : Finset (Fin n) := {c0, b0}
  let S0 : Finset (Fin n) := Finset.univ.image X0
  let S1 : Finset (Fin n) := Finset.univ.image X1
  let S2 : Finset (Fin n) := Finset.univ.image X2
  have hd_piv_0 : Disjoint S_piv S0 := by
    rw [Finset.disjoint_left]
    intro x hx h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
    simp only [S_piv, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact (h0cb i).1 h
    · exact (h0cb i).2 h
  have hd_piv0_1 : Disjoint (S_piv ∪ S0) S1 := by
    rw [Finset.disjoint_left]
    intro x hx h1
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    simp only [S_piv, S0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (h | h) | ⟨i, h⟩
    · exact (h1cb u).1 h
    · exact (h1cb u).2 h
    · exact h01 i u h
  have hd_all_2 : Disjoint ((S_piv ∪ S0) ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro x hx h2
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    simp only [S_piv, S0, S1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((h | h) | ⟨i, h⟩) | ⟨u, h⟩
    · exact (h2cb j).1 h
    · exact (h2cb j).2 h
    · exact h02 i j h
    · exact h12 u j h
  have huniv : ((S_piv ∪ S0) ∪ S1) ∪ S2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd_all_2, Finset.card_union_of_disjoint hd_piv0_1,
      Finset.card_union_of_disjoint hd_piv_0]
    have hcp : S_piv.card = 2 := Finset.card_pair hcb
    rw [hcp, Finset.card_image_of_injective _ hX0, Finset.card_image_of_injective _ hX1,
      Finset.card_image_of_injective _ hX2]
    simp only [Finset.card_univ, Fintype.card_fin, n]
    omega
  let Params := (Fin (r - 1) × Fin (r - 1)) × (Equiv.Perm (Fin (r - 2)) × Equiv.Perm (Fin (r - 2)))
  let e1 (p : Params) : Finset (Fin n) := {X0 p.1.1, b0}
  let e2 (p : Params) : Finset (Fin n) := {c0, X2 p.1.2}
  let tri (p : Params) (u : Fin (r - 2)) : Finset (Fin n) :=
    {X0 (skip p.1.1 u), X1 (p.2.1 u), X2 (skip p.1.2 (p.2.2 u))}
  let B (p : Params) : Finset (Finset (Fin n)) :=
    insert (e1 p) (insert (e2 p) (Finset.univ.image (tri p)))
  have hb0_notin_e2 (p : Params) : b0 ∉ e2 p := by
    simp only [e2, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hcb.symm, (h2cb p.1.2).2.symm⟩
  have hb0_notin_tri (p : Params) (u : Fin (r - 2)) : b0 ∉ tri p u := by
    simp only [tri, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(h0cb _).2.symm, (h1cb _).2.symm, (h2cb _).2.symm⟩
  have hc0_notin_e1 (p : Params) : c0 ∉ e1 p := by
    simp only [e1, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(h0cb p.1.1).1.symm, hcb⟩
  have hc0_notin_tri (p : Params) (u : Fin (r - 2)) : c0 ∉ tri p u := by
    simp only [tri, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(h0cb _).1.symm, (h1cb _).1.symm, (h2cb _).1.symm⟩
  have he1_ne_e2 (p : Params) : e1 p ≠ e2 p := by
    intro h; exact hb0_notin_e2 p (by rw [← h]; simp [e1])
  have he1_notin_tris (p : Params) : e1 p ∉ Finset.univ.image (tri p) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u h; exact hb0_notin_tri p u (by rw [h]; simp [e1])
  have he2_notin_tris (p : Params) : e2 p ∉ Finset.univ.image (tri p) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u h; exact hc0_notin_tri p u (by rw [h]; simp [e2])
  have htri_inj (p : Params) : Function.Injective (tri p) := by
    intro u1 u2 heq
    have hmem : X0 (skip p.1.1 u1) ∈ tri p u2 := by rw [← heq]; simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact hskip_inj p.1.1 (hX0 h)
    · exfalso; exact h01 _ _ h
    · exfalso; exact h02 _ _ h
  let covers : Set (Finset (Finset (Fin n))) :=
    {C | C.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ C ∧ u ∈ b) ∧
      ((∃ q, {q} ∈ C ∧ ∀ b ∈ C, b = {q} ∨
          (∃ i j k, b = {i,j,k} ∧ t i j q ∧ t j k q ∧ t k i q)) ∨
       (∃ a b c d, {a,b} ∈ C ∧ {c,d} ∈ C ∧
          t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
          ∀ w ∈ C, w = {a,b} ∨ w = {c,d} ∨
            (∃ i j k, w = {i,j,k} ∧ s a b c d i j ∧ s a b c d j k ∧ s a b c d k i)))}
  have hB_mem (p : Params) : B p ∈ covers := by
    refine ⟨?_, ?_, ?_⟩
    · have h1not : e1 p ∉ insert (e2 p) (Finset.univ.image (tri p)) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨he1_ne_e2 p, he1_notin_tris p⟩
      rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem (he2_notin_tris p),
        Finset.card_image_of_injective _ (htri_inj p), Finset.card_univ, Fintype.card_fin]
      omega
    · intro x
      have hx : x ∈ ((S_piv ∪ S0) ∪ S1) ∪ S2 := by rw [huniv]; exact Finset.mem_univ x
      simp only [S_piv, S0, S1, S2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (((rfl | rfl) | ⟨i', rfl⟩) | ⟨u', rfl⟩) | ⟨j', rfl⟩
      · refine ⟨e2 p, ⟨by simp [B], by simp [e2]⟩, ?_⟩
        rintro b ⟨hbB, hcb_in⟩
        rcases Finset.mem_insert.mp hbB with rfl | hbB2
        · exfalso; exact hc0_notin_e1 p hcb_in
        · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
          · rfl
          · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
            exfalso; exact hc0_notin_tri p u hcb_in
      · refine ⟨e1 p, ⟨by simp [B], by simp [e1]⟩, ?_⟩
        rintro b ⟨hbB, hbb_in⟩
        rcases Finset.mem_insert.mp hbB with rfl | hbB2
        · rfl
        · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
          · exfalso; exact hb0_notin_e2 p hbb_in
          · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
            exfalso; exact hb0_notin_tri p u hbb_in
      · by_cases hi : i' = p.1.1
        · subst hi
          refine ⟨e1 p, ⟨by simp [B], by simp [e1]⟩, ?_⟩
          rintro b ⟨hbB, hxb⟩
          rcases Finset.mem_insert.mp hbB with rfl | hbB2
          · rfl
          · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
            · exfalso
              simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h
              · exact (h0cb p.1.1).1 h
              · exact h02 p.1.1 p.1.2 h
            · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
              exfalso
              simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h | h
              · exact hskip_ne p.1.1 u (hX0 h).symm
              · exact h01 _ _ h
              · exact h02 _ _ h
        · obtain ⟨u0, hu0⟩ := hskip_surj p.1.1 i' hi
          refine ⟨tri p u0, ⟨by simp [B], by simp [tri, hu0]⟩, ?_⟩
          rintro b ⟨hbB, hxb⟩
          rcases Finset.mem_insert.mp hbB with rfl | hbB2
          · exfalso
            simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hxb
            rcases hxb with h | h
            · exact hi (hX0 h)
            · exact (h0cb i').2 h
          · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
            · exfalso
              simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h
              · exact (h0cb i').1 h
              · exact h02 i' p.1.2 h
            · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
              simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h | h
              · have hu_eq : u = u0 := hskip_inj p.1.1 ((hX0 h).symm.trans hu0.symm)
                rw [hu_eq]
              · exfalso; exact h01 _ _ h
              · exfalso; exact h02 _ _ h
      · let u0 := p.2.1.symm u'
        refine ⟨tri p u0, ⟨by simp [B], by simp [tri, u0]⟩, ?_⟩
        rintro b ⟨hbB, hxb⟩
        rcases Finset.mem_insert.mp hbB with rfl | hbB2
        · exfalso
          simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hxb
          rcases hxb with h | h
          · exact h01 _ _ h.symm
          · exact (h1cb u').2 h
        · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
          · exfalso
            simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hxb
            rcases hxb with h | h
            · exact (h1cb u').1 h
            · exact h12 u' _ h
          · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
            simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxb
            rcases hxb with h | h | h
            · exfalso; exact h01 _ _ h.symm
            · have hu_eq : u0 = u := by dsimp [u0]; rw [hX1 h, Equiv.symm_apply_apply]
              rw [hu_eq]
            · exfalso; exact h12 _ _ h
      · by_cases hj : j' = p.1.2
        · subst hj
          refine ⟨e2 p, ⟨by simp [B], by simp [e2]⟩, ?_⟩
          rintro b ⟨hbB, hxb⟩
          rcases Finset.mem_insert.mp hbB with rfl | hbB2
          · exfalso
            simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hxb
            rcases hxb with h | h
            · exact h02 _ _ h.symm
            · exact (h2cb p.1.2).2 h
          · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
            · rfl
            · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
              exfalso
              simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h | h
              · exact h02 _ _ h.symm
              · exact h12 _ _ h.symm
              · exact hskip_ne p.1.2 (p.2.2 u) (hX2 h).symm
        · obtain ⟨v0, hv0⟩ := hskip_surj p.1.2 j' hj
          let u0 := p.2.2.symm v0
          have hvu : skip p.1.2 (p.2.2 u0) = j' := by dsimp [u0]; rw [Equiv.apply_symm_apply, hv0]
          refine ⟨tri p u0, ⟨by simp [B], by simp [tri, hvu]⟩, ?_⟩
          rintro b ⟨hbB, hxb⟩
          rcases Finset.mem_insert.mp hbB with rfl | hbB2
          · exfalso
            simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hxb
            rcases hxb with h | h
            · exact h02 _ _ h.symm
            · exact (h2cb j').2 h
          · rcases Finset.mem_insert.mp hbB2 with rfl | hbi
            · exfalso
              simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h
              · exact (h2cb j').1 h
              · exact hj (hX2 h)
            · rcases Finset.mem_image.mp hbi with ⟨u, _, rfl⟩
              simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hxb
              rcases hxb with h | h | h
              · exfalso; exact h02 _ _ h.symm
              · exfalso; exact h12 _ _ h.symm
              · have hv_eq : p.2.2 u = v0 := hskip_inj p.1.2 ((hX2 h).symm.trans hv0.symm)
                have hu_eq : u = u0 := by dsimp [u0]; rw [← hv_eq, Equiv.symm_apply_apply]
                rw [hu_eq]
    · right
      obtain ⟨a, b, c, d, hab_eq, hcd_eq, ht1, ht2, ht3, ht4, htris⟩ := hgrid p.1.1 p.1.2
      refine ⟨a, b, c, d, ?_, ?_, ht1, ht2, ht3, ht4, ?_⟩
      · rw [hab_eq]; simp [B, e1]
      · rw [hcd_eq]; simp [B, e2]
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · left; exact hab_eq.symm
        · rcases Finset.mem_insert.mp hw2 with rfl | hwi
          · right; left; exact hcd_eq.symm
          · rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
            right; right
            obtain ⟨hs1, hs2, hs3⟩ :=
              htris (skip p.1.1 u) (p.2.1 u) (skip p.1.2 (p.2.2 u))
                (hskip_ne p.1.1 u) (hskip_ne p.1.2 (p.2.2 u))
            exact ⟨X0 (skip p.1.1 u), X1 (p.2.1 u), X2 (skip p.1.2 (p.2.2 u)), rfl, hs1, hs2, hs3⟩
  have hB_inj : Function.Injective B := by
    intro p q heq
    have hi_eq : p.1.1 = q.1.1 := by
      have hm1 : e1 p ∈ B q := by rw [← heq]; simp [B]
      rcases Finset.mem_insert.mp hm1 with h1 | hm2
      · have hx : X0 p.1.1 ∈ e1 q := by rw [← h1]; simp [e1]
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h
        · exact hX0 h
        · exfalso; exact (h0cb p.1.1).2 h
      · rcases Finset.mem_insert.mp hm2 with h2 | hmi
        · exfalso; exact hb0_notin_e2 q (by rw [← h2]; simp [e1])
        · rcases Finset.mem_image.mp hmi with ⟨u, _, h3⟩
          exfalso; exact hb0_notin_tri q u (by rw [h3]; simp [e1])
    have hj_eq : p.1.2 = q.1.2 := by
      have hm1 : e2 p ∈ B q := by rw [← heq]; simp [B]
      rcases Finset.mem_insert.mp hm1 with h1 | hm2
      · exfalso; exact hc0_notin_e1 q (by rw [← h1]; simp [e2])
      · rcases Finset.mem_insert.mp hm2 with h2 | hmi
        · have hx : X2 p.1.2 ∈ e2 q := by rw [← h2]; simp [e2]
          simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exfalso; exact (h2cb p.1.2).1 h
          · exact hX2 h
        · rcases Finset.mem_image.mp hmi with ⟨u, _, h3⟩
          exfalso; exact hc0_notin_tri q u (by rw [h3]; simp [e2])
    have hp1 : p.1 = q.1 := Prod.ext hi_eq hj_eq
    have hperms (u : Fin (r - 2)) : p.2.1 u = q.2.1 u ∧ p.2.2 u = q.2.2 u := by
      have hmt : tri p u ∈ B q := by rw [← heq]; simp [B]
      rcases Finset.mem_insert.mp hmt with h1 | hm2
      · exfalso
        have hx : X1 (p.2.1 u) ∈ e1 q := by rw [← h1]; simp [tri]
        simp only [e1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h
        · exact h01 _ _ h.symm
        · exact (h1cb _).2 h
      · rcases Finset.mem_insert.mp hm2 with h2 | hmi
        · exfalso
          have hx : X1 (p.2.1 u) ∈ e2 q := by rw [← h2]; simp [tri]
          simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h
          · exact (h1cb _).1 h
          · exact h12 _ _ h
        · rcases Finset.mem_image.mp hmi with ⟨u', _, ht_eq⟩
          have hx0 : X0 (skip p.1.1 u) ∈ tri p u := by simp [tri]
          rw [← ht_eq] at hx0
          simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx0
          have hu_eq : u = u' := by
            rcases hx0 with h | h | h
            · rw [hi_eq] at h; exact hskip_inj q.1.1 (hX0 h)
            · exfalso; exact h01 _ _ h
            · exfalso; exact h02 _ _ h
          subst u'
          have hx1 : X1 (p.2.1 u) ∈ tri q u := by rw [ht_eq]; simp [tri]
          have hx2 : X2 (skip p.1.2 (p.2.2 u)) ∈ tri q u := by rw [ht_eq]; simp [tri]
          simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          refine ⟨?_, ?_⟩
          · rcases hx1 with h | h | h
            · exfalso; exact h01 _ _ h.symm
            · exact hX1 h
            · exfalso; exact h12 _ _ h
          · rcases hx2 with h | h | h
            · exfalso; exact h02 _ _ h.symm
            · exfalso; exact h12 _ _ h.symm
            · rw [hj_eq] at h; exact hskip_inj q.1.2 (hX2 h)
    exact Prod.ext hp1
      (Prod.ext (Equiv.ext fun u => (hperms u).1) (Equiv.ext fun u => (hperms u).2))
  have hsub : Set.range B ⊆ covers := by rintro _ ⟨p, rfl⟩; exact hB_mem p
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hB_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin] at hle
  have hfac : (r - 1).factorial ^ 2 =
      ((r - 1) * (r - 1)) * ((r - 2).factorial * (r - 2).factorial) := by
    have hstep : r - 1 = (r - 2) + 1 := by omega
    rw [hstep, Nat.factorial_succ]
    ring
  rwa [← hfac] at hle

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1.H3]
  intro r hr t s hext
  rcases hext with hsec | hgrid
  · exact
      OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H3.sector_covers_bound
        r hr t s hsec
  · exact
      OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H3.crossing_grid_bound
        r hr t s hgrid

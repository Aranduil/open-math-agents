import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H1

private lemma mk_emb3 {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Fin 3 ↪ Fin n, e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  refine ⟨⟨![a, b, c], ?_⟩, rfl, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]

private lemma perm_covers_le {r n : ℕ} (q : Fin n → ℚ × ℚ) (σ : Equiv.Perm (Fin n)) :
    let D (q : Fin n → ℚ × ℚ) (i j k : Fin n) :=
      ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
        ((q j).2 - (q i).2) * ((q k).1 - (q i).1)
    let L (q : Fin n → ℚ × ℚ) (a b c d u v : Fin n) :=
      D q c d b * D q u v a - D q c d a * D q u v b
    let turns (q : Fin n → ℚ × ℚ) := fun i j k => decide (0 < D q i j k)
    let sides (q : Fin n → ℚ × ℚ) := fun a b c d u v => decide (0 < L q a b c d u v)
    let triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) :=
      ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i
    let covers (t : Fin n → Fin n → Fin n → Bool)
        (s : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Bool) :
        Set (Finset (Finset (Fin n))) :=
      {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
        ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
         (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
            t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
            ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}
    Set.ncard (covers (turns (q ∘ σ)) (sides (q ∘ σ))) ≤
      Set.ncard (covers (turns q) (sides q)) := by
  classical
  intro D L turns sides triangle covers
  let mapSet : Finset (Fin n) ↪ Finset (Fin n) :=
    ⟨fun b => b.map σ.toEmbedding, Finset.map_injective σ.toEmbedding⟩
  let mapCover : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun B => B.map mapSet
  have hmapCover_inj : Function.Injective mapCover := Finset.map_injective mapSet
  have hmap_pair : ∀ x y : Fin n, mapSet {x, y} = {σ x, σ y} := by
    intro x y; ext z; simp [mapSet]
  have hmap_tri : ∀ x y z : Fin n, mapSet {x, y, z} = {σ x, σ y, σ z} := by
    intro x y z; ext w; simp [mapSet]
  have hsub : mapCover '' covers (turns (q ∘ σ)) (sides (q ∘ σ)) ⊆
      covers (turns q) (sides q) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [mapCover] using hB.1
    · intro u
      obtain ⟨b0, ⟨hb0B, hvb0⟩, hb0_uniq⟩ := hB.2.1 (σ.symm u)
      refine ⟨mapSet b0, ⟨Finset.mem_map_of_mem mapSet hb0B, ?_⟩, ?_⟩
      · simpa [mapSet] using hvb0
      · rintro b1 ⟨hb1B, hub1⟩
        rcases Finset.mem_map.mp hb1B with ⟨b2, hb2B, rfl⟩
        have hvb2 : σ.symm u ∈ b2 := by
          rcases Finset.mem_map.mp hub1 with ⟨w, hw, hw_eq⟩
          have hw_symm : w = σ.symm u := by simpa using congrArg σ.symm hw_eq
          rwa [← hw_symm]
        rw [hb0_uniq b2 ⟨hb2B, hvb2⟩]
    · rcases hB.2.2 with ⟨p, hpB, hp_all⟩ | ⟨a, b, c, d, habB, hcdB, h1, h2, h3, h4, h_all⟩
      · left
        refine ⟨σ p, ?_, ?_⟩
        · have hsing : mapSet {p} = {σ p} := by ext z; simp [mapSet]
          rw [← hsing]; exact Finset.mem_map_of_mem mapSet hpB
        · intro w hw
          rcases Finset.mem_map.mp hw with ⟨b, hbB, rfl⟩
          rcases hp_all b hbB with rfl | ⟨i, j, k, rfl, hij, hjk, hki⟩
          · left; ext z; simp [mapSet]
          · right; exact ⟨σ i, σ j, σ k, hmap_tri i j k, hij, hjk, hki⟩
      · right
        refine ⟨σ a, σ b, σ c, σ d, ?_, ?_, h1, h2, h3, h4, ?_⟩
        · rw [← hmap_pair a b]; exact Finset.mem_map_of_mem mapSet habB
        · rw [← hmap_pair c d]; exact Finset.mem_map_of_mem mapSet hcdB
        · intro w hw
          rcases Finset.mem_map.mp hw with ⟨b0, hb0B, rfl⟩
          rcases h_all b0 hb0B with rfl | rfl | ⟨i, j, k, rfl, hij, hjk, hki⟩
          · left; exact hmap_pair a b
          · right; left; exact hmap_pair c d
          · right; right; exact ⟨σ i, σ j, σ k, hmap_tri i j k, hij, hjk, hki⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_image_of_injective _ hmapCover_inj] at h1

private lemma exists_radial_perm {m : ℕ} (hm : 6 ≤ m) (q : Fin (m + 1) → ℚ × ℚ)
    (hD : ∀ e : Fin 3 ↪ Fin (m + 1),
      ((q (e 1)).1 - (q (e 0)).1) * ((q (e 2)).2 - (q (e 0)).2) -
        ((q (e 1)).2 - (q (e 0)).2) * ((q (e 2)).1 - (q (e 0)).1) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (m + 1)),
      ∀ i j : Fin (m + 1), 0 < i.val → i < j →
        0 < ((q (σ i)).1 - (q (σ 0)).1) * ((q (σ j)).2 - (q (σ 0)).2) -
          ((q (σ i)).2 - (q (σ 0)).2) * ((q (σ j)).1 - (q (σ 0)).1) := by
  classical
  let π1 : Equiv.Perm (Fin (m + 1)) := Tuple.sort (fun k : Fin (m + 1) => (q k).1)
  have hmono1 : Monotone (fun k : Fin (m + 1) => (q (π1 k)).1) :=
    Tuple.monotone_sort (fun k : Fin (m + 1) => (q k).1)
  let minX : ℚ := (q (π1 0)).1
  have hminX : ∀ k : Fin (m + 1), minX ≤ (q k).1 := by
    intro k
    have h0 : (0 : Fin (m + 1)) ≤ π1.symm k := Nat.zero_le _
    simpa [minX] using hmono1 h0
  let baseY : ℚ := (q (π1 0)).2
  let key0 (k : Fin (m + 1)) : ℚ :=
    if (q k).1 = minX then (q k).2 else baseY + 1 + |(q k).2|
  let π2 : Equiv.Perm (Fin (m + 1)) := Tuple.sort key0
  have hmono2 : Monotone (key0 ∘ π2) := Tuple.monotone_sort key0
  let p0 : Fin (m + 1) := π2 0
  have hp0_le : key0 p0 ≤ key0 (π1 0) := by
    have h0 : (0 : Fin (m + 1)) ≤ π2.symm (π1 0) := Nat.zero_le _
    simpa [p0] using hmono2 h0
  have hp0_key1 : key0 (π1 0) = baseY := by simp [key0, minX, baseY]
  have hp0_x_eq : (q p0).1 = minX := by
    by_contra hne
    have hk : key0 p0 = baseY + 1 + |(q p0).2| := if_neg hne
    have habs : 0 ≤ |(q p0).2| := abs_nonneg _
    linarith
  have hp0_xmin : ∀ k : Fin (m + 1), (q p0).1 ≤ (q k).1 := by
    intro k; rw [hp0_x_eq]; exact hminX k
  have hp0_ymin : ∀ k : Fin (m + 1), (q k).1 = (q p0).1 → (q p0).2 ≤ (q k).2 := by
    intro k hkx
    have h0 : (0 : Fin (m + 1)) ≤ π2.symm k := Nat.zero_le _
    have hkle : key0 p0 ≤ key0 k := by simpa [p0] using hmono2 h0
    have hk1 : key0 p0 = (q p0).2 := if_pos hp0_x_eq
    have hk2 : key0 k = (q k).2 := if_pos (hkx.trans hp0_x_eq)
    linarith
  let σ0 : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 p0
  let q1 : Fin (m + 1) → ℚ × ℚ := q ∘ σ0
  have hq1_0 : q1 0 = q p0 := by simp [q1, σ0]
  have hD1 : ∀ {a b c : Fin (m + 1)}, a ≠ b → a ≠ c → b ≠ c →
      ((q1 b).1 - (q1 a).1) * ((q1 c).2 - (q1 a).2) -
        ((q1 b).2 - (q1 a).2) * ((q1 c).1 - (q1 a).1) ≠ 0 := by
    intro a b c hab hac hbc
    obtain ⟨e, ha, hb, hc⟩ := mk_emb3 hab hac hbc
    have h := hD (e.trans σ0.toEmbedding)
    simpa [q1, ha, hb, hc] using h
  have hq1_ne0 : ∀ j : Fin m, q1 j.succ ≠ q1 0 := by
    intro j heq
    let w : Fin (m + 1) := if j.succ = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have h0w : (0 : Fin (m + 1)) ≠ w := by
      by_cases hj1 : j.succ = ⟨1, by omega⟩ <;> simp [w, hj1, Fin.ext_iff]
    have hjw : j.succ ≠ w := by
      by_cases hj1 : j.succ = ⟨1, by omega⟩
      · simp [w, hj1, Fin.ext_iff]
      · simp [w, hj1]
    have hdet := hD1 h0j h0w hjw
    rw [heq] at hdet; ring_nf at hdet; exact hdet rfl
  let dx (j : Fin m) : ℚ := (q1 j.succ).1 - (q1 0).1
  let dy (j : Fin m) : ℚ := (q1 j.succ).2 - (q1 0).2
  have hdx_nonneg : ∀ j : Fin m, 0 ≤ dx j := by
    intro j; dsimp [dx, q1]; rw [Equiv.swap_apply_left]; linarith [hp0_xmin (σ0 j.succ)]
  have hdy_pos_of_dx0 : ∀ j : Fin m, dx j = 0 → 0 < dy j := by
    intro j hdx0
    have hxeq : (q (σ0 j.succ)).1 = (q p0).1 := by
      dsimp [dx, q1] at hdx0; rw [Equiv.swap_apply_left] at hdx0; linarith
    have hyle : (q p0).2 ≤ (q (σ0 j.succ)).2 := hp0_ymin (σ0 j.succ) hxeq
    have hyne : (q (σ0 j.succ)).2 ≠ (q p0).2 := by
      intro hyeq; apply hq1_ne0 j; rw [hq1_0]; exact Prod.ext hxeq hyeq
    dsimp [dy, q1]; rw [Equiv.swap_apply_left]
    exact lt_of_le_of_ne (by linarith) (by intro h; exact hyne (by linarith))
  let M : ℚ := 1 + ∑ j : Fin m, |dy j / dx j|
  let slopeKey (j : Fin m) : ℚ := if dx j = 0 then M else dy j / dx j
  let τ : Equiv.Perm (Fin m) := Tuple.sort slopeKey
  have hmono_slope : Monotone (slopeKey ∘ τ) := Tuple.monotone_sort slopeKey
  let σ1 : Equiv.Perm (Fin (m + 1)) := {
    toFun := Fin.cases 0 (fun j => (τ j).succ)
    invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
    left_inv := fun k => by refine Fin.cases ?_ ?_ k <;> simp
    right_inv := fun k => by refine Fin.cases ?_ ?_ k <;> simp
  }
  refine ⟨σ1.trans σ0, ?_⟩
  intro i j hi hij
  let i0 : Fin m := ⟨i.val - 1, by omega⟩
  let j0 : Fin m := ⟨j.val - 1, by omega⟩
  have hi_eq : i = i0.succ := by ext; dsimp [i0]; omega
  have hj_eq : j = j0.succ := by ext; dsimp [j0]; omega
  have hij0 : i0 < j0 := by rw [Fin.lt_def] at hij ⊢; dsimp [i0, j0]; omega
  have hσ_0 : (σ1.trans σ0) 0 = σ0 0 := by simp [σ1]
  have hσ_i : (σ1.trans σ0) i = σ0 (τ i0).succ := by rw [hi_eq]; simp [σ1]
  have hσ_j : (σ1.trans σ0) j = σ0 (τ j0).succ := by rw [hj_eq]; simp [σ1]
  rw [hσ_0, hσ_i, hσ_j]
  change 0 < dx (τ i0) * dy (τ j0) - dy (τ i0) * dx (τ j0)
  have hτ_ne : τ i0 ≠ τ j0 := fun h => (ne_of_lt hij0) (τ.injective h)
  have hsucc_ne : (τ i0).succ ≠ (τ j0).succ := fun h => hτ_ne (Fin.succ_inj.mp h)
  have hdet_ne : dx (τ i0) * dy (τ j0) - dy (τ i0) * dx (τ j0) ≠ 0 :=
    hD1 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm hsucc_ne
  have hkey_le : slopeKey (τ i0) ≤ slopeKey (τ j0) := hmono_slope (le_of_lt hij0)
  by_cases hxi : dx (τ i0) = 0
  · by_cases hxj : dx (τ j0) = 0
    · exfalso; apply hdet_ne; rw [hxi, hxj]; ring
    · exfalso
      have hki : slopeKey (τ i0) = M := if_pos hxi
      have hkj : slopeKey (τ j0) = dy (τ j0) / dx (τ j0) := if_neg hxj
      have hle_abs : dy (τ j0) / dx (τ j0) ≤ |dy (τ j0) / dx (τ j0)| := le_abs_self _
      have habs_sum : |dy (τ j0) / dx (τ j0)| ≤ ∑ u : Fin m, |dy u / dx u| :=
        Finset.single_le_sum (fun u _ => abs_nonneg (dy u / dx u)) (Finset.mem_univ (τ j0))
      dsimp [M] at hki; linarith
  · have hxi_pos : 0 < dx (τ i0) := lt_of_le_of_ne (hdx_nonneg _) (Ne.symm hxi)
    by_cases hxj : dx (τ j0) = 0
    · have hyj_pos : 0 < dy (τ j0) := hdy_pos_of_dx0 (τ j0) hxj
      rw [hxj, mul_zero, sub_zero]; exact mul_pos hxi_pos hyj_pos
    · have hxj_pos : 0 < dx (τ j0) := lt_of_le_of_ne (hdx_nonneg _) (Ne.symm hxj)
      have hki : slopeKey (τ i0) = dy (τ i0) / dx (τ i0) := if_neg hxi
      have hkj : slopeKey (τ j0) = dy (τ j0) / dx (τ j0) := if_neg hxj
      rw [hki, hkj, div_le_div_iff₀ hxi_pos hxj_pos] at hkey_le
      have hnonneg : 0 ≤ dx (τ i0) * dy (τ j0) - dy (τ i0) * dx (τ j0) := by linarith
      exact lt_of_le_of_ne hnonneg (Ne.symm hdet_ne)

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1.H1]
  intro r hr q hreg
  let m := (r - 1) * (2 + 1)
  have hm : 6 ≤ m := by dsimp [m]; omega
  obtain ⟨σ, hrad⟩ :=
    OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H1.exists_radial_perm
      (m := m) hm q hreg.1
  refine ⟨q ∘ σ,
    ⟨fun e => hreg.1 (e.trans σ.toEmbedding), fun e => hreg.2 (e.trans σ.toEmbedding)⟩,
    hrad,
    OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H4_R1_H1_R1_H1.perm_covers_le
      (r := r) (n := m + 1) q σ⟩

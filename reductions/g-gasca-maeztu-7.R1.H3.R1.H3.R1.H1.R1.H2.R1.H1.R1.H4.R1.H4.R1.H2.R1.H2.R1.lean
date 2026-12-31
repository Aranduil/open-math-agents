import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Split the three-point cut case into coordinate-free subcases

Using generic linear evaluation on the kernel basis `M` produced by `sweep`
and the `E`-invariant duality `(X, Y, Z, W, P, S) ↦ (W, Z, Y, X, P⁻¹, P⁻¹ ∘ S)`,
eliminate the Gaussian-elimination matrix `M`, the link list, and `E`-invariance
for the subcases where `P` either stabilizes the cut `T` (Case A) or preserves
`T` on exactly four matchings (Case B, `|K| = 4`).
Original degree-seven problem by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
open Finset Function
open scoped Classical

/-- Case A: `S`-stable `3`-cut `T` preserved by every matching `P h`. -/
def H1 : Prop :=
  ¬ ∃ (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (T : Finset (Fin 7)),
    T.card = 3 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧ (∀ i, ∃ h, P h i ≠ i) ∧
    Injective X ∧ Injective Y ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, S h i ∈ T ↔ i ∈ T) ∧
    (∀ h i, P h i ∈ T ↔ i ∈ T) ∧
    (∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G)

/-- Case B (`|K| = 4`): `S`-stable `3`-cut `T` preserved by exactly four matchings `P h`. -/
def H2 : Prop :=
  ¬ ∃ (X Y : Fin 7 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (T : Finset (Fin 7)),
    T.card = 3 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧ (∀ i, ∃ h, P h i ≠ i) ∧
    Injective X ∧ Injective Y ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, S h i ∈ T ↔ i ∈ T) ∧
    (univ.filter fun h => ∀ i ∈ T, P h i ∈ T).card = 4 ∧
    (∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G)

/-- Case B (`|K| ≠ 4, |K| ≤ 5`): `S`-stable `3`-cut `T` with full dual and incidence data. -/
def H3 : Prop :=
  ¬ ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (T : Finset (Fin 7)),
    T.card = 3 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧ (∀ i, ∃ h, P h i ≠ i) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧
    Injective (fun i => X i - Z i) ∧ 6 ≤ (univ.image fun i => X i + Y i).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ h i, S h i ∈ T ↔ i ∈ T) ∧
    (univ.filter fun h => ∀ i ∈ T, P h i ∈ T).card ≠ 4 ∧
    (univ.filter fun h => ∀ i ∈ T, P h i ∈ T).card ≤ 5 ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G)

/-- Case B (`|K| ≠ 4, |K| ≤ 5`): `E`-stable `3`-cut `T` with full dual and incidence data. -/
def H4 : Prop :=
  ¬ ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (P S : Fin 6 → Equiv.Perm (Fin 7)) (T : Finset (Fin 7)),
    T.card = 3 ∧ P 0 = Equiv.refl _ ∧ S 0 = Equiv.refl _ ∧ (∀ i, ∃ h, P h i ≠ i) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧
    Injective (fun i => X i - Z i) ∧ 6 ≤ (univ.image fun i => X i + Y i).card ∧
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (∀ h i, S h ((P h).symm i) ∈ T ↔ i ∈ T) ∧
    (univ.filter fun h => ∀ i ∈ T, P h i ∈ T).card ≠ 4 ∧
    (univ.filter fun h => ∀ i ∈ T, P h i ∈ T).card ≤ 5 ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G)

lemma exists_generic_eval {I : Type} [Fintype I] (F : Finset (I → ℚ))
    (hF : ∀ v ∈ F, v ≠ 0) :
    ∃ b : I → ℚ, ∀ v ∈ F, (∑ k : I, b k * v k) ≠ 0 := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let poly (v : I → ℚ) : Polynomial ℚ :=
    ∑ k : Fin (Fintype.card I), Polynomial.C (v (e k)) * Polynomial.X ^ k.val
  have hne (v : I → ℚ) (hv : v ∈ F) : poly v ≠ 0 := by
    intro h0
    apply hF v hv
    funext i
    let k := e.symm i
    have hc : (poly v).coeff k.val = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [poly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hc
    rw [sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm]) (by simp)] at hc
    simpa [k] using hc
  let bad : Finset ℚ := F.biUnion fun v => (poly v).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i => t ^ (e.symm i).val, fun v hv h0 => ht ?_⟩
  have hroot : (poly v).eval t = 0 := by
    simp only [poly, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : ∑ k : Fin (Fintype.card I), v (e k) * t ^ k.val =
        ∑ i : I, t ^ (e.symm i).val * v i := by
      calc ∑ k : Fin (Fintype.card I), v (e k) * t ^ k.val
          = ∑ k : Fin (Fintype.card I), t ^ (e.symm (e k)).val * v (e k) :=
            sum_congr rfl fun k _ => by simp [mul_comm]
        _ = ∑ i : I, t ^ (e.symm i).val * v i :=
            Equiv.sum_comp e (fun i => t ^ (e.symm i).val * v i)
    exact hsum.trans h0
  exact mem_biUnion.mpr ⟨v, hv, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (hne v hv)).mpr hroot)⟩

lemma perm_maps_finset_iff (T : Finset (Fin 7)) (p : Equiv.Perm (Fin 7)) :
    (∀ i ∈ T, p i ∈ T) ↔ (∀ i, p i ∈ T ↔ i ∈ T) := by
  constructor
  · intro h
    have hsub : T.image p ⊆ T := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj; exact h i hi
    have hcard : (T.image p).card = T.card := card_image_of_injective _ p.injective
    have him : T.image p = T := eq_of_subset_of_card_le hsub hcard.ge
    intro i
    constructor
    · intro hp
      have hm : p i ∈ T.image p := by rw [him]; exact hp
      obtain ⟨j, hj, hjp⟩ := mem_image.mp hm
      exact p.injective hjp ▸ hj
    · exact h i
  · intro h i hi; exact (h i).mpr hi

lemma perm_symm_preserves_iff (T : Finset (Fin 7)) (p : Equiv.Perm (Fin 7)) :
    (∀ i ∈ T, p.symm i ∈ T) ↔ (∀ i ∈ T, p i ∈ T) := by
  rw [perm_maps_finset_iff, perm_maps_finset_iff]
  constructor
  · intro h i; simpa using (h (p i)).symm
  · intro h i; simpa using (h (p.symm i)).symm

lemma no_block_trade_symm (P : Fin 6 → Equiv.Perm (Fin 7))
    (nbt : ∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => P h i = j).card = (G.filter fun h => P h i = j).card) → F = G) :
    ∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => (P h).symm i = j).card =
        (G.filter fun h => (P h).symm i = j).card) → F = G := by
  intro F G hc hcnt
  refine nbt F G hc fun i j => ?_
  have e (h : Fin 6) : P h i = j ↔ (P h).symm j = i := by
    constructor
    · intro hp; rw [← hp]; simp
    · intro hp; rw [← hp]; simp
  simpa only [e] using hcnt j i

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro h₁ h₂ h₃ h₄ ⟨P, S, p₀, s₀, move, ⟨T, hT, hstab⟩, links, _, _,
    ⟨pos, hX₀, hY₀, hZ₀, hW₀, hXZ₀, hsz₀, _, _⟩, d, hits₀, sep₀⟩
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let K := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i, j)).flatten
  let C := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h, i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I → ℚ) =>
    x (j, a.2) + x (k, P a.1 a.2) - (x (j, S a.1 a.2) + x (k, S a.1 a.2))
  let v := fun (x : I → ℚ) (a : A) => x (2, a.2) + x (1, P a.1 a.2)
  let rows := C.map (law 0 1) ++ C.map (law 2 3) ++ links.map (fun e x => v x e.1 - v x e.2)
  let unit := fun (i j : I) => if i = j then (1 : ℚ) else 0
  let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match K.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  let g := fun (a : A) (k : I) => v (M k) a
  have hfull : ∀ i : I, i ∈ K := fun i => by
    simp only [K, List.mem_flatten, List.mem_ofFn]
    exact ⟨List.ofFn fun j : Fin 7 => (i.1, j), ⟨i.1, rfl⟩, List.mem_ofFn.mpr ⟨i.2, rfl⟩⟩
  have hlin : ∀ f ∈ rows, ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ u, f u = F u := by
    intro f hf
    simp only [rows, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact ⟨{ toFun := law 0 1 a
               map_add' := fun x y => by simp only [law, Pi.add_apply]; ring
               map_smul' := fun r x => by simp only [law, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ => rfl⟩
    · exact ⟨{ toFun := law 2 3 a
               map_add' := fun x y => by simp only [law, Pi.add_apply]; ring
               map_smul' := fun r x => by simp only [law, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ => rfl⟩
    · exact ⟨{ toFun := fun x => v x e.1 - v x e.2
               map_add' := fun x y => by simp only [v, Pi.add_apply]; ring
               map_smul' := fun r x => by simp only [v, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ => rfl⟩
  have hsw := (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.sweep
    K hfull rows hlin).1
  have hlaw01 (k : I) (h : Fin 6) (i : Fin 7) :
      M k (0, i) + M k (1, P h i) = M k (0, S h i) + M k (1, S h i) := by
    have hm : law 0 1 (h, i) ∈ rows := by
      apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨(h, i), by
        simp only [C, List.mem_flatten, List.mem_ofFn]
        exact ⟨List.ofFn fun j : Fin 7 => (h, j), ⟨h, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩, rfl⟩
    have this' : M k (0, i) + M k (1, P h i) - (M k (0, S h i) + M k (1, S h i)) = 0 := hsw k _ hm
    exact sub_eq_zero.mp this'
  have hlaw23 (k : I) (h : Fin 6) (i : Fin 7) :
      M k (2, i) + M k (3, P h i) = M k (2, S h i) + M k (3, S h i) := by
    have hm : law 2 3 (h, i) ∈ rows := by
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨(h, i), by
        simp only [C, List.mem_flatten, List.mem_ofFn]
        exact ⟨List.ofFn fun j : Fin 7 => (h, j), ⟨h, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩, rfl⟩
    have this' : M k (2, i) + M k (3, P h i) - (M k (2, S h i) + M k (3, S h i)) = 0 := hsw k _ hm
    exact sub_eq_zero.mp this'
  let x₀ := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n, i)
  let m₀ := fun i k => x₀ 0 i k + x₀ 1 i k
  let pairs := (univ : Finset (Fin 7 × Fin 7)).filter fun p => p.1 ≠ p.2
  let apairs := (univ : Finset (A × A)).filter fun p => g p.1 ≠ g p.2
  let bad : Finset (I → ℚ) :=
    (pairs.image fun p => fun k => x₀ 0 p.1 k - x₀ 0 p.2 k) ∪
    (pairs.image fun p => fun k => x₀ 1 p.1 k - x₀ 1 p.2 k) ∪
    (pairs.image fun p => fun k => x₀ 2 p.1 k - x₀ 2 p.2 k) ∪
    (pairs.image fun p => fun k => x₀ 3 p.1 k - x₀ 3 p.2 k) ∪
    (pairs.image fun p => fun k => (x₀ 0 p.1 k - x₀ 2 p.1 k) - (x₀ 0 p.2 k - x₀ 2 p.2 k)) ∪
    (((pairs.filter fun p => m₀ p.1 ≠ m₀ p.2)).image fun p => fun k => m₀ p.1 k - m₀ p.2 k) ∪
    (apairs.image fun p => fun k => g p.1 k - g p.2 k)
  have hbad : ∀ w ∈ bad, w ≠ 0 := by
    intro w hw h0
    have hsub : ∀ {p q : I → ℚ}, (fun k => p k - q k) = 0 → p = q := fun e =>
      funext fun k => sub_eq_zero.mp (congrFun e k)
    simp only [bad, mem_union, mem_image, mem_filter, mem_univ, true_and, pairs, apairs] at hw
    rcases hw with (((((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) |
      ⟨p, hp, rfl⟩) | ⟨p, ⟨_, hm⟩, rfl⟩) | ⟨p, hg, rfl⟩
    · exact hp (hX₀ (hsub h0))
    · exact hp (hY₀ (hsub h0))
    · exact hp (hZ₀ (hsub h0))
    · exact hp (hW₀ (hsub h0))
    · exact hp (hXZ₀ (hsub h0))
    · exact hm (hsub h0)
    · exact hg (hsub h0)
  obtain ⟨b, hb⟩ := exists_generic_eval bad hbad
  let ev (f : I → ℚ) : ℚ := ∑ k : I, b k * f k
  have hev_ne {f₁ f₂ : I → ℚ} (hmem : (fun k => f₁ k - f₂ k) ∈ bad) : ev f₁ ≠ ev f₂ := by
    intro heq
    apply hb _ hmem
    have : (∑ k : I, b k * (f₁ k - f₂ k)) = ev f₁ - ev f₂ := by
      simp only [ev, mul_sub, sum_sub_distrib]
    rw [this, heq, sub_self]
  let X i := ev (x₀ 0 i)
  let Y i := ev (x₀ 1 i)
  let Z i := ev (x₀ 2 i)
  let W i := ev (x₀ 3 i)
  let c j := ev (g (d j))
  have hpair_mem {i j : Fin 7} (ne : i ≠ j) : (i, j) ∈ pairs :=
    mem_filter.mpr ⟨mem_univ _, ne⟩
  have hX : Injective X := fun i j e => by_contra fun ne =>
    hev_ne (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(i, j), hpair_mem ne, rfl⟩))))))) e
  have hY : Injective Y := fun i j e => by_contra fun ne =>
    hev_ne (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i, j), hpair_mem ne, rfl⟩))))))) e
  have hZ : Injective Z := fun i j e => by_contra fun ne =>
    hev_ne (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨(i, j), hpair_mem ne, rfl⟩)))))) e
  have hW : Injective W := fun i j e => by_contra fun ne =>
    hev_ne (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨(i, j), hpair_mem ne, rfl⟩))))) e
  have hXZ : Injective (fun i => X i - Z i) := fun i j e => by_contra fun ne => by
    have h1 : ev (fun k => x₀ 0 i k - x₀ 2 i k) = ev (fun k => x₀ 0 j k - x₀ 2 j k) := by
      simp only [ev, mul_sub, sum_sub_distrib] at e ⊢; exact e
    exact hev_ne (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨(i, j), hpair_mem ne, rfl⟩)))) h1
  have hsz : 6 ≤ (univ.image fun i => X i + Y i).card := by
    have hle : (univ.image m₀).card ≤ (univ.image fun i => X i + Y i).card := by
      have hinj : ∀ i j : Fin 7, X i + Y i = X j + Y j → m₀ i = m₀ j := by
        intro i j e
        by_contra ne
        have hij : i ≠ j := fun h => ne (by rw [h])
        have h1 : ev (m₀ i) = ev (m₀ j) := by
          simp only [ev, m₀, mul_add, sum_add_distrib] at e ⊢; exact e
        exact hev_ne (mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(i, j), mem_filter.mpr ⟨hpair_mem hij, ne⟩, rfl⟩))) h1
      calc (univ.image m₀).card
          ≤ (univ.image (fun i => m₀ i)).card := le_rfl
        _ = (univ.image (fun i => X i + Y i)).card := by
            refine card_bij (fun y _ => ev y) ?_ ?_ ?_
            · intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hy
              exact mem_image.mpr ⟨i, mem_univ _, by simp [ev, m₀, X, Y, mul_add, sum_add_distrib]⟩
            · intro y₁ hy₁ y₂ hy₂ he
              obtain ⟨i, _, rfl⟩ := mem_image.mp hy₁
              obtain ⟨j, _, rfl⟩ := mem_image.mp hy₂
              exact hinj i j (by simpa [ev, m₀, X, Y, mul_add, sum_add_distrib] using he)
            · intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
              exact ⟨m₀ i, mem_image.mpr ⟨i, mem_univ _, rfl⟩,
                by simp [ev, m₀, X, Y, mul_add, sum_add_distrib]⟩
    exact hsz₀.trans hle
  have hadd (h : Fin 6) (i : Fin 7) : X i + Y (P h i) = X (S h i) + Y (S h i) := by
    simp only [X, Y, ev, x₀, ← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun k _ => by rw [hlaw01 k h i]
  have hdual (h : Fin 6) (i : Fin 7) : Z i + W (P h i) = Z (S h i) + W (S h i) := by
    simp only [Z, W, ev, x₀, ← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun k _ => by rw [hlaw23 k h i]
  have hu_eq (h : Fin 6) (i : Fin 7) : Z i + Y (P h i) = ev (g (h, i)) := by
    simp only [Z, Y, ev, x₀, g, v, ← sum_add_distrib, ← mul_add]
  have hev_iff (a₁ a₂ : A) : ev (g a₁) = ev (g a₂) ↔ g a₁ = g a₂ := by
    constructor
    · intro he; by_contra ne
      exact hev_ne (mem_union_right _ (mem_image.mpr
        ⟨(a₁, a₂), mem_filter.mpr ⟨mem_univ _, ne⟩, rfl⟩)) he
    · intro e; rw [e]
  have hcover (h j : Fin 6) : (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h := by
    have h0 : (∃ i, g (h, i) = g (d j)) ↔ j ≠ h := hits₀ h j
    simpa only [hu_eq, c, hev_iff] using h0
  have hapart (h k : Fin 6) (hk : h ≠ k) (i : Fin 7)
      (h1 : (∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b', a ≠ b' ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b' + Y (P h b') = Z i + Y (P h i))
      (h2 : ∃ b', Z b' + Y (P k b') = Z i + Y (P h i))
      (h3 : (∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b', a ≠ b' ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b' + Y (P k b') = Z i + Y (P h i)) :
      False := by
    obtain ⟨l, hl⟩ := h2
    have hgl : g (h, i) = g (k, l) := (hev_iff (h, i) (k, l)).mp (by rw [← hu_eq, ← hu_eq, hl])
    obtain ⟨⟨j, hj⟩, huniq⟩ := sep₀ h k hk i l hgl
    rcases h1 with hnl | ⟨a, b', hab, ha, hb'⟩
    · exact hnl j (by dsimp only [c]; rw [hu_eq, hev_iff]; exact hj.symm)
    · rcases h3 with hnl | ⟨a₂, b₂, hab₂, ha₂, hb₂⟩
      · exact hnl j (by dsimp only [c]; rw [hu_eq, hev_iff]; exact hj.symm)
      · rcases huniq with hu | hu
        · exact hab ((hu a ((hev_iff _ _).mp (by rw [← hu_eq, ← hu_eq, ha]))).trans
            (hu b' ((hev_iff _ _).mp (by rw [← hu_eq, ← hu_eq, hb']))).symm)
        · exact hab₂ ((hu a₂ ((hev_iff _ _).mp (by rw [← hu_eq, ← hu_eq, ha₂, ← hl]))).trans
            (hu b₂ ((hev_iff _ _).mp (by rw [← hu_eq, ← hu_eq, hb₂, ← hl]))).symm)
  have hci : Injective c := by
    intro j₁ j₂ he
    by_contra ne
    have hdj : g (d j₁) = g (d j₂) := (hev_iff _ _).mp he
    have := (hits₀ j₁ j₂).mpr (Ne.symm ne)
    obtain ⟨i, hi⟩ := this
    exact ((hits₀ j₁ j₁).mp ⟨i, hi.trans hdj.symm⟩) rfl
  have hmass := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.no_trade
    (fun h i => Z i + Y (P h i)) c hci hcover hapart
  have htr := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.three_trades
    X Y Z W P S hadd hdual hmass
  have hnbt := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.no_block_trade
    P htr.1
  let Kp := univ.filter fun h : Fin 6 => ∀ i ∈ T, P h i ∈ T
  have hKp_le6 : Kp.card ≤ 6 := (card_le_univ Kp).trans (by simp)
  have hE_inv (hET : ∀ h i, S h ((P h).symm i) ∈ T ↔ i ∈ T) :
      let P' : Fin 6 → Equiv.Perm (Fin 7) := fun h => (P h).symm
      let S' : Fin 6 → Equiv.Perm (Fin 7) := fun h => (P h).symm.trans (S h)
      P' 0 = Equiv.refl _ ∧ S' 0 = Equiv.refl _ ∧ (∀ i, ∃ h, P' h i ≠ i) ∧
      (∀ h i, S' h i ∈ T ↔ i ∈ T) ∧
      (∀ h i, W i + Z (P' h i) = W (S' h i) + Z (S' h i)) ∧
      (∀ F G : Finset (Fin 6), F.card = G.card →
        (∀ i j, (F.filter fun h => P' h i = j).card = (G.filter fun h => P' h i = j).card) → F = G) ∧
      (univ.filter fun h => ∀ i ∈ T, P' h i ∈ T) = Kp := by
    refine ⟨by simp [p₀], by simp [p₀, s₀], ?_, ?_, ?_, no_block_trade_symm P hnbt, ?_⟩
    · intro i; obtain ⟨h, hh⟩ := move i
      exact ⟨h, fun e => hh (by have := congrArg (P h) e; simp only [Equiv.apply_symm_apply] at this; exact this.symm)⟩
    · intro h i; simpa using hET h i
    · intro h i; have e := hdual h ((P h).symm i)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at e ⊢; linarith
    · ext h; simp only [Kp, mem_filter, mem_univ, true_and, perm_symm_preserves_iff]
  by_cases h6 : Kp.card = 6
  · have hall : ∀ h : Fin 6, ∀ i, P h i ∈ T ↔ i ∈ T := by
      have hu : Kp = univ := eq_univ_of_card Kp (by simpa using h6)
      intro h
      exact (perm_maps_finset_iff T (P h)).mp ((mem_filter.mp (hu ▸ mem_univ h)).2)
    rcases hstab with hST | hET
    · exact h₁ ⟨X, Y, P, S, T, hT, p₀, s₀, move, hX, hY, hadd, hST, hall, hnbt⟩
    · obtain ⟨p0', s0', mv', hST', add', nbt', hKp'⟩ := hE_inv hET
      have hall' : ∀ h : Fin 6, ∀ i, (P h).symm i ∈ T ↔ i ∈ T := fun h =>
        (perm_maps_finset_iff T (P h).symm).mp
          ((perm_symm_preserves_iff T (P h)).mpr ((perm_maps_finset_iff T (P h)).mpr (hall h)))
      exact h₁ ⟨W, Z, fun h => (P h).symm, fun h => (P h).symm.trans (S h), T,
        hT, p0', s0', mv', hW, hZ, add', hST', hall', nbt'⟩
  · by_cases h4 : Kp.card = 4
    · rcases hstab with hST | hET
      · exact h₂ ⟨X, Y, P, S, T, hT, p₀, s₀, move, hX, hY, hadd, hST, h4, hnbt⟩
      · obtain ⟨p0', s0', mv', hST', add', nbt', hKp'⟩ := hE_inv hET
        exact h₂ ⟨W, Z, fun h => (P h).symm, fun h => (P h).symm.trans (S h), T,
          hT, p0', s0', mv', hW, hZ, add', hST', by rw [hKp', h4], nbt'⟩
    · have hle5 : Kp.card ≤ 5 := by omega
      rcases hstab with hST | hET
      · exact h₃ ⟨X, Y, Z, W, c, P, S, T, hT, p₀, s₀, move, hX, hY, hZ, hW, hXZ, hsz,
          hadd, hdual, hST, h4, hle5, hcover, hapart, hnbt⟩
      · exact h₄ ⟨X, Y, Z, W, c, P, S, T, hT, p₀, s₀, move, hX, hY, hZ, hW, hXZ, hsz,
          hadd, hdual, hET, h4, hle5, hcover, hapart, hnbt⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1

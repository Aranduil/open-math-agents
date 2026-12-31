import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# Split the unique cross-collision (`k = 3`) stable-pair case by symbol tie and class balance

Original degree-seven problem by @thatoneguy006.

Split `OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1` into four disjoint cases according to whether
`U i = X i + Y i` has a tie (`¬Injective U` vs `Injective U`) and whether the
stabilizer class `A = {h | P h 0 = 0}` is balanced (`A.card = 3` vs `A.card ≠ 3`):
- `H1`: tie in `U` with normalized tie rank `< 3`, and `A.card ≠ 3`.
- `H2`: tie in `U` with normalized tie rank `< 3`, and `A.card = 3`.
- `H3`: `Injective U`, and `A.card ≠ 3`.
- `H4`: `Injective U`, and `A.card = 3`.

When `U` has a tie of rank `≥ 3`, negating `(X, Y, Z, W, c)` and reversing each
block (`{0,1}`, `{2..2}`, `{3..6}`) preserves every constraint, leaves
`A` unchanged, and maps the tie rank `d ↦ 5 - d < 3`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
open Finset Function
open scoped Classical

/-- Tied symbol sum with tie rank `< 3` and unbalanced class `A` (`A.card ≠ 3`). -/
def H1 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card ≠ 3 ∧ (∃ a b:Fin 7,a ≠ b ∧ U a = U b ∧ ((univ.image U).filter (· < U a)).card < 3)∧
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)

/-- Tied symbol sum with tie rank `< 3` and balanced class `A` (`A.card = 3`). -/
def H2 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card = 3 ∧ (∃ a b:Fin 7,a ≠ b ∧ U a = U b ∧ ((univ.image U).filter (· < U a)).card < 3)∧
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)

/-- Distinct symbol sums (`Injective U`) and unbalanced class `A` (`A.card ≠ 3`). -/
def H3 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card ≠ 3 ∧ Injective U∧
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)

/-- Distinct symbol sums (`Injective U`) and balanced class `A` (`A.card = 3`). -/
def H4 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card = 3 ∧ Injective U∧
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1
  rintro ⟨P, S, X, Y, Z, W, c, law, law', xi, yi, zi, wi, di, sz, ci, cover, apart,
    P0, S0, hlt2, hP1, hX, hsupp, hind, hrep, hcross, hlo, hhi, r, s, t, v,
    hr, hs, hrs, ht, hv, htv, hsum, hA, hAc⟩
  dsimp only at *
  let u : Fin 6 → Fin 7 → ℚ := fun h i => Z i + Y (P h i)
  let U : Fin 7 → ℚ := fun i => X i + Y i
  let F : Fin 6 → Fin 6 → Finset (Fin 7) := fun h g => univ.filter fun i => P h i = P g i
  let D : Fin 6 → Fin 6 → Finset (Fin 7) := fun h g => univ.filter fun i => P h i ≠ P g i
  let A : Finset (Fin 6) := univ.filter fun h => P h 0 = 0
  by_cases hU : Injective U
  · by_cases hA3 : A.card = 3
    · exact h4 ⟨P, S, X, Y, Z, W, c, law, law', xi, yi, zi, wi, di, sz, ci, cover, apart,
        P0, S0, hlt2, hP1, hX, hsupp, hind, hrep, hcross, hA3, hU, hlo, hhi, r, s, t, v,
        hr, hs, hrs, ht, hv, htv, hsum, hA, hAc⟩
    · exact h3 ⟨P, S, X, Y, Z, W, c, law, law', xi, yi, zi, wi, di, sz, ci, cover, apart,
        P0, S0, hlt2, hP1, hX, hsupp, hind, hrep, hcross, hA3, hU, hlo, hhi, r, s, t, v,
        hr, hs, hrs, ht, hv, htv, hsum, hA, hAc⟩
  have htie : ∃ a b : Fin 7, a ≠ b ∧ U a = U b := by
    unfold Injective at hU
    push Not at hU
    obtain ⟨a, b, hab, hne⟩ := hU
    exact ⟨a, b, hne, hab⟩
  obtain ⟨a, b, hab, hUab⟩ := htie
  by_cases hrank : ((univ.image U).filter (· < U a)).card < 3
  · by_cases hA3 : A.card = 3
    · exact h2 ⟨P, S, X, Y, Z, W, c, law, law', xi, yi, zi, wi, di, sz, ci, cover, apart,
        P0, S0, hlt2, hP1, hX, hsupp, hind, hrep, hcross, hA3, ⟨a, b, hab, hUab, hrank⟩,
        hlo, hhi, r, s, t, v, hr, hs, hrs, ht, hv, htv, hsum, hA, hAc⟩
    · exact h1 ⟨P, S, X, Y, Z, W, c, law, law', xi, yi, zi, wi, di, sz, ci, cover, apart,
        P0, S0, hlt2, hP1, hX, hsupp, hind, hrep, hcross, hA3, ⟨a, b, hab, hUab, hrank⟩,
        hlo, hhi, r, s, t, v, hr, hs, hrs, ht, hv, htv, hsum, hA, hAc⟩
  -- Otherwise rank ≥ 3: negate coordinates and reverse each ordered block so rank becomes 5 - rank < 3.
  have hcard6 : (univ.image U).card = 6 := by
    have hge : 6 ≤ (univ.image U).card := sz
    have hle : (univ.image U).card ≤ 6 := by
      have hsub : univ.image U ⊆ (univ.erase b).image U := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        by_cases hib : i = b
        · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, hib ▸ hUab⟩
        · exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hib, mem_univ i⟩, rfl⟩
      calc (univ.image U).card ≤ ((univ.erase b).image U).card := card_le_card hsub
        _ ≤ (univ.erase b).card := card_image_le
        _ = 6 := by rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    omega
  have hgt_lt3 : ((univ.image U).filter (U a < ·)).card < 3 := by
    have hmem : U a ∈ univ.image U := mem_image_of_mem U (mem_univ a)
    have hdisj1 : Disjoint ((univ.image U).filter (· < U a)) ((univ.image U).filter (U a < ·)) := by
      rw [disjoint_left]
      intro z hz1 hz2
      exact lt_asymm (mem_filter.mp hz1).2 (mem_filter.mp hz2).2
    have hpart : (univ.image U).filter (· < U a) ∪ (univ.image U).filter (U a < ·) =
        (univ.image U).erase (U a) := by
      ext z
      simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hz, hlt⟩ | ⟨hz, hgt⟩)
        · exact ⟨hlt.ne, hz⟩
        · exact ⟨hgt.ne', hz⟩
      · rintro ⟨hne, hz⟩
        exact (lt_or_gt_of_ne hne).elim (fun h => .inl ⟨hz, h⟩) (fun h => .inr ⟨hz, h⟩)
    have hsum_c : ((univ.image U).filter (· < U a)).card + ((univ.image U).filter (U a < ·)).card = 5 := by
      rw [← card_union_of_disjoint hdisj1, hpart, card_erase_of_mem hmem, hcard6]
    omega
  let τ : Fin 7 → Fin 7 := fun i =>
    if _ : i.val < 2 then ⟨1 - i.val, by omega⟩
    else if _ : i.val < 3 then i
    else ⟨9 - i.val, by omega⟩
  have hτ_inv : ∀ i : Fin 7, τ (τ i) = i := by
    intro i; fin_cases i <;> simp [τ]
  have hτ_lt2 : ∀ i : Fin 7, (τ i).val < 2 ↔ i.val < 2 := by
    intro i; fin_cases i <;> simp [τ]
  have hτ_ltk : ∀ i : Fin 7, (τ i).val < 3 ↔ i.val < 3 := by
    intro i; fin_cases i <;> simp [τ]
  have hτ_rev : ∀ i j : Fin 7, i < j → (i.val < 2 ↔ j.val < 2) →
      (i.val < 3 ↔ j.val < 3) → τ j < τ i := by
    intro i j hij h2 hk'
    have hdec : ∀ (a b : Fin 7), a.val < b.val → (a.val < 2 ↔ b.val < 2) → (a.val < 3 ↔ b.val < 3) →
        (if b.val < 2 then 1 - b.val else if b.val < 3 then b.val else 9 - b.val) <
        (if a.val < 2 then 1 - a.val else if a.val < 3 then a.val else 9 - a.val) := by decide
    have hval := hdec i j hij h2 hk'
    have h1 : ∀ k : Fin 7, (τ k).val = if k.val < 2 then 1 - k.val else if k.val < 3 then k.val else 9 - k.val := by
      intro k; dsimp only [τ]; split_ifs <;> rfl
    exact Fin.lt_def.mpr (by rw [h1 i, h1 j]; exact hval)
  have hτ0 : τ 0 = 1 := by simp [τ]
  have hτ1 : τ 1 = 0 := by simp [τ]
  let τe : Equiv.Perm (Fin 7) := ⟨τ, τ, hτ_inv, hτ_inv⟩
  have hτe_app : ∀ i : Fin 7, τe i = τ i := fun _ => rfl
  let P' : Fin 6 → Equiv.Perm (Fin 7) := fun h => τe.trans ((P h).trans τe)
  let S' : Fin 6 → Equiv.Perm (Fin 7) := fun h => τe.trans ((S h).trans τe)
  let X' : Fin 7 → ℚ := fun i => -X (τ i)
  let Y' : Fin 7 → ℚ := fun i => -Y (τ i)
  let Z' : Fin 7 → ℚ := fun i => -Z (τ i)
  let W' : Fin 7 → ℚ := fun i => -W (τ i)
  let c' : Fin 6 → ℚ := fun j => -c j
  let u' : Fin 6 → Fin 7 → ℚ := fun h i => Z' i + Y' (P' h i)
  let U' : Fin 7 → ℚ := fun i => X' i + Y' i
  have hu'_eq : ∀ h i, u' h i = -u h (τ i) := by
    intro h i; dsimp only [u', u, Z', Y', P', τe, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [hτ_inv]; ring
  have hU'_eq : ∀ i, U' i = -U (τ i) := by
    intro i; dsimp only [U', U, X', Y']; ring
  have hU'_img : univ.image U' = (univ.image U).image Neg.neg := by
    ext z
    simp only [mem_image, mem_univ, true_and, hU'_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨U (τ i), ⟨τ i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨τ i, by rw [hτ_inv]⟩
  have hrank' : ((univ.image U').filter (· < U' (τ a))).card < 3 := by
    have heq : (univ.image U').filter (· < U' (τ a)) =
        ((univ.image U).filter (U a < ·)).image Neg.neg := by
      ext z
      simp only [hU'_img, hU'_eq, hτ_inv, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
        exact ⟨w, ⟨hw, neg_lt_neg_iff.mp hlt⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hgt⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, neg_lt_neg hgt⟩
    rw [heq, card_image_of_injective _ neg_injective]
    exact hgt_lt3
  have hA'_eq : (univ.filter fun h => P' h 0 = 0) = A := by
    ext h
    simp only [A, mem_filter, mem_univ, true_and, P', τe, Equiv.trans_apply, Equiv.coe_fn_mk, hτ0]
    constructor
    · intro e
      have e1 : P h 1 = 1 := by simpa [hτ_inv, hτ0] using congrArg τ e
      have h0lt : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
      have h0ne1 : P h 0 ≠ P h 1 := (P h).injective.ne (by decide)
      rw [e1] at h0ne1
      exact Fin.ext (by omega)
    · intro e
      have h1lt : (P h 1).val < 2 := (hlt2 h 1).mpr (by decide)
      have h1ne0 : P h 1 ≠ P h 0 := (P h).injective.ne (by decide)
      rw [e] at h1ne0
      have e1 : P h 1 = 1 := Fin.ext (by omega)
      rw [e1, hτ1]
  have hlaw' : ∀ h i, X' i + Y' (P' h i) = U' (S' h i) := by
    intro h i; dsimp only [X', Y', U', P', S', τe, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [hτ_inv, hτ_inv]; linarith [law h (τ i)]
  have hlaw'' : ∀ h i, Z' i + W' (P' h i) = Z' (S' h i) + W' (S' h i) := by
    intro h i; dsimp only [Z', W', P', S', τe, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [hτ_inv, hτ_inv]; linarith [law' h (τ i)]
  have hxi' : Injective X' := fun i j e => τe.injective (xi (neg_injective e))
  have hyi' : Injective Y' := fun i j e => τe.injective (yi (neg_injective e))
  have hzi' : Injective Z' := fun i j e => τe.injective (zi (neg_injective e))
  have hwi' : Injective W' := fun i j e => τe.injective (wi (neg_injective e))
  have hdi' : Injective (fun i => X' i - Z' i) := fun i j e => by
    apply τe.injective
    apply di
    simp only [hτe_app]
    dsimp only [X', Z'] at e
    linarith
  have hsz' : 6 ≤ (univ.image U').card := by
    rw [hU'_img, card_image_of_injective _ neg_injective]; exact sz
  have hci' : Injective c' := fun i j e => ci (neg_injective e)
  have hcover' : ∀ h j, (∃ i, u' h i = c' j) ↔ j ≠ h := by
    intro h j
    rw [← cover h j]
    constructor
    · rintro ⟨i, hi⟩
      rw [hu'_eq] at hi
      exact ⟨τ i, neg_injective hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨τ i, by rw [hu'_eq, hτ_inv]; dsimp only [u, c']; rw [hi]⟩
  have hapart' : ∀ h g, h ≠ g → ∀ i,
      ((∀ j, c' j ≠ u' h i) ∨ ∃ x y, x ≠ y ∧ u' h x = u' h i ∧ u' h y = u' h i) →
      (∃ y, u' g y = u' h i) →
      ((∀ j, c' j ≠ u' h i) ∨ ∃ x y, x ≠ y ∧ u' g x = u' h i ∧ u' g y = u' h i) → False := by
    intro h g hne i h1i ⟨y, hy⟩ h2i
    have h1' : (∀ j, c j ≠ u h (τ i)) ∨
        ∃ x y, x ≠ y ∧ u h x = u h (τ i) ∧ u h y = u h (τ i) := by
      rcases h1i with hm | ⟨x, z, hxz, hx, hz⟩
      · exact .inl fun j hj => hm j (by rw [hu'_eq]; exact congrArg Neg.neg hj)
      · exact .inr ⟨τ x, τ z, fun e => hxz (τe.injective e),
          neg_injective (by simpa [hu'_eq] using hx),
          neg_injective (by simpa [hu'_eq] using hz)⟩
    have hy' : ∃ y, u g y = u h (τ i) := ⟨τ y, neg_injective (by simpa [hu'_eq] using hy)⟩
    have h2' : (∀ j, c j ≠ u h (τ i)) ∨
        ∃ x y, x ≠ y ∧ u g x = u h (τ i) ∧ u g y = u h (τ i) := by
      rcases h2i with hm | ⟨x, z, hxz, hx, hz⟩
      · exact .inl fun j hj => hm j (by rw [hu'_eq]; exact congrArg Neg.neg hj)
      · exact .inr ⟨τ x, τ z, fun e => hxz (τe.injective e),
          neg_injective (by simpa [hu'_eq] using hx),
          neg_injective (by simpa [hu'_eq] using hz)⟩
    exact apart h g hne (τ i) h1' hy' h2'
  have hP0' : P' 0 = Equiv.refl _ := by ext i; simp [P', τe, P0, hτ_inv]
  have hS0' : S' 0 = Equiv.refl _ := by ext i; simp [S', τe, S0, hτ_inv]
  have hlt2' : ∀ h i, (P' h i).val < 2 ↔ i.val < 2 := by
    intro h i; simp [P', τe, hτ_lt2, hlt2]
  have hP1' : ∀ i, P' 1 i = i ↔ i.val < 3 := by
    intro i
    change τ (P 1 (τ i)) = i ↔ i.val < 3
    constructor
    · intro e
      have e' : P 1 (τ i) = τ i := by simpa [hτ_inv] using congrArg τ e
      exact (hτ_ltk i).mp ((hP1 (τ i)).mp e')
    · intro hi
      have e' : P 1 (τ i) = τ i := (hP1 (τ i)).mpr ((hτ_ltk i).mpr hi)
      rw [e', hτ_inv]
  have hX' : ∀ i j : Fin 7, i < j → (i.val < 2 ↔ j.val < 2) →
      (i.val < 3 ↔ j.val < 3) → X' i < X' j := by
    intro i j hij h2 hk'
    have hlt := hX (τ j) (τ i) (hτ_rev i j hij h2 hk')
      ((hτ_lt2 j).trans (h2.symm.trans (hτ_lt2 i).symm))
      ((hτ_ltk j).trans (hk'.symm.trans (hτ_ltk i).symm))
    dsimp only [X']; linarith
  have hsupp' : 18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2, P' p.1 p.2))).card := by
    let φ : Fin 7 × Fin 7 → Fin 7 × Fin 7 := fun q => (τ q.1, τ q.2)
    have hφi : Injective φ := fun p q e =>
      Prod.ext (τe.injective (congrArg Prod.fst e)) (τe.injective (congrArg Prod.snd e))
    have heq : univ.image (fun p : Fin 6 × Fin 7 => (p.2, P' p.1 p.2)) =
        (univ.image (fun p : Fin 6 × Fin 7 => (p.2, P p.1 p.2))).image φ := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_univ, true_and, φ, P', τe, Equiv.trans_apply, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨⟨h, i⟩, hp⟩
        refine ⟨(τ i, P h (τ i)), ⟨(h, τ i), rfl⟩, ?_⟩
        rw [← hp, hτ_inv]
      · rintro ⟨_, ⟨⟨h, i⟩, rfl⟩, hp⟩
        refine ⟨(h, τ i), ?_⟩
        rw [← hp, hτ_inv]
    rw [heq, card_image_of_injective _ hφi]; exact hsupp
  have hind' : ∀ q : Fin 6 → ℚ, ∑ h, q h = 0 →
      (∀ i j, (∑ h, if P' h i = j then q h else 0) = 0) → ∀ h, q h = 0 := by
    intro q hq0 hq
    apply hind q hq0
    intro i j
    have := hq (τ i) (τ j)
    convert this using 1
    refine sum_congr rfl fun h _ => ?_
    have : P' h (τ i) = τ j ↔ P h i = j := by
      change τ (P h (τ (τ i))) = τ j ↔ P h i = j
      rw [hτ_inv]; exact τe.injective.eq_iff
    simp [this]
  have hrep' : ∀ h g, h ≠ g →
      let F' := univ.filter fun i => P' h i = P' g i
      let D' := univ.filter fun i => P' h i ≠ P' g i
      let C' := ((univ.erase h).erase g).image c'
      Set.InjOn (u' h) ↑F' ∧ F'.image (u' h) ⊆ C' ∧ F'.card ≤ 4 ∧
      (C' \ F'.image (u' h)).card = D'.card - 3 := by
    intro h g hne
    dsimp only
    obtain ⟨hinjF, hsubF, hcardF, hdiff⟩ := hrep h g hne
    have hF' : (univ.filter fun i => P' h i = P' g i) = (F h g).image τe := by
      ext i
      constructor
      · intro hi
        have e : τe (P h (τ i)) = τe (P g (τ i)) := (mem_filter.mp hi).2
        exact mem_image.mpr ⟨τ i, mem_filter.mpr ⟨mem_univ _, τe.injective e⟩, hτ_inv i⟩
      · intro hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change τ (P h (τ (τ j))) = τ (P g (τ (τ j)))
        rw [hτ_inv, (mem_filter.mp hj).2]
    have hD' : (univ.filter fun i => P' h i ≠ P' g i) = (D h g).image τe := by
      ext i
      constructor
      · intro hi
        have e : τ (P h (τ i)) ≠ τ (P g (τ i)) := (mem_filter.mp hi).2
        exact mem_image.mpr ⟨τ i, mem_filter.mpr ⟨mem_univ _, fun eq => e (congrArg τ eq)⟩, hτ_inv i⟩
      · intro hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change τ (P h (τ (τ j))) ≠ τ (P g (τ (τ j)))
        rw [hτ_inv]
        exact fun eq => (mem_filter.mp hj).2 (τe.injective eq)
    have hC' : ((univ.erase h).erase g).image c' = (((univ.erase h).erase g).image c).image Neg.neg := by
      rw [image_image]; rfl
    have him' : (univ.filter fun i => P' h i = P' g i).image (u' h) =
        ((F h g).image (u h)).image Neg.neg := by
      rw [hF', image_image, image_image]
      refine image_congr fun i _ => ?_
      change u' h (τ i) = -u h i
      rw [hu'_eq, hτ_inv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [hF', mem_coe, mem_image] at hx hy
      obtain ⟨x0, hx0, rfl⟩ := hx
      obtain ⟨y0, hy0, rfl⟩ := hy
      have : u h x0 = u h y0 := neg_injective (by simpa [hu'_eq, hτe_app, hτ_inv] using hxy)
      exact congrArg τe (hinjF hx0 hy0 this)
    · rw [him', hC']
      exact Finset.image_mono Neg.neg hsubF
    · rw [hF', card_image_of_injective _ τe.injective]; exact hcardF
    · rw [hC', him', hD', card_image_of_injective _ τe.injective]
      have hsdiff : (((univ.erase h).erase g).image c).image Neg.neg \
          ((F h g).image (u h)).image Neg.neg =
          (((univ.erase h).erase g).image c \ (F h g).image (u h)).image Neg.neg := by
        ext z; simp only [mem_sdiff, mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hn⟩
          exact ⟨w, ⟨hw, fun hw2 => hn ⟨w, hw2, rfl⟩⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, fun ⟨w', hw', he⟩ => hn (neg_injective he ▸ hw')⟩
      rw [hsdiff, card_image_of_injective _ neg_injective]
      exact hdiff
  have hcross' : ∃! p : Fin 7 × Fin 7, p.1 ∈ (univ.filter fun i => P' 0 i ≠ P' 1 i) ∧ p.2 ∈ (univ.filter fun i => P' 0 i ≠ P' 1 i) ∧ u' 0 p.1 = u' 1 p.2 := by
    obtain ⟨p, hp, huniq⟩ := hcross
    have hp1 : P 0 p.1 ≠ P 1 p.1 := (mem_filter.mp hp.1).2
    have hp2 : P 0 p.2 ≠ P 1 p.2 := (mem_filter.mp hp.2.1).2
    refine ⟨(τ p.1, τ p.2), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun e => hp1 (τe.injective (by simpa [P', τe, hτ_inv] using e))⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun e => hp2 (τe.injective (by simpa [P', τe, hτ_inv] using e))⟩
    · rw [hu'_eq, hu'_eq, hτ_inv, hτ_inv]; dsimp only [u]; linarith [hp.2.2]
    · rintro ⟨q1, q2⟩ ⟨hq1, hq2, hqe⟩
      have hq1' : P 0 (τ q1) ≠ P 1 (τ q1) := fun e =>
        (mem_filter.mp hq1).2 (by change τ (P 0 (τ q1)) = τ (P 1 (τ q1)); exact congrArg τ e)
      have hq2' : P 0 (τ q2) ≠ P 1 (τ q2) := fun e =>
        (mem_filter.mp hq2).2 (by change τ (P 0 (τ q2)) = τ (P 1 (τ q2)); exact congrArg τ e)
      have hqe' : Z (τ q1) + Y (P 0 (τ q1)) = Z (τ q2) + Y (P 1 (τ q2)) := by
        rw [hu'_eq, hu'_eq] at hqe; dsimp only [u] at hqe; linarith
      have hq : (τ q1, τ q2) = p := huniq (τ q1, τ q2)
        ⟨mem_filter.mpr ⟨mem_univ _, hq1'⟩, mem_filter.mpr ⟨mem_univ _, hq2'⟩, hqe'⟩
      have hp1eq : τ q1 = p.1 := congrArg Prod.fst hq
      have hp2eq : τ q2 = p.2 := congrArg Prod.snd hq
      exact Prod.ext (by simpa [hτ_inv] using congrArg τ hp1eq) (by simpa [hτ_inv] using congrArg τ hp2eq)
  have htie' : ∃ a' b' : Fin 7, a' ≠ b' ∧ U' a' = U' b' ∧
      ((univ.image U').filter (· < U' a')).card < 3 := by
    refine ⟨τ a, τ b, fun e => hab (τe.injective e), ?_, hrank'⟩
    rw [hU'_eq, hU'_eq, hτ_inv, hτ_inv, hUab]
  have hsum' : c' s + c' r = c' v + c' t := by dsimp only [c']; linarith
  have hA' : ∀ h ∈ A, u' h 0 = c' s ∧ u' h 1 = c' r := by
    intro h hh; obtain ⟨h0, h1⟩ := hA h hh
    exact ⟨by rw [hu'_eq, hτ0]; dsimp only [u, c']; rw [h1],
           by rw [hu'_eq, hτ1]; dsimp only [u, c']; rw [h0]⟩
  have hAc' : ∀ h ∉ A, u' h 0 = c' v ∧ u' h 1 = c' t := by
    intro h hh; obtain ⟨h0, h1⟩ := hAc h hh
    exact ⟨by rw [hu'_eq, hτ0]; dsimp only [u, c']; rw [h1],
           by rw [hu'_eq, hτ1]; dsimp only [u, c']; rw [h0]⟩
  have hlo' : 2 ≤ (univ.filter fun h => P' h 0 = 0).card := hA'_eq.symm ▸ hlo
  have hhi' : (univ.filter fun h => P' h 0 = 0).card ≤ 4 := hA'_eq.symm ▸ hhi
  have hr' : r ∉ univ.filter fun h => P' h 0 = 0 := hA'_eq.symm ▸ hr
  have hs' : s ∉ univ.filter fun h => P' h 0 = 0 := hA'_eq.symm ▸ hs
  have ht' : t ∈ univ.filter fun h => P' h 0 = 0 := hA'_eq.symm ▸ ht
  have hv' : v ∈ univ.filter fun h => P' h 0 = 0 := hA'_eq.symm ▸ hv
  have hA'' : ∀ h ∈ univ.filter (fun h => P' h 0 = 0), u' h 0 = c' s ∧ u' h 1 = c' r :=
    hA'_eq.symm ▸ hA'
  have hAc'' : ∀ h ∉ univ.filter (fun h => P' h 0 = 0), u' h 0 = c' v ∧ u' h 1 = c' t :=
    hA'_eq.symm ▸ hAc'
  by_cases hA3 : A.card = 3
  · have hA3' : (univ.filter fun h => P' h 0 = 0).card = 3 := hA'_eq.symm ▸ hA3
    exact h2 ⟨P', S', X', Y', Z', W', c', hlaw', hlaw'', hxi', hyi', hzi', hwi', hdi', hsz',
      hci', hcover', hapart', hP0', hS0', hlt2', hP1', hX', hsupp', hind', hrep', hcross',
      hA3', htie', hlo', hhi', s, r, v, t, hs', hr', hrs.symm, hv', ht', htv.symm, hsum', hA'', hAc''⟩
  · have hA3' : (univ.filter fun h => P' h 0 = 0).card ≠ 3 := hA'_eq.symm ▸ hA3
    exact h1 ⟨P', S', X', Y', Z', W', c', hlaw', hlaw'', hxi', hyi', hzi', hwi', hdi', hsz',
      hci', hcover', hapart', hP0', hS0', hlt2', hP1', hX', hsupp', hind', hrep', hcross',
      hA3', htie', hlo', hhi', s, r, v, t, hs', hr', hrs.symm, hv', ht', htv.symm, hsum', hA'', hAc''⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

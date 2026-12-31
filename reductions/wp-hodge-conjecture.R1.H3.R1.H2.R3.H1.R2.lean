import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central

-- Credit: @jangsa. Original statement by @Hennyrick, parent reduction by @William7743.
/-!
# An asymptotic bound on one permutation orbit at a time

The open Hodge input is H1. Fix a base X of complex dimension 2k.
Append r = 2k+2s projective lines by the indicated Segre embedding.
In middle degree consider translates of one smooth diagonal cycle
by permutations of just the appended factors. Require some nontrivial
rational linear combination to be supported up to homology as soon as
the number of translates exceeds q times the central binomial coefficient.
The choice q < 1 can depend on X. An unbounded subsequence of s suffices.
Neither individual support nor any relation between distinct orbits
is assumed. In particular the allowed rank grows exponentially.

H2 is the geometry of slices. A can be taken to consist of all cycles
supported up to homology. D S can be taken to be the smooth diagonal
cycles on slices fixing factors outside S at [1:1]. Small slices are
themselves small supports. Permutations relocate slices. Resetting the
complement of S to the base point preserves A and intersects the labels
with S. The reflection clause uses sections for the first s+k factors,
Lefschetz lifting from homological degree 2k to degree 2(2k+s), then
constant sections for the last s+k factors. Partial trace and cutting
the lifted support by linear sections return the original homology class.

The proof chooses a smallest failing slice. Its translates on distinct
sets of that size are separated modulo A by the reset maps. The resulting
binomial lower bound is asymptotic to the central coefficient.
-/
noncomputable section
open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R2

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
    ∃ q : ℝ, q < 1 ∧ ∃ᶠ s : ℕ in atTop,
    let r := 2*k+2*s
    let K := 2*k+s
    let I := Fin (n+1) × (Fin r → Fin (1+1))
    let V := {v : Fin (1+1) → ℂ // v ≠ 0}
    ∀ (N : ℕ) (e : I ≃ Fin (N+1)) (Y : Set (HSpace N)), SmoothProj N (2*k+r) Y →
      (∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin r → V, y = fun p =>
        x ((e.symm p.1).1,(e.symm p.2).1) *
          ∏ i, projPt (v i).val ((e.symm p.1).2 i,(e.symm p.2).2 i)) →
    let C' := Chain (2*K) (HSpace N)
    let move := fun (π : Equiv.Perm (Fin r)) =>
      let f := fun i => e ((e.symm i).1,(e.symm i).2 ∘ π)
      let P : HSpace N →L[ℝ] HSpace N :=
        ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℝ) (f p.1,f p.2)
      Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (2*K) (HSpace N) =>
        (⟨P,P.continuous⟩ : C(HSpace N,HSpace N)).comp t)
    ∀ w : C', ChainIn Y w → IsSmoothChain w → IsCycle w →
      (∀ ω, OffDiagonalTest Y (2*k+r) K ω → period ω w = 0) →
    ∀ (b : ℕ) (π : Fin b → Equiv.Perm (Fin r)), q * r.choose (r/2) < b →
    ∃ a : Fin b → ℚ, a ≠ 0 ∧ ∃ Z ⊆ Y, SmallSupport N K Z ∧
      ∃ u, ChainIn Z u ∧ IsCycle u ∧ ∃ v, ChainIn Y v ∧
        boundary (2*K) v = (∑ i, a i • move (π i) w) - u

def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (2*k) k ω → period ω c = 0) →
    ∀ s : ℕ,
    let r := 2*k+2*s
    let K := 2*k+s
    let I := Fin (n+1) × (Fin r → Fin (1+1))
    let V := {v : Fin (1+1) → ℂ // v ≠ 0}
    ∃ (N : ℕ) (e : I ≃ Fin (N+1)) (Y : Set (HSpace N)), SmoothProj N (2*k+r) Y ∧
      (∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v : Fin r → V, y = fun p =>
        x ((e.symm p.1).1,(e.symm p.2).1) *
          ∏ i, projPt (v i).val ((e.symm p.1).2 i,(e.symm p.2).2 i)) ∧
    let C' := Chain (2*K) (HSpace N)
    let move := fun (π : Equiv.Perm (Fin r)) =>
      let f := fun i => e ((e.symm i).1,(e.symm i).2 ∘ π)
      let P : HSpace N →L[ℝ] HSpace N :=
        ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℝ) (f p.1,f p.2)
      Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (2*K) (HSpace N) =>
        (⟨P,P.continuous⟩ : C(HSpace N,HSpace N)).comp t)
    let sup := fun (m j : ℕ) (B : Set (HSpace m)) (z : Chain (2*j) (HSpace m)) =>
      ∃ Z ⊆ B, SmallSupport m j Z ∧ ∃ a, ChainIn Z a ∧ IsCycle a ∧
        ∃ b, ChainIn B b ∧ boundary (2*j) b = z-a
    ∃ (A : Submodule ℚ C') (D : Finset (Fin r) → Set C'),
      (∀ w, sup N K Y w → w ∈ A) ∧
      (∀ S, ∀ w ∈ D S, ChainIn Y w ∧ IsSmoothChain w ∧ IsCycle w ∧
        ∀ ω, OffDiagonalTest Y (2*k+r) K ω → period ω w = 0) ∧
      (∀ S, S.card ≤ s → D S ⊆ A) ∧
      ((∀ S, S.card ≤ s+k → D S ⊆ A) → sup n k X c) ∧
      (∀ S T, S.card = T.card → ∀ w ∈ D S, w ∉ A →
        ∃ π, move π w ∈ D T ∧ move π w ∉ A) ∧
      ∀ S, ∃ P : C' →ₗ[ℚ] C', (∀ w ∈ A, P w ∈ A) ∧
        (∀ w ∈ D S, P w = w) ∧ ∀ T, MapsTo P (D T) (D (T ∩ S))

lemma choose_rising {a b m : ℕ} (h : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (hi.trans_le hb)).trans ih

lemma consecutive (d b : ℕ) :
    Tendsto (fun s : ℕ => (((d+2*s).choose (s+(b+1)) : ℕ) : ℝ) /
      (d+2*s).choose (s+b)) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop ((b : ℝ)+1)).div
    (tendsto_natCast_div_add_atTop ((d : ℝ)-b)) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop b] with s hs
  have h₁ : s+b ≤ d+2*s := by omega
  have h₂ : 0 < s := by omega
  have h₃ : 0 < d+2*s - (s+b) := by omega
  have hc : 0 < (d+2*s).choose (s+b) := Nat.choose_pos h₁
  have he : (s : ℝ) + (d-b : ℝ) = ((d+2*s-(s+b) : ℕ) : ℝ) := by
    rw [Nat.cast_sub h₁]
    push_cast
    ring
  have hb : (s : ℝ) + (b+1 : ℝ) = ((s+b+1 : ℕ) : ℝ) := by push_cast; ring
  have hp := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_right_eq (d+2*s) (s+b))
  simp only [Pi.div_apply]
  rw [he,hb,← Nat.add_assoc]
  rw [Nat.cast_mul,Nat.cast_mul] at hp
  have nz : (s : ℝ) ≠ 0 := by positivity
  have nz' : ((d+2*s-(s+b) : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (s : ℝ) / ((s+b+1 : ℕ) : ℝ) / ((s : ℝ) / ((d+2*s-(s+b) : ℕ) : ℝ)) =
      ((d+2*s-(s+b) : ℕ) : ℝ) / ((s+b+1 : ℕ) : ℝ) := by
    field_simp
  rw [e]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact (mul_comm _ _).trans hp.symm

lemma shifted (d b : ℕ) :
    Tendsto (fun s : ℕ => ((d+2*s).choose (s+b) : ℝ) / (d+2*s).choose s)
      atTop (𝓝 1) := by
  induction b with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards with s
    have pos : 0 < (d+2*s).choose s := Nat.choose_pos (by omega)
    simp only [Nat.add_zero,div_self (by positivity : ((d+2*s).choose s : ℝ) ≠ 0)]
  | succ b ih =>
    have h := (consecutive d b).mul ih
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop b] with s hs
    have pos : 0 < (d+2*s).choose (s+b) := Nat.choose_pos (by omega)
    exact div_mul_div_cancel₀ (by positivity : ((d+2*s).choose (s+b) : ℝ) ≠ 0)

lemma threshold_limit (d : ℕ) :
    Tendsto (fun s => ((d+2*s).choose (s+1) : ℝ) / (d+2*s).choose ((d+2*s)/2)) atTop (𝓝 1) := by
  have h := (shifted d 1).div (shifted d (d/2)) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards with s
  have pos : 0 < (d+2*s).choose s := Nat.choose_pos (by omega)
  rw [show (d+2*s)/2 = s+d/2 by omega]
  exact div_div_div_cancel_right₀ (by positivity : ((d+2*s).choose s : ℝ) ≠ 0) _ _

lemma eventually_gap (d : ℕ) {q : ℝ} (hq : q < 1) :
    ∀ᶠ s in atTop, q * (d+2*s).choose ((d+2*s)/2) < ((d+2*s).choose (s+1) : ℝ) := by
  filter_upwards [(threshold_limit d).eventually (lt_mem_nhds hq)] with s hs
  exact (lt_div_iff₀ (by exact_mod_cast (Nat.choose_pos (by omega : (d+2*s)/2 ≤ d+2*s)))).mp hs

lemma inter_card {r l : ℕ} {S T : Finset (Fin r)}
    (hs : S.card = l) (ht : T.card = l) (h : S ≠ T) : (S ∩ T).card < l := by
  have ne : ¬ S ⊆ T := fun sub => h (Finset.eq_of_subset_of_card_le sub
    (le_of_eq (ht.trans hs.symm)))
  have ss : S ∩ T ⊂ S := by
    refine ⟨Finset.inter_subset_left,fun sub => ne ?_⟩
    exact sub.trans Finset.inter_subset_right
  exact (Finset.card_lt_card ss).trans_eq hs

lemma separate {V : Type*} [AddCommGroup V] [Module ℚ V] {b : ℕ}
    (A : Submodule ℚ V) (u : Fin b → V) (bad : ∀ i, u i ∉ A)
    (test : ∀ i, ∃ P : V →ₗ[ℚ] V, (∀ w ∈ A, P w ∈ A) ∧ P (u i) = u i ∧
      ∀ j, j ≠ i → P (u j) ∈ A) (a : Fin b → ℚ)
    (rel : (∑ i, a i • u i) ∈ A) : a = 0 := by
  funext i
  obtain ⟨P,pA,fix,rest⟩ := test i
  have whole := pA _ rel
  rw [map_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),map_smul,fix] at whole
  have tail : (∑ j ∈ Finset.univ.erase i, P (a j • u j)) ∈ A := by
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact A.smul_mem _ (rest j (Finset.mem_erase.mp hj).1)
  have mem : a i • u i ∈ A := by simpa only [add_sub_cancel_right] using A.sub_mem whole tail
  exact of_not_not fun h => bad i ((A.smul_mem_iff h).mp mem)

lemma orbit {V : Type*} [AddCommGroup V] [Module ℚ V] {r s k : ℕ}
    (A : Submodule ℚ V) (D : Finset (Fin r) → Set V)
    (move : Equiv.Perm (Fin r) → V →ₗ[ℚ] V)
    (small : ∀ S : Finset (Fin r), S.card ≤ s → D S ⊆ A)
    (symm : ∀ S T : Finset (Fin r), S.card = T.card → ∀ w ∈ D S, w ∉ A →
      ∃ π, move π w ∈ D T ∧ move π w ∉ A)
    (reset : ∀ S, ∃ P : V →ₗ[ℚ] V, (∀ w ∈ A, P w ∈ A) ∧
      (∀ w ∈ D S, P w = w) ∧ ∀ T, MapsTo P (D T) (D (T ∩ S)))
    (mid : s+k ≤ r/2)
    (relations : ∀ S, ∀ w ∈ D S, ∀ (b : ℕ) (π : Fin b → Equiv.Perm (Fin r)),
      r.choose (s+1) ≤ b → ∃ a : Fin b → ℚ, a ≠ 0 ∧ (∑ i, a i • move (π i) w) ∈ A) :
    ∀ S : Finset (Fin r), S.card ≤ s+k → D S ⊆ A := by
  classical
  intro S hs w hw
  by_contra no
  let p (l : ℕ) := ∃ T : Finset (Fin r), T.card = l ∧ ∃ v ∈ D T, v ∉ A
  have h : ∃ l, p l := ⟨S.card,S,rfl,w,hw,no⟩
  let l := Nat.find h
  obtain ⟨U,hu,v,hv,nv⟩ := Nat.find_spec h
  have low : s+1 ≤ l := by
    have : ¬ U.card ≤ s := fun le => nv (small U le hv)
    exact (Nat.lt_of_not_ge this).trans_eq hu
  have high : l ≤ r/2 := (Nat.find_min' h ⟨S,rfl,w,hw,no⟩).trans (hs.trans mid)
  let F := (Finset.univ : Finset (Fin r)).powersetCard l
  let E : Fin (r.choose l) ≃ ↥F := Fintype.equivOfCardEq (by simp [F])
  let T i := (E i).val
  have card (i) : (T i).card = l := (Finset.mem_powersetCard.mp (E i).property).2
  choose π inside outside using fun i => symm U (T i) (hu.trans (card i).symm) v hv nv
  obtain ⟨a,ne,rel⟩ := relations U v hv _ π (choose_rising low high)
  apply ne
  refine separate A (fun i => move (π i) v) outside ?_ a rel
  intro i
  obtain ⟨P,pA,fix,rest⟩ := reset (T i)
  refine ⟨P,pA,fix _ (inside i),?_⟩
  intro j hj
  have diff : T j ≠ T i := fun e => hj (E.injective (Subtype.ext e))
  by_contra nb
  exact Nat.find_min h (inter_card (card j) (card i) diff)
    ⟨_,rfl,_,rest _ (inside j),nb⟩

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3.H1 := by
  intro rank geom n k X sm hk c hx hc zc per
  obtain ⟨q,hq,freq⟩ := rank n k X sm hk
  obtain ⟨s,rel,gap⟩ := (freq.and_eventually (eventually_gap (2*k) hq)).exists
  obtain ⟨N,e,Y,sy,shape,A,D,supp,diag,small,back,symm,reset⟩ :=
    geom n k X sm hk c hx hc zc per s
  apply back
  refine orbit A D _ small symm reset (by omega) ?_
  intro S w hw b π hb
  obtain ⟨hy,sw,zw,pw⟩ := diag S w hw
  obtain ⟨a,ne,m⟩ := rel N e Y sy shape w hy sw zw pw b π
    (gap.trans_le (by exact_mod_cast hb))
  exact ⟨a,ne,supp _ m⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R2
end

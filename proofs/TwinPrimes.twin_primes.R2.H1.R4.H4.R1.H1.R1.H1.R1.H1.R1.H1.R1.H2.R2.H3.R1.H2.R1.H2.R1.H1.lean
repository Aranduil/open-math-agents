import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
No ordered large-short term survives in the cube-root strip.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
structure HardHBTriageCuts where
  long : ℕ
  short : ℕ
  balanceLower : ℕ
  balanceUpper : ℕ
def hardHBTriageCuts (x a κ : ℝ) (n : ℕ) : HardHBTriageCuts :=
  ⟨⌊(n : ℝ)^(1-2*a)⌋₊,⌊x^κ⌋₊,⌈(n : ℝ)^a⌉₊,⌊(n : ℝ)^(1-a)⌋₊⟩
def hardHBFactorAt (l : List ℕ) (i : ℕ) : ℕ := l[i]!
def hardHBIndexedProduct (l : List ℕ) (I : Finset ℕ) : ℕ :=
  ∏ i ∈ I, hardHBFactorAt l i
theorem hardHBTriage_long_iff (x a κ : ℝ) (n v : ℕ) :
    (hardHBTriageCuts x a κ n).long < v ↔ (n : ℝ)^(1-2*a) < (v : ℝ) :=
  Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)
theorem hardHBTriage_balanced_iff (x a κ : ℝ) (n v : ℕ) :
    ((hardHBTriageCuts x a κ n).balanceLower ≤ v ∧
      v ≤ (hardHBTriageCuts x a κ n).balanceUpper) ↔
    (n : ℝ)^a ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ)^(1-a) := by
  change (⌈(n : ℝ)^a⌉₊ ≤ v ∧ v ≤ ⌊(n : ℝ)^(1-a)⌋₊) ↔ _
  rw [Nat.ceil_le,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
def hardHBTypeIIBalancedSubsets (D : HardHBTriageCuts) (l : List ℕ) :
    Finset (Finset ℕ) :=
  (range l.length).powerset.filter (fun I =>
    D.balanceLower ≤ hardHBIndexedProduct l I ∧ hardHBIndexedProduct l I ≤ D.balanceUpper)
def hardHBTypeIDominant (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  ∃ i ∈ range l.length, D.balanceUpper < hardHBFactorAt l i
def hardHBLongIndices (D : HardHBTriageCuts) (l : List ℕ) : Finset ℕ :=
  (range l.length).filter (fun i => D.long < hardHBFactorAt l i)
def hardHBShortProduct (D : HardHBTriageCuts) (l : List ℕ) : ℕ :=
  hardHBIndexedProduct l (range l.length \ hardHBLongIndices D l)
def hardHBThreeLongFree (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  (hardHBLongIndices D l).card = 3 ∧
    ∀ i ∈ hardHBLongIndices D l, j.val+1 ≤ i
def hardHBThreeLongTypeIII (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ hardHBShortProduct D l ∈ Icc 1 D.short
def hardHBThreeLongAboveShortCut (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ D.short < hardHBShortProduct D l
theorem hardHBThreeLongAboveShortCut_bound {x a κ : ℝ} (hx : 0 ≤ x) {n : ℕ}
    {j : Fin 6} {l : List ℕ}
    (h : hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) j l) :
    x^κ < (hardHBShortProduct (hardHBTriageCuts x a κ n) l : ℝ) :=
  (Nat.floor_lt (Real.rpow_nonneg hx _)).mp h.2.2.2
theorem hardHBIndexedProduct_range (l : List ℕ) :
    hardHBIndexedProduct l (range l.length) = l.prod := by
  induction l with
  | nil => simp [hardHBIndexedProduct]
  | cons a l ih =>
      simp only [hardHBIndexedProduct,hardHBFactorAt] at ih ⊢
      rw [List.length_cons,prod_range_succ']
      simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,List.prod_cons,ih,mul_comm]
theorem hardHBShortMul_longProduct (D : HardHBTriageCuts) {n : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) :
    hardHBShortProduct D l*hardHBIndexedProduct l (hardHBLongIndices D l) = n := by
  have hp : l.prod = n := (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hShort :
      range l.length \ hardHBLongIndices D l =
        (range l.length).filter (fun i => ¬D.long < hardHBFactorAt l i) := by
    ext i
    simp only [Finset.mem_sdiff,hardHBLongIndices,mem_filter]
    tauto
  unfold hardHBShortProduct
  rw [hShort,hardHBLongIndices,mul_comm]
  unfold hardHBIndexedProduct
  rw [prod_filter_mul_prod_filter_not]
  change hardHBIndexedProduct l (range l.length) = n
  exact (hardHBIndexedProduct_range l).trans hp
theorem hardHBOrderedFactor_pos {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {i : ℕ} (hi : i ∈ range l.length) :
    0 < hardHBFactorAt l i := by
  obtain ⟨hn,_,hp⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hp] at hd
  exact Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
private theorem hardHB_smallGreedy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : ι → ℝ) {a b : ℝ} (hb : b < a) :
    (∀ i ∈ S, u i ≤ 1-2*a) → a ≤ b+∑ i ∈ S, u i →
      ∃ U ⊆ S, a ≤ b+∑ i ∈ U, u i ∧ b+∑ i ∈ U, u i ≤ 1-a := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ h
      simp only [sum_empty,add_zero] at h
      exact (not_le_of_gt hb h).elim
  | insert i S hi ih =>
      intro hSmall hTotal
      by_cases hS : a ≤ b+∑ i ∈ S, u i
      · obtain ⟨U,hU,hlo,hhi⟩ := ih
          (fun j hj => hSmall j (mem_insert_of_mem hj)) hS
        exact ⟨U,hU.trans (subset_insert _ _),hlo,hhi⟩
      · refine ⟨insert i S,Subset.rfl,hTotal,?_⟩
        rw [sum_insert hi]
        have hiSmall := hSmall i (mem_insert_self _ _)
        linarith only [hiSmall,lt_of_not_ge hS]
private theorem hardHB_pair_subset {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) : ({i,j} : Finset ι) ⊆ S :=
  insert_subset hi (singleton_subset_iff.mpr hj)
private theorem hardHB_sum_pair {ι : Type*} [DecidableEq ι] (u : ι → ℝ)
    {i j : ι} (hij : i ≠ j) : (∑ t ∈ ({i,j} : Finset ι), u t) = u i+u j := by
  simp [hij]
theorem hardHB_threeLong_of_noBalanced_noDominant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : ι → ℝ) {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNonneg : ∀ i ∈ S, 0 ≤ u i) (hTotal : (∑ i ∈ S, u i) = 1)
    (hNo : ∀ T ⊆ S, ¬(a ≤ (∑ i ∈ T, u i) ∧ (∑ i ∈ T, u i) ≤ 1-a))
    (hDom : ∀ i ∈ S, u i ≤ 1-a) :
    (S.filter (fun i => 1-2*a < u i)).card = 3 := by
  let L := S.filter (fun i => 1-2*a < u i)
  let K := S.filter (fun i => ¬(1-2*a < u i))
  have hLS : L ⊆ S := filter_subset _ _
  have hKS : K ⊆ S := filter_subset _ _
  have ha₀ : 0 < a := by linarith
  have hEach (i : ι) (hi : i ∈ S) : u i < a := by
    by_contra! hh
    exact hNo {i} (singleton_subset_iff.mpr hi) (by simpa using And.intro hh (hDom i hi))
  have hKsmall (i : ι) (hi : i ∈ K) : u i ≤ 1-2*a :=
    le_of_not_gt (mem_filter.mp hi).2
  have hSmall : (∑ i ∈ K, u i) < a := by
    by_contra! hh
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u ha₀ hKsmall (by simpa only [zero_add] using hh)
    exact hNo U (hU.trans hKS) (by simpa only [zero_add] using And.intro hlo hhi)
  have hSplit : (∑ i ∈ L, u i)+(∑ i ∈ K, u i) = 1 :=
    (sum_filter_add_sum_filter_not (s := S) (fun i => 1-2*a < u i) u).trans hTotal
  have hLtwo : 1 < L.card := by
    by_contra! h
    have hc : (L.card : ℝ) ≤ 1 := by exact_mod_cast h
    have hLa : (∑ i ∈ L, u i) ≤ a := calc
      _ ≤ ∑ _i ∈ L, a := sum_le_sum (fun i hi => (hEach i (hLS hi)).le)
      _ = (L.card : ℝ)*a := by simp [nsmul_eq_mul]
      _ ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ha₀.le
    linarith only [hLa,hSplit,hSmall,ha']
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hLtwo
  have hAtLeast : 3 ≤ L.card := by
    by_contra! hlt
    have hPair : ({i,j} : Finset ι) = L :=
      eq_of_subset_of_card_le (hardHB_pair_subset hi hj)
        (by simp [hij]; omega)
    have hSumL : (∑ k ∈ L, u k) = u i+u j := by
      rw [← hPair,hardHB_sum_pair u hij]
    have hTotalK : a ≤ u i+∑ k ∈ K, u k := by
      rw [hSumL] at hSplit
      linarith only [hSplit,hEach j (hLS hj),ha']
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u (hEach i (hLS hi)) hKsmall hTotalK
    have hiU : i ∉ U := fun h => (mem_filter.mp (hU h)).2 (mem_filter.mp hi).2
    exact hNo (insert i U) (insert_subset (hLS hi) (hU.trans hKS))
      (by simpa only [sum_insert hiU] using And.intro hlo hhi)
  have hTwo (u₀ v₀ : ι) (hu₀ : u₀ ∈ L) (hv₀ : v₀ ∈ L) (hne : u₀ ≠ v₀) :
      1-a < u u₀+u v₀ := by
    have hval₁ := (mem_filter.mp hu₀).2
    have hval₂ := (mem_filter.mp hv₀).2
    by_contra! hh
    apply hNo {u₀,v₀} (hardHB_pair_subset (hLS hu₀) (hLS hv₀))
    rw [hardHB_sum_pair u hne]
    exact ⟨by linarith only [ha',hval₁,hval₂],hh⟩
  have hAtMost : L.card ≤ 3 := by
    by_contra! hgt
    let V := (L.erase i).erase j
    have hj' : j ∈ L.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hVcard : V.card = L.card-1-1 := by
      dsimp only [V]
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
    have hVtwo : 1 < V.card := by omega
    obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hVtwo
    have hVL : V ⊆ L := (erase_subset _ _).trans (erase_subset _ _)
    have hVsum : u k+u l ≤ ∑ z ∈ V, u z := by
      rw [← hardHB_sum_pair u hkl]
      exact sum_le_sum_of_subset_of_nonneg (hardHB_pair_subset hk hl)
        (fun z hz _ => hNonneg z (hLS (hVL hz)))
    have hLsum : (∑ z ∈ V, u z)+u j+u i = ∑ z ∈ L, u z := calc
      _ = (∑ z ∈ L.erase i, u z)+u i := by
        dsimp only [V]
        rw [sum_erase_add _ _ hj']
      _ = _ := sum_erase_add _ _ hi
    have hLle : (∑ z ∈ L, u z) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hLS (fun z hz _ => hNonneg z hz)).trans_eq hTotal
    linarith only [hLsum,hLle,hVsum,hTwo i j hi hj hij,hTwo k l (hVL hk) (hVL hl) hkl,ha']
  exact le_antisymm hAtMost hAtLeast
theorem hardHBThreeLongFree_of_noBalanced_noDominant
    {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNo : ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty)
    (hDom : ¬hardHBTypeIDominant (hardHBTriageCuts x a κ n) l)
    (hMu : ∀ i ∈ range l.length, i < j.val+1 →
      hardHBFactorAt l i ≤ (hardHBTriageCuts x a κ n).long) :
    hardHBThreeLongFree (hardHBTriageCuts x a κ n) j l := by
  let S := range l.length
  let D := hardHBTriageCuts x a κ n
  let L := Real.log (n : ℝ)
  let u (i : ℕ) := Real.log (hardHBFactorAt l i : ℝ)/L
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hFactor (i : ℕ) (hi : i ∈ S) : 0 < (hardHBFactorAt l i : ℝ) := by
    exact_mod_cast hardHBOrderedFactor_pos hl hi
  have hNonneg (i : ℕ) (hi : i ∈ S) : 0 ≤ u i :=
    div_nonneg (Real.log_natCast_nonneg _) hL.le
  have hProd (U : Finset ℕ) (hU : U ⊆ S) : 0 < hardHBIndexedProduct l U :=
    prod_pos (fun i hi => hardHBOrderedFactor_pos hl (hU hi))
  have hLogSum (U : Finset ℕ) (hU : U ⊆ S) :
      (∑ i ∈ U, u i) = Real.log (hardHBIndexedProduct l U : ℝ)/L := by
    have hh : Real.log (hardHBIndexedProduct l U : ℝ) =
        ∑ i ∈ U, Real.log (hardHBFactorAt l i : ℝ) := by
      simp only [hardHBIndexedProduct,Nat.cast_prod]
      exact Real.log_prod (fun i hi => (hFactor i (hU hi)).ne')
    rw [hh,sum_div]
  have hAll : (∑ i ∈ S,u i) = 1 := by
    have hp : hardHBIndexedProduct l S = n :=
      (hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2
    rw [hLogSum S Subset.rfl,hp]
    exact div_self hL.ne'
  have hNoReal (U : Finset ℕ) (hU : U ⊆ S) :
      ¬(a ≤ (∑ i ∈ U,u i) ∧ (∑ i ∈ U,u i) ≤ 1-a) := by
    rintro ⟨haU,hUa⟩
    rw [hLogSum U hU] at haU hUa
    have hp : 0 < (hardHBIndexedProduct l U : ℝ) := by exact_mod_cast hProd U hU
    have hLo := (Real.log_le_log_iff (Real.rpow_pos_of_pos hn₀ a) hp).mp (by
      rw [Real.log_rpow hn₀]
      exact (le_div_iff₀ hL).mp haU)
    have hHi := (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hn₀ (1-a))).mp (by
      rw [Real.log_rpow hn₀]
      exact (div_le_iff₀ hL).mp hUa)
    exact hNo ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hU,
      (hardHBTriage_balanced_iff x a κ n (hardHBIndexedProduct l U)).mpr ⟨hLo,hHi⟩⟩⟩
  have hDomReal (i : ℕ) (hi : i ∈ S) : u i ≤ 1-a := by
    have hni : hardHBFactorAt l i ≤ D.balanceUpper :=
      le_of_not_gt (fun hs => hDom ⟨i,hi,hs⟩)
    have hiR : (hardHBFactorAt l i : ℝ) ≤ (n : ℝ)^(1-a) :=
      (Nat.cast_le.mpr hni).trans (Nat.floor_le (Real.rpow_nonneg hn₀.le _))
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hn₀]
    exact Real.log_le_log (hFactor i hi) hiR
  have hAxes : S.filter (fun i => 1-2*a < u i) = hardHBLongIndices D l := by
    ext i
    simp only [hardHBLongIndices,mem_filter]
    constructor
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      apply (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mpr
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn₀ _) (hFactor i hi)).mp
      rw [Real.log_rpow hn₀]
      exact (lt_div_iff₀ hL).mp hh
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      have he := (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mp hh
      apply (lt_div_iff₀ hL).mpr
      rw [← Real.log_rpow hn₀]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) he
  refine ⟨?_,?_⟩
  · rw [← hAxes]
    exact hardHB_threeLong_of_noBalanced_noDominant S u ha ha' hNonneg hAll hNoReal hDomReal
  · intro i hi
    obtain ⟨his,hLong⟩ := mem_filter.mp hi
    exact le_of_not_gt (fun h => (not_le_of_gt hLong) (hMu i his h))
private theorem hardHBOrderedValue_replicate_zero (f : ArithmeticFunction ℝ)
    (F : List (ArithmeticFunction ℝ)) (i k : ℕ) (l : List ℕ)
    (hik : i < k) (hil : i < l.length) (hz : f (hardHBFactorAt l i) = 0) :
    hardHBOrderedValue (List.replicate k f ++ F) l = 0 := by
  induction i generalizing k l with
  | zero =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              have h : f a = 0 := by simpa [hardHBFactorAt] using hz
              rw [h,zero_mul]
  | succ i ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              rw [ih k l (by omega) (by simp only [List.length_cons] at hil; omega)
                (by simpa [hardHBFactorAt] using hz),mul_zero]
theorem hardHBOrderedCoeff_moebius_support {y : ℕ} {j : Fin 6} {l : List ℕ}
    (h : hardHBOrderedCoeff y j l ≠ 0) {i : ℕ} (hi : i < j.val+1)
    (hil : i < l.length) : hardHBFactorAt l i ≤ y := by
  by_contra! hn
  have h₀ : moebiusHead y (hardHBFactorAt l i) = 0 := by
    rw [moebiusHead,truncateLE_apply,if_neg (not_le_of_gt hn)]
  have hV : hardHBOrderedValue (hardHBOrderedFunctions y j) l = 0 := by
    unfold hardHBOrderedFunctions
    rw [List.append_assoc]
    exact hardHBOrderedValue_replicate_zero _ _ i _ _ hi hil h₀
  exact h (by simp [hardHBOrderedCoeff,hV])
private theorem hardHB_sixthRoot_le_longFloor {x a : ℝ} (hx : 32 ≤ x) (ha : a ≤ 2/5)
    {n : ℕ} (hxn : x < (n : ℝ)) :
    ⌊(2*x)^(1/6 : ℝ)⌋₊ ≤ ⌊(n : ℝ)^(1-2*a)⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < (n : ℝ) := hx₀.trans hxn
  have hA : 0 ≤ 1-2*a := by linarith
  have hLog2 : 5*Real.log 2 ≤ Real.log x := by
    have hx' : (2 : ℝ)^5 ≤ x := calc
      _ = 32 := by norm_num
      _ ≤ _ := hx
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^5) hx'
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  apply Nat.floor_mono
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hn₀ _)).mp
  have hTwoX : 0 < 2*x := by positivity
  rw [Real.log_rpow hTwoX,Real.log_mul (by norm_num) hx₀.ne',Real.log_rpow hn₀]
  calc
    _ ≤ (1/5 : ℝ)*Real.log x := by linarith only [hLog2]
    _ ≤ (1-2*a)*Real.log x := mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ hxn.le) hA
theorem hardHBOrdered_nonzero_trichotomy {x a κ : ℝ} (hx : 32 ≤ x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) {n : ℕ}
    (hxn : x < (n : ℝ)) {j : Fin 6} {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x a κ n
    (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
      hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l := by
  let D := hardHBTriageCuts x a κ n
  change (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
    hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l
  by_cases hII : (hardHBTypeIIBalancedSubsets D l).Nonempty
  · exact Or.inl hII
  by_cases hI : hardHBTypeIDominant D l
  · exact Or.inr (Or.inl hI)
  have hn : 1 < n := by exact_mod_cast (show (1 : ℝ) < (n : ℝ) by linarith)
  have hMu (i : ℕ) (his : i ∈ range l.length) (hi : i < j.val+1) :
      hardHBFactorAt l i ≤ D.long :=
    (hardHBOrderedCoeff_moebius_support hCoeff hi (mem_range.mp his)).trans
      (hardHB_sixthRoot_le_longFloor hx ha' hxn)
  have hThree := hardHBThreeLongFree_of_noBalanced_noDominant hn hl ha ha' hII hI hMu
  have hPos : 0 < hardHBShortProduct D l :=
    Nat.pos_of_dvd_of_pos ⟨_,(hardHBShortMul_longProduct D hl).symm⟩
      (zero_lt_one.trans hn)
  by_cases hCut : hardHBShortProduct D l ≤ D.short
  · exact Or.inr (Or.inr (Or.inl ⟨hII,hI,hThree,mem_Icc.mpr ⟨hPos,hCut⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hII,hI,hThree,lt_of_not_ge hCut⟩))
end H1Tail.TypeIII
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
open H1Tail.TypeIII

namespace H1Tail.TypeIII

theorem hardHBShortProduct_lt_rpow_of_threeLong
    {x a κ : ℝ} {n : ℕ} {o : Fin 6} {l : List ℕ}
    (hn : 1 < n) (ha : a ≤ 2/5) (hl : l ∈ hardHBOrderedOrderSupport n o)
    (hNo : ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty)
    (hThree : hardHBThreeLongFree (hardHBTriageCuts x a κ n) o l) :
    (hardHBShortProduct (hardHBTriageCuts x a κ n) l : ℝ) < (n : ℝ)^((3*a-1)/2) := by
  let D := hardHBTriageCuts x a κ n
  let L := hardHBLongIndices D l
  let T := hardHBShortProduct D l
  let f := hardHBFactorAt l
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hL : L.card = 3 := hThree.1
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < L.card)
  have hj' : j ∈ L.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hR : 0 < ((L.erase i).erase j).card := by
    rw [card_erase_of_mem hj',card_erase_of_mem hi,hL]
    decide
  obtain ⟨k,hk⟩ := card_pos.mp hR
  have hk' := (mem_erase.mp hk).2
  have hkL := (mem_erase.mp hk').2
  have hjk : j ≠ k := Ne.symm (mem_erase.mp hk).1
  have hik : i ≠ k := Ne.symm (mem_erase.mp hk').1
  have hFin : ({i,j,k} : Finset ℕ) = L :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hkL)))
      (by rw [hL]; simp [hij,hik,hjk])
  have hf (i : ℕ) (hi : i ∈ L) : (n : ℝ)^(1-2*a) < (f i : ℝ) :=
    (hardHBTriage_long_iff x a κ n (f i)).mp (mem_filter.mp hi).2
  have hfpos (i : ℕ) (hi : i ∈ L) : 0 < (f i : ℝ) :=
    (Real.rpow_pos_of_pos hn₀ _).trans (hf i hi)
  have hPair (u v : ℕ) (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
      (1-a)*Real.log (n : ℝ) < Real.log (f u : ℝ)+Real.log (f v : ℝ) := by
    have hp : hardHBIndexedProduct l {u,v} = f u*f v := by simp [hardHBIndexedProduct,f,hne]
    have hsub : ({u,v} : Finset ℕ) ⊆ range l.length :=
      insert_subset (mem_filter.mp hu).1 (singleton_subset_iff.mpr (mem_filter.mp hv).1)
    have hlo : (n : ℝ)^a < (f u : ℝ)*(f v : ℝ) := calc
      _ ≤ (n : ℝ)^((1-2*a)+(1-2*a)) :=
        Real.rpow_le_rpow_of_exponent_le hnR.le (by linarith only [ha])
      _ = _ := Real.rpow_add hn₀ _ _
      _ < _ := mul_lt_mul'' (hf u hu) (hf v hv) (Real.rpow_nonneg hn₀.le _)
        (Real.rpow_nonneg hn₀.le _)
    have hup : (n : ℝ)^(1-a) < (f u : ℝ)*(f v : ℝ) := by
      by_contra! he
      apply hNo
      refine ⟨{u,v},mem_filter.mpr ⟨mem_powerset.mpr hsub,?_⟩⟩
      apply (hardHBTriage_balanced_iff x a κ n (hardHBIndexedProduct l {u,v})).mpr
      simpa only [hp,Nat.cast_mul] using And.intro hlo.le he
    have he := Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) hup
    rwa [Real.log_rpow hn₀, Real.log_mul (hfpos u hu).ne' (hfpos v hv).ne'] at he
  have hprod : T*(f i*f j*f k) = n := by
    have h := hardHBShortMul_longProduct D hl
    rw [show hardHBLongIndices D l = {i,j,k} from hFin.symm,hardHBIndexedProduct,
      prod_insert (by simp [hij,hik]),prod_insert (by simp [hjk]),prod_singleton] at h
    simpa only [f,T,mul_assoc] using h
  have hT : T ≠ 0 := by intro hz; rw [hz,zero_mul] at hprod; omega
  have hprodR : (T : ℝ)*((f i : ℝ)*(f j : ℝ)*(f k : ℝ)) = (n : ℝ) := by exact_mod_cast hprod
  have hlog := congrArg Real.log hprodR
  have hLongPos := mul_pos (mul_pos (hfpos i hi) (hfpos j hj)) (hfpos k hkL)
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hT) hLongPos.ne',
    Real.log_mul (mul_pos (hfpos i hi) (hfpos j hj)).ne' (hfpos k hkL).ne',
    Real.log_mul (hfpos i hi).ne' (hfpos j hj).ne'] at hlog
  apply (Real.log_lt_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hT)
    (Real.rpow_pos_of_pos hn₀ _)).mp
  rw [Real.log_rpow hn₀]
  linarith only [hlog,hPair i j hi hj hij,hPair i k hi hkL hik,hPair j k hj hkL hjk]

/-- In this initial strip the original moving upper endpoint `Y ≤ 2*x`
still leaves the entire three-long range below the cutoff `x^κ`. -/
theorem hardHBAboveShortCut_empty_near_cubeRoot
    {x a κ : ℝ} {n : ℕ} {o : Fin 6} {l : List ℕ}
    (hx : 32 ≤ x) (hκ : 0 < κ) (ha : a ≤ 2/5) (has : a ≤ 1/3+13*κ/25)
    (hxn : x < (n : ℝ)) (hnx : (n : ℝ) ≤ 2*x) (hl : l ∈ hardHBOrderedOrderSupport n o) :
    ¬hardHBThreeLongAboveShortCut (hardHBTriageCuts x a κ n) o l := by
  intro h
  have hn : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith only [hx,hxn])
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hRoot : (2 : ℝ) ≤ x^(1/5 : ℝ) := by
    have hpow : (2 : ℝ)^(5 : ℝ) ≤ x := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      convert hx using 1 <;> norm_num
    calc
      _ = ((2 : ℝ)^(5 : ℝ))^(1/5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hnx' : (n : ℝ) ≤ x^(6/5 : ℝ) := calc
    _ ≤ 2*x := hnx
    _ ≤ x^(1/5 : ℝ)*x := mul_le_mul_of_nonneg_right hRoot hx₀.le
    _ = x^(1/5 : ℝ)*x^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; norm_num
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hxn,hx₁]
  have hpow : (n : ℝ)^((3*a-1)/2) ≤ x^κ := calc
    _ ≤ (n : ℝ)^(39*κ/50) := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [has])
    _ ≤ (x^(6/5 : ℝ))^(39*κ/50) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnx' (by positivity)
    _ = x^((6/5)*(39*κ/50)) := (Real.rpow_mul hx₀.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hκ])
  exact (not_lt_of_ge hpow) ((hardHBThreeLongAboveShortCut_bound hx₀.le h).trans
    (hardHBShortProduct_lt_rpow_of_threeLong hn ha hl h.1 h.2.2.1))

end H1Tail.TypeIII

private def factorTuples : ℕ → ℕ → Finset (List ℕ) :=
  Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))

private theorem tuples_eq (m n : ℕ) : hardHBOrderedFactors m n = factorTuples m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [hardHBOrderedFactors]
    change _ = n.divisorsAntidiagonal.biUnion (fun p => (factorTuples m p.2).image (List.cons p.1))
    simp only [ih]

private theorem short_factors (x a κ : ℝ) (k : ℕ) (l : List ℕ) :
    hardHBShortProduct (hardHBTriageCuts x a κ k) l =
      ((range l.length).filter (fun i=>l[i]!≤⌊(k:ℝ)^(1-2*a)⌋₊)).prod (fun i=>l[i]!) := by
  unfold hardHBShortProduct hardHBIndexedProduct hardHBLongIndices
  refine prod_congr ?_ fun _ _ => rfl
  calc
    _ = (range l.length).filter (fun i =>
        ¬((hardHBTriageCuts x a κ k).long < hardHBFactorAt l i)) :=
      (Finset.filter_not (fun i => (hardHBTriageCuts x a κ k).long < hardHBFactorAt l i)
        (range l.length)).symm
    _ = _ := by
      apply Finset.filter_congr
      intro i _
      exact not_lt

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro x hx a' ha ha' hNear k hk₁ hk₂ T G Q U R
  apply sum_eq_zero
  intro o _
  apply sum_eq_zero
  intro L hL
  obtain ⟨hT,hSelection⟩ := mem_filter.mp hL
  have hSupport : L ∈ hardHBOrderedOrderSupport k o := by
    simpa only [hardHBOrderedOrderSupport,tuples_eq,factorTuples,T] using hT
  change hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o L = 0
  by_contra hnonzero
  let D := hardHBTriageCuts x a' (1/2000000) k
  have hBal : hardHBTypeIIBalancedSubsets D L = Q k L := by
    ext I
    simp only [mem_filter,hardHBTypeIIBalancedSubsets,hardHBIndexedProduct,hardHBFactorAt,
      hardHBTriageCuts,D,Q]
  have hDom : ¬hardHBTypeIDominant D L := by
    simpa only [hardHBTypeIDominant,hardHBTriageCuts,D,U,hardHBFactorAt] using hSelection.1.2
  have hShort : hardHBShortProduct D L = R k L := short_factors x a' (1/2000000) k L
  have hCases := hardHBOrdered_nonzero_trichotomy (κ := 1/2000000) hx ha ha' hk₁ hSupport hnonzero
  rcases hCases with h | h | h | h
  · exact hSelection.1.1 (hBal ▸ h)
  · exact hDom h
  · exact hSelection.2 (hShort ▸ (mem_Icc.mp h.2.2.2).2)
  · have hstrip : a' ≤ 1/3+13*(1/2000000:ℝ)/25 := by
      convert hNear using 1 <;> ring
    exact hardHBAboveShortCut_empty_near_cubeRoot hx (by norm_num) ha' hstrip
      hk₁ hk₂ hSupport h

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

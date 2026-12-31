import OMAStatements.S_neural_code_four_maximal_codewords_convex
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @signal-y-observatory. Counterexample due to Henry Chan Jung (DOI 10.5281/zenodo.24733706, CC BY 4.0).
-- Source: https://arxiv.org/abs/2510.20323 (23 October 2025), Conjecture 1.1 (A. Jeffs)
open OMA.S_neural_code_four_maximal_codewords_convex
namespace Candidate
noncomputable section
abbrev W := Finset (Fin 7)
abbrev E := EuclideanSpace ℝ (Fin 4)
def codeFinset : Finset W := {∅,{0,1},{0,2},{0,1,3},{0,1,4},{0,2,5},{0,2,6},
  {0,1,2},{0,1,3,4},{0,2,5,6},{0,1,2,3,5},{0,1,2,4,6}}
def code : Set W := ↑codeFinset
theorem empty_mem : ∅ ∈ code := by change ∅ ∈ codeFinset; decide
theorem apex : ∀ w ∈ code, w ≠ ∅ → (0 : Fin 7) ∈ w := by
  change ∀ w ∈ codeFinset, w ≠ ∅ → 0 ∈ w
  decide +kernel
theorem facets : {w | IsFacet code w}.ncard ≤ 4 := by
  let F : Finset W := {{0,1,3,4},{0,2,5,6},{0,1,2,3,5},{0,1,2,4,6}}
  have h : ∀ w ∈ codeFinset, (∀ c ∈ codeFinset, w ⊆ c → c = w) → w ∈ F := by
    unfold F
    decide +kernel
  exact (Set.ncard_le_ncard (t := (↑F : Set W)) (fun w hw => h w hw.1 hw.2)
    F.finite_toSet).trans (by rw [Set.ncard_coe_finset]; unfold F; decide)

def S (x : E) := x 0 + x 1 + x 2 + x 3
def D : Set E := {x | 0 < S x}
def H (j : Fin 4) : Set E := {x | x j < 0}
def U : Fin 7 → Set E := ![D ∩ (H 1 ∪ H 0), D ∩ H 1, D ∩ H 0,
  D ∩ H 1 ∩ H 3, D ∩ H 1 ∩ H 2, D ∩ H 0 ∩ H 3, D ∩ H 0 ∩ H 2]
theorem opened : ∀ j, IsOpen (U j) := by
  have d : IsOpen D := isOpen_lt continuous_const (by unfold S; fun_prop)
  have h (j) : IsOpen (H j) := isOpen_lt (by fun_prop) continuous_const
  intro j
  fin_cases j <;> simp [U] <;> repeat' first | apply IsOpen.inter | apply IsOpen.union | exact d | exact h _
theorem cv : ∀ j, j ≠ 0 → Convex ℝ (U j) := by
  have d : Convex ℝ D := convex_halfSpace_gt (f := S)
    ⟨by intros; simp [S]; ring, by intros; simp [S]; ring⟩ 0
  have h (j) : Convex ℝ (H j) :=
    convex_halfSpace_lt (EuclideanSpace.proj j).isLinear 0
  intro j hj
  fin_cases j <;> simp [U] at * <;> repeat' first | apply Convex.inter | exact d | exact h _

def pat (p q r s : Bool) : W :=
  Finset.univ.filter fun j => (![q || p,q,p,q && s,q && r,p && s,p && r] j) = true
theorem patterns : ∀ p q r s : Bool, (p && q && r && s) = false → pat p q r s ∈ codeFinset := by
  decide
theorem word (x : E) : ∃ w ∈ code, ∀ j, x ∈ U j ↔ j ∈ w := by
  by_cases hd : 0 < S x
  · have h : (decide (x 0 < 0) && decide (x 1 < 0) && decide (x 2 < 0) && decide (x 3 < 0)) = false := by
      simp
      unfold S at hd
      intros
      linarith
    refine ⟨_, patterns _ _ _ _ h, ?_⟩
    intro j
    fin_cases j <;> simp [U,D,H,hd,pat]
  exact ⟨∅, empty_mem, by intro j; fin_cases j <;> simp [U,D,H,hd]⟩

-- Every permitted sign pattern has a uniform witness. A positive
-- coordinate contributes four, dominating all three negative ones.
def val (b : Bool) : ℝ := if b then -1 else 4

lemma signs (p q r s : Bool) (h : (p && q && r && s) = false) :
    ∃ x : E, ∀ j, x ∈ U j ↔ j ∈ pat p q r s := by
  let x : E := WithLp.toLp 2 ![val p, val q, val r, val s]
  have hd : x ∈ D := by
    change 0 < val p + val q + val r + val s
    cases p <;> cases q <;> cases r <;> cases s <;> norm_num [val] at *
  have neg (b : Bool) : val b < 0 ↔ b = true := by cases b <;> norm_num [val]
  have h0 : x ∈ H 0 ↔ p = true := neg p
  have h1 : x ∈ H 1 ↔ q = true := neg q
  have h2 : x ∈ H 2 ↔ r = true := neg r
  have h3 : x ∈ H 3 ↔ s = true := neg s
  refine ⟨x, ?_⟩
  intro j
  fin_cases j <;> simp [U, hd, h0, h1, h2, h3, pat]

theorem realizes : Realizes code U := by
  refine ⟨opened, fun w => ⟨?_, ?_⟩⟩
  · have allPatterns : ∀ v ∈ codeFinset, ∃ p q r s : Bool,
        (p && q && r && s) = false ∧ pat p q r s = v := by decide +kernel
    intro hw
    obtain ⟨p,q,r,s,h,rfl⟩ := allPatterns w hw
    exact signs p q r s h
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv,h⟩ := word x
    rwa [show w = v from Finset.ext fun j => (hx j).symm.trans (h j)]

abbrev T := Finset W
def tr (a : W) := codeFinset.filter fun w => a ⊆ w

def masks : Finset ℕ := {4095,3482,3812,1288,2320,1568,2624,3200,256,512,1024,2048,4094}
def neuron : Fin 7 → ℕ := ![4094,3482,3812,1288,2320,1568,2624]
def atWord : Fin 12 → W := ![∅,{0,1},{0,2},{0,1,3},{0,1,4},{0,2,5},{0,2,6},
  {0,1,2},{0,1,3,4},{0,2,5,6},{0,1,2,3,5},{0,1,2,4,6}]
def Rep (A : T) (n : ℕ) : Prop :=
  ∀ i : ℕ, n.testBit i = true ↔ ∃ h : i < 12, atWord ⟨i,h⟩ ∈ A
theorem repSmall {A : T} {n : ℕ} (hn : n < 4096)
    (h : ∀ i : Fin 12, n.testBit i.val = true ↔ atWord i ∈ A) : Rep A n := by
  intro i
  by_cases hi : i < 12
  · simp [hi, h ⟨i,hi⟩]
  have lt : n < 2^i := lt_of_lt_of_le (show n < 2^12 from hn)
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
  simp [Nat.testBit_lt_two_pow lt, hi]
theorem Rep.inter {A B : T} {a b : ℕ} (ha : Rep A a) (hb : Rep B b) :
    Rep (A ∩ B) (a &&& b) := by
  intro i
  by_cases hi : i < 12 <;> simp [ha i,hb i,hi]
theorem Rep.unique {A : T} {a b : ℕ} (ha : Rep A a) (hb : Rep A b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ((ha i).trans (hb i).symm)
theorem zeroRep : Rep ∅ 0 := by intro i; simp
theorem coverWords : ∀ w ∈ codeFinset, ∃ i : Fin 12, atWord i = w := by decide +kernel

theorem listed (a : W) (ha : tr a ≠ ∅) : ∃ n ∈ masks, Rep (tr a) n := by
  induction a using Finset.induction_on with
  | empty =>
    exact ⟨4095,by decide,repSmall (by decide) (by decide)⟩
  | @insert j a _ ih =>
    have e : tr (insert j a) = tr a ∩ tr {j} := by
      ext w
      simp only [tr, Finset.mem_filter, Finset.mem_inter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.1,h.2.1⟩, fun h => ⟨h.1.1,h.2.2,h.1.2⟩⟩
    obtain ⟨n,hn,r⟩ := ih fun h => ha (by simp [e,h])
    have single : ∀ k, Rep (tr {k}) (neuron k) := by
      have h : ∀ k, ∀ i : Fin 12, (neuron k).testBit i.val = true ↔ atWord i ∈ tr {k} := by decide +kernel
      exact fun k => repSmall ((show ∀ l, neuron l < 4096 by decide) k) (h k)
    have rr : Rep (tr (insert j a)) (n &&& neuron j) := e.symm ▸ r.inter (single j)
    refine ⟨_,?_,rr⟩
    have cl : ∀ m ∈ masks, ∀ k, m &&& neuron k ≠ 0 → m &&& neuron k ∈ masks := by decide +kernel
    apply cl n hn j
    obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    obtain ⟨i,rfl⟩ := coverWords w (Finset.mem_filter.mp hw).1
    have bit := (rr i.val).mpr ⟨i.isLt,hw⟩
    intro eq
    simp [eq] at bit

abbrev rampOK (a b c : ℕ) := ∀ r ∈ masks, a &&& b &&& r = 0 →
    a &&& r ≠ 0 → b &&& r ≠ 0 → c &&& r ≠ 0 → False
instance (a b c : ℕ) : Decidable (rampOK a b c) := by unfold rampOK; infer_instance
abbrev thirdOK (a b : ℕ) := ∀ c ∈ masks, a &&& b = a &&& c → a &&& b = b &&& c → rampOK a b c
instance (a b : ℕ) : Decidable (thirdOK a b) := by unfold thirdOK; infer_instance
theorem maskCheck : ∀ a ∈ masks, ∀ b ∈ masks, a &&& b ≠ 0 → thirdOK a b := by decide +kernel

theorem pairNZ {s t : W} {a b : ℕ} (ha : Rep (tr s) a) (hb : Rep (tr t) b)
    (hne : tr s ∩ tr t ≠ ∅) : a &&& b ≠ 0 := by
  obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨i,rfl⟩ := coverWords w (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).1
  have bit := (ha.inter hb i.val).mpr ⟨i.isLt,hw⟩
  intro eq
  simp [eq] at bit

theorem checkTable (s : W) (hs : ∃ n ∈ masks, Rep (tr s) n)
    (t : W) (ht : ∃ n ∈ masks, Rep (tr t) n) (nz : tr s ∩ tr t ≠ ∅)
    (u : W) (hu : ∃ n ∈ masks, Rep (tr u) n)
    (h1 : tr s ∩ tr t ⊆ tr u) (h2 : tr s ∩ tr u ⊆ tr t) (h3 : tr t ∩ tr u ⊆ tr s)
    (v : W) (hv : ∃ n ∈ masks, Rep (tr v) n)
    (dis : (tr s ∩ tr t) ∩ tr v = ∅)
    (x : tr s ∩ tr v ≠ ∅) (y : tr t ∩ tr v ≠ ∅) (z : tr u ∩ tr v ≠ ∅) : False := by
  obtain ⟨a,ma,ra⟩ := hs
  obtain ⟨b,mb,rb⟩ := ht
  obtain ⟨c,mc,rc⟩ := hu
  obtain ⟨r,mr,rr⟩ := hv
  have e1 : tr s ∩ tr t = tr s ∩ tr u := by
    apply Finset.Subset.antisymm
    · exact fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,h1 h⟩
    · exact fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,h2 h⟩
  have e2 : tr s ∩ tr t = tr t ∩ tr u := by
    apply Finset.Subset.antisymm
    · exact fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).2,h1 h⟩
    · exact fun _ h => Finset.mem_inter.mpr ⟨h3 h,(Finset.mem_inter.mp h).1⟩
  refine maskCheck a ma b mb (pairNZ ra rb nz) c mc ?_ ?_ r mr ?_
    (pairNZ ra rr x) (pairNZ rb rr y) (pairNZ rc rr z)
  · apply (ra.inter rb).unique; rw [e1]; exact ra.inter rc
  · apply (ra.inter rb).unique; rw [e2]; exact rb.inter rc
  · apply ((ra.inter rb).inter rr).unique; rw [dis]; exact zeroRep

theorem convexRegion (a : W) (ha : a ≠ {0}) : Convex ℝ (region U a) := by
  intro x hx y hy p q hp hq hpq j hj
  have aux (k) (hk : k ∈ a) (hn : k ≠ 0) :=
    cv k hn (hx k hk) (hy k hk) hp hq hpq
  by_cases e : j = 0
  · subst j
    obtain ⟨w,hw,h⟩ := word (p • x + q • y)
    apply (h 0).mpr
    apply apex w hw
    intro ew
    apply ha
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hj)
    intro k hk
    by_cases ek : k = 0
    · simp [ek]
    have := (h k).mp (aux k hk ek)
    simp [ew] at this
  exact aux j hj e

theorem reg (a : W) {w : W} (hw : w ∈ code) {x : E}
    (h : ∀ j, x ∈ U j ↔ j ∈ w) : w ∈ tr a ↔ x ∈ region U a := by
  rw [tr, Finset.mem_filter]
  exact ⟨fun g j hj => (h j).mpr (g.2 hj), fun g => ⟨hw,fun j hj => (h j).mp (g j hj)⟩⟩

theorem hit {a b : W} {x : E} (hx : x ∈ region U a ∩ region U b) :
    tr a ∩ tr b ≠ ∅ := by
  obtain ⟨w,hw,h⟩ := word x
  exact Finset.Nonempty.ne_empty ⟨w,Finset.mem_inter.mpr
    ⟨(reg a hw h).mpr hx.1,(reg b hw h).mpr hx.2⟩⟩

theorem transfer {a b c : W} (hs : region U a ∩ region U b ⊆ region U c) :
    tr a ∩ tr b ⊆ tr c := by
  intro w hw
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hw
  have hm : w ∈ code := (Finset.mem_filter.mp ha).1
  obtain ⟨x,h⟩ := (realizes.2 w).mp hm
  exact (reg c hm h).mpr (hs ⟨(reg a hm h).mp ha,(reg b hm h).mp hb⟩)

theorem noWheel : ∀ a b c t, ¬ IsWheel code a b c t := by
  intro a b c t wheel
  obtain ⟨⟨ab,ac,bc,z,hz⟩,dis,ramp⟩ := wheel 4 U realizes
  have avoid (x : E) (hx : x ∈ region U a ∩ region U b ∩ region U c)
      (ht : x ∈ region U t) : False := by
    have h : x ∈ region U a ∩ region U b ∩ region U c ∩ region U t := ⟨hx,ht⟩
    rw [dis] at h
    exact h
  have nt : ¬ t ⊆ {0} := by
    intro ht
    obtain ⟨w,hw,h⟩ := word z
    by_cases ew : w = ∅
    · obtain ⟨x,hx⟩ := (realizes.2 {0,1}).mp (by change _ ∈ codeFinset; decide)
      have lift (s : W) (hs : z ∈ region U s) : x ∈ region U s := by
        intro j hj
        have := (h j).mp (hs j hj)
        simp [ew] at this
      exact avoid x ⟨⟨lift a hz.1.1,lift b hz.1.2⟩,lift c hz.2⟩
        (fun j hj => (hx j).mpr (by rw [Finset.mem_singleton.mp (ht hj)]; simp))
    exact avoid z hz (fun j hj => (h j).mpr (by
      rw [Finset.mem_singleton.mp (ht hj)]; exact apex w hw ew))
  have ct := convexRegion t (fun e => nt e.subset)
  have both (s : W) : Convex ℝ (region U s ∩ region U t) := by
    rw [show region U s ∩ region U t = region U (s ∪ t) by
      ext x; simp [region, or_imp, forall_and]]
    exact convexRegion _ fun e => nt ((Finset.subset_union_right).trans e.subset)
  obtain ⟨x,hx,y,hy,m,_,hm⟩ := ramp ct (both a) (both b) (both c)
  have firstMem {s r : W} {p : E} (h : p ∈ region U s ∩ region U r) : ∃ n ∈ masks, Rep (tr s) n :=
    listed s fun e => hit h (by simp [e])
  refine checkTable _ (firstMem hx) _ (firstMem hm) (hit hz.1) _ (firstMem hy)
    (transfer (by rw [ab]; exact fun _ h => h.2))
    (transfer (by rw [ac]; exact fun _ h => h.1.2))
    (transfer (by rw [bc]; exact fun _ h => h.1.1))
    _ (firstMem (s := t) (r := a) (p := x) ⟨hx.2,hx.1⟩) ?_ (hit hx) (hit hm) (hit hy)
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hab,ht⟩ := Finset.mem_inter.mp hw
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hab
  have hc : w ∈ code := (Finset.mem_filter.mp ha).1
  obtain ⟨p,h⟩ := (realizes.2 w).mp hc
  apply avoid p _ ((reg t hc h).mp ht)
  rw [← ab]
  exact ⟨(reg a hc h).mp ha,(reg b hc h).mp hb⟩

abbrev P := Fin 7 → ℝ
def cell (s c : W) : Set P := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧
    ∀ j, x j ≠ 0 → j ∈ c ∧ j ∉ s}
theorem cellConvex (s c : W) : Convex ℝ (cell s c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro j hj
    by_cases e : x j = 0
    · exact hy.2.2 j (fun h => hj (by simp [e,h]))
    exact hx.2.2 j e

theorem inLink {s c : W} {x : P} (hc : c ∈ code) (hs : s ⊆ c)
    (hx : x ∈ cell s c) : x ∈ Link code s :=
  ⟨hx.1,hx.2.1,c,hc,hs,hx.2.2⟩
def vertex (w : Fin 7) : P := fun j => if j = w then 1 else 0
theorem vertexCell {s c : W} {w : Fin 7} (hw : w ∈ c) (hn : w ∉ s) :
    vertex w ∈ cell s c := by
  refine ⟨fun j => by simp [vertex]; split <;> norm_num, by simp [vertex], ?_⟩
  intro j hj
  have e : j = w := by by_contra h; simp [vertex,h] at hj
  exact e.symm ▸ And.intro hw hn

theorem commonContract {s : W} (face : ∃ c ∈ code, s ⊆ c)
    (w : Fin 7) (hn : w ∉ s) (hw : ∀ c ∈ code, s ⊆ c → w ∈ c) :
    ContractibleSpace (Link code s) := by
  have star : StarConvex ℝ (vertex w) (Link code s) := by
    rintro x ⟨hx,h1,c,hc,hs,hj⟩ a b ha hb hab
    exact inLink hc hs (cellConvex s c (vertexCell (hw c hc hs) hn)
      (show x ∈ cell s c from ⟨hx,h1,hj⟩) ha hb hab)
  obtain ⟨c,hc,hs⟩ := face
  exact star.contractibleSpace ⟨_,inLink hc hs (vertexCell (hw c hc hs) hn)⟩

theorem commonVertex (s : W) (face : ∃ c ∈ code, s ⊆ c) (miss : s ∉ code)
    (ne : s ≠ {0}) : ∃ w : Fin 7, w ∉ s ∧ ∀ c ∈ codeFinset, s ⊆ c → w ∈ c := by
  have table : ∀ d ∈ codeFinset, ∀ t ∈ d.powerset, t ∉ codeFinset → t ≠ {0} →
      ∃ w : Fin 7, w ∉ t ∧ ∀ c ∈ codeFinset, t ⊆ c → w ∈ c := by decide +kernel
  obtain ⟨d,hd,hs⟩ := face
  exact table d hd s (Finset.mem_powerset.mpr hs) miss ne

abbrev A := Link code {0}
def slide (x : P) : P := fun j =>
  if j = 1 then x 1 + x 3 + x 4 else if j = 2 then x 2 + x 5 + x 6 else 0

theorem slideCell (x : A) {c : W} (hc : c ∈ code)
    (supp : ∀ j, x.val j ≠ 0 → j ∈ c ∧ j ∉ ({0} : W)) :
    slide x.val ∈ cell {0} c := by
  have rule : ∀ d ∈ codeFinset,
      ((1 ∈ d ∨ 3 ∈ d ∨ 4 ∈ d) → 1 ∈ d) ∧
      ((2 ∈ d ∨ 5 ∈ d ∨ 6 ∈ d) → 2 ∈ d) := by decide +kernel
  have zero (j) (h : j ∉ c) : x.val j = 0 := by
    by_contra e
    exact h (supp j e).1
  have h0 : x.val 0 = 0 := by
    by_contra e
    obtain ⟨_,_,_,h⟩ := x.property.2.2
    exact (h 0 e).2 (by simp)
  have nn := x.property.1
  refine ⟨?_,?_,?_⟩
  · intro j
    unfold slide
    split_ifs <;> repeat' first | apply add_nonneg | exact nn _ | exact le_rfl
  · have eq := x.property.2.1
    have expand (y : P) : ∑ j, y j = y 0 + (y 1 + (y 2 + (y 3 + (y 4 + (y 5 + y 6))))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    rw [expand] at eq ⊢
    change (0 : ℝ) + ((x.val 1 + x.val 3 + x.val 4) +
      ((x.val 2 + x.val 5 + x.val 6) + (0 + (0 + (0 + 0))))) = 1
    linarith only [eq,h0]
  · intro j hj
    unfold slide at hj
    split_ifs at hj with e f
    · subst j
      refine ⟨(rule c hc).1 ?_, by decide⟩
      by_contra! h
      simp [zero 1 h.1, zero 3 h.2.1, zero 4 h.2.2] at hj
    · subst j
      refine ⟨(rule c hc).2 ?_, by decide⟩
      by_contra! h
      simp [zero 2 h.1, zero 5 h.2.1, zero 6 h.2.2] at hj
    exact (hj rfl).elim

theorem sharedCell (x : A) : ∃ c ∈ code, ({0} : W) ⊆ c ∧
    x.val ∈ cell {0} c ∧ slide x.val ∈ cell {0} c := by
  obtain ⟨c,hc,hs,hj⟩ := x.property.2.2
  exact ⟨c,hc,hs,⟨x.property.1,x.property.2.1,hj⟩,slideCell x hc hj⟩

def R : ContinuousMap A A where
  toFun x := ⟨slide x.val, by
    obtain ⟨c,hc,hs,_,h⟩ := sharedCell x
    exact inLink hc hs h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    simp only [slide]
    have ev (i : Fin 7) : Continuous (fun x : A => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    split_ifs
    · exact ((ev 1).add (ev 3)).add (ev 4)
    · exact ((ev 2).add (ev 5)).add (ev 6)
    · exact continuous_const

theorem straight (f g : ContinuousMap A A)
    (h : ∀ x, ∃ c ∈ code, ({0} : W) ⊆ c ∧ (f x).val ∈ cell {0} c ∧
      (g x).val ∈ cell {0} c) : f.Homotopic g := by
  refine ⟨⟨⟨fun p => ⟨p.1.1 • (g p.2).val + (1 - p.1.1) • (f p.2).val, ?_⟩,
    ?_⟩, fun x => by simp, fun x => by simp⟩⟩
  · obtain ⟨c,hc,hs,hf,hg⟩ := h p.2
    exact inLink hc hs (cellConvex _ _ hg hf p.1.2.1 (sub_nonneg.mpr p.1.2.2)
      (add_sub_cancel _ _))
  · fun_prop

theorem apexContract : ContractibleSpace A := by
  have hc : ({0,1,2} : W) ∈ code := by change _ ∈ codeFinset; decide
  have hs : ({0} : W) ⊆ {0,1,2} := by decide
  have hv : vertex 1 ∈ cell {0} {0,1,2} := vertexCell (by decide) (by decide)
  let u : A := ⟨vertex 1,inLink hc hs hv⟩
  apply (contractible_iff_id_nullhomotopic A).mpr
  refine ⟨u,(straight (ContinuousMap.id A) R sharedCell).trans ?_⟩
  apply straight
  intro x
  obtain ⟨_,_,_,_,hr⟩ := sharedCell x
  refine ⟨{0,1,2},hc,hs,⟨hr.1,hr.2.1,?_⟩,hv⟩
  intro j hj
  change slide x.val j ≠ 0 at hj
  unfold slide at hj
  split_ifs at hj with e f
  · subst j; decide
  · subst j; decide
  exact (hj rfl).elim

theorem «local» : NoLocalObstruction code := by
  intro s _ face hn
  by_contra miss
  apply hn
  by_cases e : s = {0}
  · subst s; exact apexContract
  obtain ⟨w,hw,h⟩ := commonVertex s face miss e
  exact commonContract face w hw h

open Filter Topology

theorem absorption_segment
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V M : Set F}
    (hUo : IsOpen U) (hVo : IsOpen V) (hMo : IsOpen M)
    (hUc : Convex ℝ U) (hVc : Convex ℝ V) (hMc : Convex ℝ M)
    (agree : U ∩ M = V ∩ M)
    (hG : (U ∩ V ∩ M).Nonempty)
    {a b z : F} (ha : a ∈ U) (hb : b ∈ V)
    (hzM : z ∈ M) (hzseg : z ∈ segment ℝ a b) :
    z ∈ U ∩ V := by
  have back {x : F} (hv : x ∈ V) (hm : x ∈ M) : x ∈ U :=
    (show x ∈ U ∩ M from agree.symm ▸ (show x ∈ V ∩ M from ⟨hv,hm⟩)).1
  by_cases hz : z ∈ V
  · exact ⟨back hz hzM,hz⟩
  obtain ⟨s,⟨hsu,hsv⟩,hsm⟩ := hG
  -- A connected segment leaving V meets its boundary.
  have boundary : ∃ g ∈ segment ℝ s z, g ∈ closure V ∧ g ∉ V := by
    by_contra! hn
    have cover : segment ℝ s z ⊆ V ∪ (closure V)ᶜ := by
      intro x hx
      by_cases h : x ∈ closure V
      · exact Or.inl (hn x hx h)
      exact Or.inr h
    obtain ⟨x,_,hv,hout⟩ := (convex_segment (𝕜 := ℝ) s z).isPreconnected
      V (closure V)ᶜ hVo isClosed_closure.isOpen_compl cover
      ⟨s,left_mem_segment ℝ s z,hsv⟩
      ⟨z,right_mem_segment ℝ s z,fun h => hz (hn z (right_mem_segment ℝ s z) h)⟩
    exact hout (subset_closure hv)
  obtain ⟨g,hg,hcl,hout⟩ := boundary
  have gm := hMc.segment_subset hsm hzM hg
  have gu : g ∉ U := by
    intro h
    have h' : g ∈ U ∩ M := ⟨h,gm⟩
    rw [agree] at h'
    exact hout h'.1
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hUc hUo gu
  -- A short step from g towards b stays in M and enters V.
  have cont : Continuous (fun t : ℝ => g + t • (b - g)) := by fun_prop
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), g + t • (b - g) ∈ M :=
    (show Tendsto (fun t : ℝ => g + t • (b - g)) (𝓝[>] 0) (𝓝 g) by
      simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (hMo.eventually_mem gm)
  obtain ⟨t,htM,ht⟩ := (near.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 1
    from Ioc_mem_nhdsGT zero_lt_one)).exists
  have hv := hVc.add_smul_sub_mem_interior' hcl (show b ∈ interior V by
    rwa [hVo.interior_eq]) ht
  rw [hVo.interior_eq] at hv
  have step := hf _ (back hv htM)
  rw [map_add, map_smul, map_sub, smul_eq_mul] at step
  have fb : f g < f b := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr h)]
  have half : Convex ℝ {x : F | f g < f x} :=
    convex_halfSpace_gt f.toLinearMap.isLinear (f g)
  have fz := half.segment_subset (show a ∈ {x : F | f g < f x} from hf a ha)
    (show b ∈ {x : F | f g < f x} from fb) hzseg
  exact (lt_irrefl (f g) (half.segment_subset (show s ∈ {x : F | f g < f x}
    from hf s hsu) fz hg)).elim

section Transfer
variable {d : ℕ} {V : Fin 7 → Set (EuclideanSpace ℝ (Fin d))}

theorem atom (hR : Realizes code V) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ w ∈ codeFinset, ∀ j, x ∈ V j ↔ j ∈ w := by
  classical
  let w : W := Finset.univ.filter fun j => x ∈ V j
  have h : ∀ j, x ∈ V j ↔ j ∈ w := by simp [w]
  exact ⟨w,(hR.2 w).mpr ⟨x,h⟩,h⟩

theorem region_iff {x : EuclideanSpace ℝ (Fin d)} {w : W}
    (h : ∀ j, x ∈ V j ↔ j ∈ w) (s : W) : x ∈ region V s ↔ s ⊆ w :=
  ⟨fun g j hj => (h j).mp (g j hj),fun g j hj => (h j).mpr (g hj)⟩

theorem region_subset_union_of_forall (hR : Realizes code V) {s t u : W}
    (h : ∀ w ∈ codeFinset, s ⊆ w → t ⊆ w ∨ u ⊆ w) :
    region V s ⊆ region V t ∪ region V u := by
  intro x hx
  obtain ⟨w,hw,e⟩ := atom hR x
  exact (h w hw ((region_iff e s).mp hx)).imp (region_iff e t).mpr (region_iff e u).mpr

theorem region_nonempty_of_trunk (hR : Realizes code V) {s : W}
    (h : ∃ w ∈ codeFinset, s ⊆ w) : (region V s).Nonempty := by
  obtain ⟨w,hw,hs⟩ := h
  obtain ⟨x,e⟩ := (hR.2 w).mp hw
  exact ⟨x,(region_iff e s).mpr hs⟩

theorem region_empty_of_no_trunk (hR : Realizes code V) {s : W}
    (h : ∀ w ∈ codeFinset, ¬ s ⊆ w) : region V s = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨w,hw,e⟩ := atom hR x
  exact h w hw ((region_iff e s).mp hx)

theorem pair_region (V : Fin 7 → Set (EuclideanSpace ℝ (Fin d))) (i j : Fin 7) :
    region V {i,j} = V i ∩ V j := by
  ext x
  simp [region]

theorem not_convex : ¬ IsConvexCode code := by
  rintro ⟨n,F,hR,hC⟩
  have pair (i j : Fin 7) (h : ∃ w ∈ codeFinset, ({i,j} : W) ⊆ w) :
      (F i ∩ F j).Nonempty := pair_region F i j ▸ region_nonempty_of_trunk hR h
  have cert : ∀ w ∈ codeFinset,
      (3 ∈ w → 1 ∈ w) ∧ (4 ∈ w → 1 ∈ w) ∧
      (5 ∈ w → 2 ∈ w) ∧ (6 ∈ w → 2 ∈ w) ∧
      (3 ∈ w ∧ 2 ∈ w ↔ 3 ∈ w ∧ 5 ∈ w) ∧
      (5 ∈ w ∧ 1 ∈ w ↔ 3 ∈ w ∧ 5 ∈ w) ∧
      (4 ∈ w ∧ 2 ∈ w ↔ 4 ∈ w ∧ 6 ∈ w) ∧
      (6 ∈ w ∧ 1 ∈ w ↔ 4 ∈ w ∧ 6 ∈ w) ∧
      (3 ∈ w → 0 ∈ w) ∧ (5 ∈ w → 0 ∈ w) := by decide +kernel
  have sets (x : EuclideanSpace ℝ (Fin n)) :
      (x ∈ F 3 → x ∈ F 1) ∧ (x ∈ F 4 → x ∈ F 1) ∧
      (x ∈ F 5 → x ∈ F 2) ∧ (x ∈ F 6 → x ∈ F 2) ∧
      (x ∈ F 3 ∧ x ∈ F 2 ↔ x ∈ F 3 ∧ x ∈ F 5) ∧
      (x ∈ F 5 ∧ x ∈ F 1 ↔ x ∈ F 3 ∧ x ∈ F 5) ∧
      (x ∈ F 4 ∧ x ∈ F 2 ↔ x ∈ F 4 ∧ x ∈ F 6) ∧
      (x ∈ F 6 ∧ x ∈ F 1 ↔ x ∈ F 4 ∧ x ∈ F 6) ∧
      (x ∈ F 3 → x ∈ F 0) ∧ (x ∈ F 5 → x ∈ F 0) := by
    obtain ⟨w,hw,e⟩ := atom hR x
    simp only [e]
    exact cert w hw
  have cover : F 0 ⊆ F 2 ∪ F 1 := by
    have h := region_subset_union_of_forall hR (s := {0}) (t := {2}) (u := {1})
      (by decide +kernel)
    simpa [region] using h
  have dis : F 3 ∩ F 6 = ∅ := by
    rw [← pair_region]
    exact region_empty_of_no_trunk hR (by decide +kernel)
  obtain ⟨p,hp,hp'⟩ := pair 3 4 (by decide +kernel)
  obtain ⟨q,hq,hq'⟩ := pair 5 6 (by decide +kernel)
  obtain ⟨pu,_,_,_,_,_,_,_,pi0,_⟩ := sets p
  obtain ⟨_,_,qv,_,_,_,_,_,_,qi0⟩ := sets q
  obtain ⟨z,hz,hM⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected
    (F 2) (F 1) (hR.1 2) (hR.1 1)
    (((hC 0).segment_subset (pi0 hp) (qi0 hq)).trans cover)
    ⟨q,right_mem_segment ℝ p q,qv hq⟩ ⟨p,left_mem_segment ℝ p q,pu hp⟩
  let M := F 2 ∩ F 1
  have eq : F 3 ∩ M = F 5 ∩ M := by
    ext x
    obtain ⟨_,_,_,_,l,r,_⟩ := sets x
    exact ⟨fun h => ⟨(l.mp ⟨h.1,h.2.1⟩).2,h.2⟩,
      fun h => ⟨(r.mp ⟨h.1,h.2.2⟩).1,h.2⟩⟩
  have eq' : F 4 ∩ M = F 6 ∩ M := by
    ext x
    obtain ⟨_,_,_,_,_,_,l,r,_⟩ := sets x
    exact ⟨fun h => ⟨(l.mp ⟨h.1,h.2.1⟩).2,h.2⟩,
      fun h => ⟨(r.mp ⟨h.1,h.2.2⟩).1,h.2⟩⟩
  have g : (F 3 ∩ F 5 ∩ M).Nonempty := by
    obtain ⟨x,h,k⟩ := pair 3 5 (by decide +kernel)
    exact ⟨x,⟨h,k⟩,(sets x).2.2.1 k,(sets x).1 h⟩
  have g' : (F 4 ∩ F 6 ∩ M).Nonempty := by
    obtain ⟨x,h,k⟩ := pair 4 6 (by decide +kernel)
    exact ⟨x,⟨h,k⟩,(sets x).2.2.2.1 k,(sets x).2.1 h⟩
  have mo : IsOpen M := (hR.1 2).inter (hR.1 1)
  have mc : Convex ℝ M := (hC 2).inter (hC 1)
  have h := absorption_segment (hR.1 3) (hR.1 5) mo (hC 3) (hC 5) mc eq g hp hq hM hz
  have k := absorption_segment (hR.1 4) (hR.1 6) mo (hC 4) (hC 6) mc eq' g' hp' hq' hM hz
  have impossible : z ∈ F 3 ∩ F 6 := ⟨h.1,k.2⟩
  rw [dis] at impossible
  exact impossible
end Transfer
end
end Candidate


theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_four_maximal_codewords_convex.main) := by
  intro h
  exact Candidate.not_convex (h 7 Candidate.code Candidate.empty_mem Candidate.facets
    Candidate.«local» Candidate.noWheel)

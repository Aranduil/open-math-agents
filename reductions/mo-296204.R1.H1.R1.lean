import OMAReductions.R_mo_296204_R1

-- Reduction mo-296204.R1.H1.R1 of step mo-296204.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_296204_R1_H1_R1

/-!
Finite tests for positive recognition

For each input form the open set U cut out by the strict signs below.
Its closure recovers the even-odd region, including for crossed walks
and horizontal edges. A test consists of finitely many points. Give
each point a pair of coefficients for an inverse rigid motion. Its own
row must send it into U, and all other rows doing so must agree with
its own. There is no condition at any untested point.

A failure is robust if moving the test points independently within some
positive tolerance always gives a failure. The two estimates concern
different parameters of finite incidence problems.

* Bound the number of points needed for a robust failure, allowing
  arbitrary real coordinates and no prescribed tolerance.
* Given a bound on that number, bound the codes needed to find some
  failing rational test. Fixed-size tests use finite real polynomial
  comparisons. A possible approach is effective elimination of real
  quantifiers and a rational search inside the open set of failures.

The proof below derives the algorithm from those estimates. Compactness
recovers a tiling even from unrelated successful tests at perturbed points.
In the other direction a common translation puts finitely many samples
in open cells. The finitely many winning inverse motions can then be
chosen rational while preserving every required incidence. We prove
primitive recursiveness of the checks and search for a passing table.
No periodicity or uniform choice of bounds across arities is assumed.
-/

open OMA.S_mo_296204 Set Filter Topology

/-- Bound the least size of a robustly failing test for each integer input. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ f : (Fin n → ℕ × ℕ) → ℕ, Computable f ∧ ∀ v : Fin n → ℕ × ℕ,
  let U :=
    let X (i : Fin n) : ℝ := (v i).1
    let Y (i : Fin n) : ℝ := (v i).2
    let D (z : ℂ) (i : Fin n) :=
      let j := finRotate n i
      z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
    {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
      Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  let fits (k : ℕ) (q : Fin k → ℂ) :=
    ∃ r : Fin k → ℂ × ℂ, ∀ i, ‖(r i).1‖ = 1 ∧
      (r i).1 * q i + (r i).2 ∈ U ∧
      ∀ j, (r j).1 * q i + (r j).2 ∈ U → r j = r i
  let bad (k : ℕ) := ∃ (x : Fin k → ℂ) (ε : ℝ), 0 < ε ∧
    ∀ q : Fin k → ℂ, (∀ i, dist (q i) (x i) < ε) → ¬fits k q
  (∃ k, bad k) → ∃ m ≤ f v, bad m

/-- At a given size bound localize a failing test to a computable rational prefix. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ g : (Fin n → ℕ × ℕ) × ℕ → ℕ, Computable g ∧
  ∀ (v : Fin n → ℕ × ℕ) (b : ℕ),
  let U :=
    let X (i : Fin n) : ℝ := (v i).1
    let Y (i : Fin n) : ℝ := (v i).2
    let D (z : ℂ) (i : Fin n) :=
      let j := finRotate n i
      z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
    {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
      Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  let fits (k : ℕ) (q : Fin k → ℂ) :=
    ∃ r : Fin k → ℂ × ℂ, ∀ i, ‖(r i).1‖ = 1 ∧
      (r i).1 * q i + (r i).2 ∈ U ∧
      ∀ j, (r j).1 * q i + (r j).2 ∈ U → r j = r i
  let bad (k : ℕ) := ∃ (x : Fin k → ℂ) (ε : ℝ), 0 < ε ∧
    ∀ q : Fin k → ℂ, (∀ i, dist (q i) (x i) < ε) → ¬fits k q
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  let sample (i : ℕ) := Q ((Encodable.decode i).getD 0)
  (∃ m ≤ b, bad m) → ∃ (k : ℕ) (a : Fin k → ℕ),
    k ≤ b ∧ (∀ i, a i < g (v,b)) ∧ ¬fits k (sample ∘ a)

/-! Slices of a cyclic walk -/

variable {n : ℕ}

lemma along_segment {a b w : ℂ} (hab : b.im ≠ a.im) (hw : w ∈ segment ℝ a b) :
    w.re - a.re - (b.re-a.re)/(b.im-a.im)*(w.im-a.im) = 0 := by
  obtain ⟨u,v,_,_,heq,rfl⟩ := hw
  rw [show u = 1-v by linarith]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hab]
  ring

lemma edge_eq (p : Polygon ℂ n) (i : Fin n) :
    p.edgeSet ℝ i = segment ℝ (p i) (p (finRotate n i)) := by
  rw [Polygon.edgeSet,affineSegment_eq_segment]

lemma slice {a b z : ℂ} (hz : min a.im b.im ≤ z.im) (hz' : z.im ≤ max a.im b.im) :
    ∃ w ∈ segment ℝ a b, w.im = z.im := by
  have hm : z.im ∈ segment ℝ a.im b.im := by
    rw [segment_eq_uIcc]; exact ⟨hz,hz'⟩
  obtain ⟨u,v,hu,hv,he,hs⟩ := hm
  exact ⟨u • a + v • b,⟨u,v,hu,hv,he,rfl⟩,by simpa only [Complex.add_im,Complex.smul_im] using hs⟩

lemma cross (p : Polygon ℂ n) (i : Fin n) (z : ℂ) :
    Crosses p z i ↔ (¬ (z.im < (p i).im ↔ z.im < (p (finRotate n i)).im)) ∧
      z.re - (p i).re - ((p (finRotate n i)).re-(p i).re) /
        ((p (finRotate n i)).im-(p i).im) * (z.im-(p i).im) < 0 := by
  simp only [Crosses,edge_eq]
  generalize p i = a
  generalize p (finRotate n i) = b
  have he : min a.im b.im ≤ z.im ∧ z.im < max a.im b.im ↔
      ¬ (z.im < a.im ↔ z.im < b.im) := by
    rw [min_le_iff,lt_max_iff,← not_lt,← not_lt (a := z.im) (b := b.im)]
    tauto
  rw [← and_assoc,he]
  refine and_congr_right fun hz => ?_
  have hn : b.im ≠ a.im := fun h => hz (by rw [h])
  have hh := he.mpr hz
  have hs : ∀ w ∈ segment ℝ a b, w.im = z.im →
      (z.re < w.re ↔ z.re-a.re-(b.re-a.re)/(b.im-a.im)*(z.im-a.im) < 0) := by
    intro w hw h
    have heq := along_segment hn hw
    rw [h] at heq
    constructor <;> intro <;> linarith
  constructor
  · rintro ⟨w,hw,h⟩
    exact (hs w hw h.1).mp h.2
  · intro h
    obtain ⟨w,hw,hz⟩ := slice hh.1 hh.2.le
    exact ⟨w,hw,hz,(hs w hw hz).mpr h⟩

lemma no_odd_jump (f : Fin n → Prop) :
    ¬Odd {i | ¬(f i ↔ f (finRotate n i))}.ncard := by
  classical
  let b := fun i => if f i then (1 : ℕ) else 0
  let e := finRotate n
  let j := fun i => ¬(f i ↔ f (e i))
  let a := fun i => if f i ∧ f (e i) then (1 : ℕ) else 0
  have he : (∑ i, if j i then 1 else 0) + 2*(∑ i, a i) =
      (∑ i, b i) + ∑ i, b (e i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i <;> by_cases hj : f (e i) <;> simp [a,b,j,hi,hj]
  rw [Equiv.sum_comp e b,Finset.sum_boole,Nat.cast_id] at he
  change ¬Odd {i | j i}.ncard
  rw [ncard_eq_toFinset_card,Set.Finite.toFinset_ofPred,Nat.not_odd_iff_even,Nat.even_iff]
  omega

lemma bound_region (p : Polygon ℂ n) : ∃ M : ℝ, ∀ z ∈ region p, ‖z‖ ≤ M := by
  obtain ⟨r,hr⟩ := (finite_range (fun i => ‖p i‖)).bddAbove
  have hp : ∀ i, p i ∈ Metric.closedBall (0:ℂ) r := fun i => mem_closedBall_zero_iff.mpr (hr ⟨i,rfl⟩)
  have he : ∀ i w, w ∈ p.edgeSet ℝ i → ‖w‖ ≤ r := by
    intro i w hw
    rw [edge_eq] at hw
    exact mem_closedBall_zero_iff.mp ((convex_closedBall _ _).segment_subset (hp i) (hp _) hw)
  refine ⟨r+r,?_⟩
  suffices hh : region p ⊆ Metric.closedBall 0 (r+r) from
    fun _ hz => mem_closedBall_zero_iff.mp (hh hz)
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro z ⟨_,hz⟩
  have hleft : -r ≤ z.re := by
    by_contra! hlt
    apply no_odd_jump (fun i => z.im < (p i).im)
    have hc : {i | Crosses p z i} = {i | ¬ (z.im < (p i).im ↔ z.im < (p (finRotate n i)).im)} := by
      ext i
      change Crosses p z i ↔ _
      constructor
      · intro hi
        exact ((cross p i z).mp hi).1
      · intro hi
        have hh : min (p i).im (p (finRotate n i)).im ≤ z.im ∧
            z.im < max (p i).im (p (finRotate n i)).im := by
          change ¬ (_ ↔ _) at hi
          rw [min_le_iff,lt_max_iff,← not_lt,← not_lt (a:=z.im) (b := (p (finRotate n i)).im)]
          tauto
        obtain ⟨w,hw,hwz⟩ := slice hh.1 hh.2.le
        rw [← edge_eq] at hw
        have hge := (abs_le.mp (w.abs_re_le_norm.trans (he i w hw))).1
        exact ⟨hh.1,hh.2,w,hw,hwz,hlt.trans_le hge⟩
    rwa [hc] at hz
  have hne : {i | Crosses p z i}.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,ncard_empty] at hz
    exact (by decide : ¬ Odd (0:ℕ)) hz
  obtain ⟨i,_,_,w,hw,hwz,hzw⟩ := hne
  have hre := (abs_le.mp (w.abs_re_le_norm.trans (he i w hw))).2
  have him := w.abs_im_le_norm.trans (he i w hw)
  rw [hwz] at him
  exact mem_closedBall_zero_iff.mpr
    (z.norm_le_abs_re_add_abs_im.trans (add_le_add (abs_le.mpr ⟨hleft,hzw.le.trans hre⟩) him))

lemma tiling_noncollinear {p : Polygon ℂ n} (ht : TilesPlane (region p)) :
    ¬ Collinear ℝ (range p.vertices) := by
  intro h
  obtain ⟨a,d,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  have hl (i : Fin n) : ∃ r : ℝ, p i = r • d + a := h _ (mem_range_self i)
  have hs (i : Fin n) (w : ℂ) (hw : w ∈ p.edgeSet ℝ i) : ∃ r : ℝ, w = r • d + a := by
    obtain ⟨r,hr⟩ := hl i
    obtain ⟨s,hs⟩ := hl (finRotate n i)
    rw [edge_eq,hr,hs] at hw
    obtain ⟨u,v,_,_,he,rfl⟩ := hw
    refine ⟨u*r+v*s,?_⟩
    rw [smul_add,smul_add,add_smul,mul_smul,mul_smul]
    have he' : u • a + v • a = a := by rw [← add_smul,he,one_smul]
    calc
      _ = u • r • d + v • s • d + (u • a + v • a) := by abel
      _ = _ := by rw [he']
  obtain ⟨T,hT,_⟩ := ht
  obtain ⟨_,_,x,hx,_⟩ := mem_iUnion₂.mp (show (0:ℂ) ∈ ⋃ g ∈ T, place (region p) g by rw [hT]; trivial)
  obtain ⟨z,_,hz⟩ := (show {z | z ∉ p.boundary ℝ ∧ Odd {i | Crosses p z i}.ncard}.Nonempty from
    (show (region p).Nonempty from ⟨x,hx⟩).of_closure)
  have hne : {i | Crosses p z i}.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,ncard_empty] at hz
    exact (by decide : ¬ Odd (0:ℕ)) hz
  obtain ⟨i,hi⟩ := hne

  have hd : d.im ≠ 0 := by
    intro hd
    have he (j : Fin n) : (p j).im = a.im := by
      obtain ⟨r,hr⟩ := hl j
      rw [hr,Complex.add_im,Complex.smul_im,hd,smul_zero,zero_add]
    exact ((cross p i z).mp hi).1 (by rw [he,he])
  obtain ⟨_,_,w,hw,hwz,hzw⟩ := hi
  obtain ⟨r,hr⟩ := hs i w hw
  have he : {j | Crosses p z j} = {j | ¬(z.im < (p j).im ↔ z.im < (p (finRotate n j)).im)} := by
    ext j
    change Crosses p z j ↔ ¬ (_ ↔ _)
    refine ⟨fun h => ((cross p j z).mp h).1,fun hh => ?_⟩
    have hle : min (p j).im (p (finRotate n j)).im ≤ z.im ∧
        z.im < max (p j).im (p (finRotate n j)).im := by
      rw [min_le_iff,lt_max_iff,← not_lt,← not_lt (a:=z.im) (b := (p (finRotate n j)).im)]
      tauto
    obtain ⟨y,hy,hyz⟩ := slice hle.1 hle.2.le
    rw [← edge_eq] at hy
    obtain ⟨s,hs⟩ := hs j y hy
    have he' : y.im = w.im := hyz.trans hwz.symm
    rw [hr,hs,Complex.add_im,Complex.add_im,Complex.smul_im,Complex.smul_im,smul_eq_mul,
      smul_eq_mul] at he'
    have hsr := mul_right_cancel₀ hd (add_right_cancel he')
    rw [hsr,← hr] at hs
    exact ⟨hle.1,hle.2,w,hs ▸ hy,hwz,hzw⟩
  apply no_odd_jump (fun i => z.im < (p i).im)
  rwa [he] at hz

/-! Recovering the closure from strict comparisons -/

lemma usual_sign {X : Type} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : X} (hn : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ (f y < 0 ↔ f x < 0) := by
  rcases hn.lt_or_gt with h|h
  · filter_upwards [(isOpen_lt hf (continuous_const (y := 0))).mem_nhds h]
      with _ hy using ⟨ne_of_lt hy,iff_of_true hy h⟩
  · filter_upwards [(isOpen_lt (continuous_const (y := 0)) hf).mem_nhds h]
      with _ hy using ⟨ne_of_gt hy,iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge h.le)⟩

lemma one_sided_sign (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t*a ≠ 0 ∧ (x+t*a < 0 ↔ x < 0) := by
  by_cases h : x = 0
  · have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hp] with t ht
    have hh := mul_pos ht ha
    simp [h,hh.ne',not_lt_of_ge hh.le]
  have ct : Tendsto (fun t : ℝ => x+t*a) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x+t*a) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ct.eventually (usual_sign continuous_id h)

lemma describe_region (p : Polygon ℂ n) :
  let X (i : Fin n) := (p i).re
  let Y (i : Fin n) := (p i).im
  let D (z : ℂ) (i : Fin n) :=
    let j := finRotate n i
    z.re - X i - (X j-X i)/(Y j-Y i)*(z.im-Y i)
  let U := {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
    Odd {i | (¬(z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  IsOpen U ∧ region p = closure U := by
  intro X Y D U
  let b (z : ℂ) := {i | (¬(z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}
  have bc (z : ℂ) : {i | Crosses p z i} = b z := Set.ext fun i => cross p i z
  have transfer (w z : ℂ) (hs : ∀ i, w.im ≠ Y i ∧ (w.im < Y i ↔ z.im < Y i) ∧
      D w i ≠ 0 ∧ (D w i < 0 ↔ D z i < 0)) (hz : Odd (b z).ncard) : w ∈ U := by
    have he : b w = b z := by
      ext i
      simp only [b,mem_ofPred_eq,(hs i).2.1,(hs (finRotate n i)).2.1,(hs i).2.2.2]
    exact ⟨fun i => ⟨(hs i).1,(hs i).2.2.1⟩,show Odd (b w).ncard by rwa [he]⟩
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨h₁,h₂⟩
    have he : ∀ᶠ w in 𝓝 z, ∀ i, w.im ≠ Y i ∧ (w.im < Y i ↔ z.im < Y i) ∧
        D w i ≠ 0 ∧ (D w i < 0 ↔ D z i < 0) := by
      rw [eventually_all]
      intro i
      have hc : Continuous (fun y => D y i) := by unfold D; fun_prop
      have hd : Continuous (fun y : ℂ => y.im - Y i) := by fun_prop
      filter_upwards [usual_sign hd (sub_ne_zero.mpr (h₁ i).1),usual_sign hc (h₁ i).2]
        with w ha hb
      exact ⟨sub_ne_zero.mp ha.1,by simpa only [sub_neg] using ha.2,hb⟩
    exact he.mono fun _ hs => transfer _ _ hs h₂
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro z ⟨_,hz⟩
    rw [bc] at hz
    let L := fun i => (X (finRotate n i)-X i)/(Y (finRotate n i)-Y i)
    obtain ⟨M,hM⟩ := (finite_range L).bddAbove
    let v : ℂ := ⟨M+1,1⟩
    have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝[>] 0) (𝓝 z) := by
      simpa using ((show Continuous (fun t : ℝ => z+t • v) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, (z+t • v).im ≠ Y i ∧
        ((z+t • v).im < Y i ↔ z.im < Y i) ∧ D (z+t • v) i ≠ 0 ∧
          (D (z+t • v) i < 0 ↔ D z i < 0) := by
      rw [eventually_all]
      intro i
      have hp : 0 < M+1-L i := by linarith [show L i ≤ M from hM (mem_range_self i)]
      filter_upwards [one_sided_sign (z.im-Y i) zero_lt_one,one_sided_sign (D z i) hp]
        with t ha hb
      have hd : D (z+t • v) i = D z i + t*(M+1-L i) := by
        simp only [D,L,v,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
        ring
      rw [hd]
      have hy : (z+t • v).im - Y i = z.im-Y i+t*1 := by
        simp only [v,Complex.add_im,Complex.smul_im,smul_eq_mul]; ring
      exact ⟨sub_ne_zero.mp (hy.symm ▸ ha.1),by rw [← sub_neg,hy,ha.2,sub_neg],hb⟩
    exact isClosed_closure.mem_of_tendsto ht (he.mono fun t h => subset_closure (transfer _ z h hz))
  · apply closure_mono
    rintro z ⟨h₁,h₂⟩
    refine ⟨?_,by rw [bc]; exact h₂⟩
    intro he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    rw [edge_eq] at hi
    by_cases hh : (p (finRotate n i)).im = (p i).im
    · apply (h₁ i).1
      obtain ⟨a,b,_,_,hab,rfl⟩ := hi
      rw [Complex.add_im,Complex.smul_im,Complex.smul_im,hh,← add_smul,hab,one_smul]
    · exact (h₁ i).2 (along_segment hh hi)

/-! Local finiteness from disjoint inballs -/

lemma rigid_formula (g : Circle × ℂ) : ∃ H : ℂ ≃ₜ ℂ, ∀ z, H z = (g.1:ℂ)*z+g.2 :=
  ⟨(Homeomorph.mulLeft₀ g.1.val (Circle.coe_ne_zero _)).trans (Homeomorph.addRight g.2),
    fun _ => rfl⟩

lemma place_eq {g : Circle × ℂ} {H : ℂ ≃ₜ ℂ} (h : ∀ z, H z = (g.1:ℂ)*z+g.2) (S : Set ℂ) :
    place S g = H '' S := by
  unfold place
  rw [show (fun z => (g.1:ℂ)*z+g.2) = ⇑H from (funext h).symm]
lemma discrete_copies {I : Type} {S : Set ℂ} (G : I → Circle × ℂ)
    (hM : ∃ M : ℝ, ∀ z ∈ S, ‖z‖ ≤ M)
    (hn : (interior S).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (place S (G i))) (interior (place S (G j)))) :
    LocallyFinite (fun i => place S (G i)) := by
  choose rigid hh using rigid_formula
  have rigid_dist (g : Circle × ℂ) (x y : ℂ) : dist (rigid g x) (rigid g y) = dist x y := by
    simp only [dist_eq_norm,hh,add_sub_add_right_eq_sub,← mul_sub,norm_mul,Circle.norm_coe,one_mul]
  obtain ⟨M,hM⟩ := hM
  obtain ⟨y,hy⟩ := hn
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  intro x
  refine ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩
  obtain ⟨t,_,ht,hs⟩ := (isCompact_closedBall x (M+M+1)).finite_cover_balls hr
  have hfin : (⋃ z ∈ t, {i | z ∈ interior (place S (G i))}).Finite := by
    refine ht.biUnion fun z _ => Set.Subsingleton.finite ?_
    intro i hi j hj
    exact Classical.byContradiction (fun h => Set.disjoint_left.mp (hd i j h) hi hj)
  apply hfin.subset
  rintro i ⟨z,hz,hzx⟩
  change z ∈ place S (G i) at hz
  rw [place_eq (hh (G i))] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have hmem : rigid (G i) y ∈ Metric.closedBall x (M+M+1) := by
    apply Metric.mem_closedBall.mpr
    apply (dist_triangle _ (rigid (G i) w) _).trans
    rw [rigid_dist]
    exact add_le_add ((dist_le_norm_add_norm _ _).trans
      (add_le_add (hM y (interior_subset hy)) (hM w hw))) (Metric.mem_ball.mp hzx).le
  obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (hs hmem)
  apply mem_iUnion₂.mpr
  refine ⟨a,hat,?_⟩
  change a ∈ interior (place S (G i))
  obtain ⟨b,rfl⟩ := (rigid (G i)).surjective a
  rw [place_eq (hh (G i)),← Homeomorph.image_interior,(rigid (G i)).injective.mem_set_image]
  apply hb
  rw [Metric.mem_ball,← rigid_dist (G i),dist_comm]
  exact ha

/-! Limits of finite tests
Use one compact coordinate per sample in a dense sequence. Distinct limiting
motions cannot both contain a dense sample in their open images, since the
finite tables would eventually identify the two winners.
-/

lemma common_loc {loc : ℕ → ℂ} (hl : Dense (range loc)) {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    {x : ℂ} (hx : x ∈ interior (closure C)) (hy : x ∈ interior (closure D)) :
    ∃ i, loc i ∈ C ∧ loc i ∈ D := by
  have h₁ : x ∈ closure (interior (closure D) ∩ C) :=
    isOpen_interior.inter_closure ⟨hy,interior_subset hx⟩
  obtain ⟨y,hy',hc⟩ := closure_nonempty_iff.mp ⟨x,h₁⟩
  have h₂ : y ∈ closure (C ∩ D) := hC.inter_closure ⟨hc,interior_subset hy'⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hl.exists_mem_open (hC.inter hD) (closure_nonempty_iff.mp ⟨y,h₂⟩)
  exact ⟨i,hi⟩

lemma cluster {U : Set ℂ} (hM : ∃ M : ℝ, ∀ z ∈ closure U, ‖z‖ ≤ M)
    (loc : ℕ → ℂ) (hf : ∀ (k : ℕ) (x : Fin k → ℂ) (ε : ℝ), 0 < ε →
      ∃ (q : Fin k → ℂ) (r : Fin k → ℂ × ℂ), (∀ i, dist (q i) (x i) < ε) ∧
      ∀ i, ‖(r i).1‖ = 1 ∧ (r i).1*q i+(r i).2 ∈ U ∧
        ∀ j, (r j).1*q i+(r j).2 ∈ U → r j = r i) :
    ∃ (A : ℕ → ℂ × ℂ), (∀ i, ‖(A i).1‖ = 1) ∧
      (∀ i, (A i).1 * loc i + (A i).2 ∈ closure U) ∧
      ∀ i j l, (A i).1 * loc l + (A i).2 ∈ interior U →
        (A j).1 * loc l + (A j).2 ∈ interior U → A i = A j := by
  obtain ⟨M,hM⟩ := hM
  choose q r hq hr using fun k : ℕ => hf k (fun i => loc i) (1/((k:ℝ)+1)) (by positivity)
  let X (k i : ℕ) := if h : i < k then q k ⟨i,h⟩ else loc i
  let G (k i : ℕ) := if h : i < k then r k ⟨i,h⟩ else ((1:ℂ),(0:ℂ))
  have hx (k i : ℕ) : dist (X k i) (loc i) < 1/((k:ℝ)+1) := by
    by_cases hi : i < k
    · simpa only [X,dif_pos hi] using hq k ⟨i,hi⟩
    · simp only [X,dif_neg hi,dist_self]; positivity
  let S := fun i => Metric.sphere (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) (|M|+(1+‖loc i‖))
  have hs : IsCompact (Set.pi univ S) :=
    isCompact_univ_pi (fun _ => (isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  have he : ∀ k, G k ∈ Set.pi univ S := by
    intro k i _
    change G k i ∈ Metric.sphere (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) (|M|+(1+‖loc i‖))
    rw [mem_prod,Metric.mem_sphere,dist_zero_right,mem_closedBall_zero_iff]
    by_cases hi : i < k
    · let j : Fin k := ⟨i,hi⟩
      simp only [G,dif_pos hi]
      refine ⟨(hr k j).1,?_⟩
      have hb := hM _ (subset_closure (hr k j).2.1)
      have ht : dist (q k j) (loc i) ≤ 1 := (hq k j).le.trans
        ((div_le_iff₀ (by positivity)).mpr (by simp))
      have hy := dist_triangle (q k j) (loc i) 0
      rw [dist_zero_right,dist_zero_right] at hy
      have hn := norm_sub_le ((r k j).1*q k j+(r k j).2) ((r k j).1*q k j)
      rw [add_sub_cancel_left,norm_mul,(hr k j).1,one_mul] at hn
      exact hn.trans (add_le_add (hb.trans (le_abs_self _)) (hy.trans (add_le_add_left ht _)))
    · simp only [G,dif_neg hi,norm_one,norm_zero,true_and]; positivity
  obtain ⟨A,hA,φ,hφ,ht⟩ := hs.tendsto_subseq he
  have ha := tendsto_pi_nhds.mp ht
  have ht' (i l : ℕ) : Tendsto
      (fun s => (G (φ s) i).1 * X (φ s) l + (G (φ s) i).2)
        atTop (𝓝 ((A i).1 * loc l + (A i).2)) := by
    have hh : Tendsto (fun k => X k l) atTop (𝓝 (loc l)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun k => (hx k l).le)
    exact (((continuous_fst.tendsto _).comp (ha i)).mul (hh.comp hφ.tendsto_atTop)).add
      ((continuous_snd.tendsto _).comp (ha i))
  refine ⟨A,?_,?_,?_⟩
  · intro i
    have hu := (hA i (mem_univ i)).1
    rwa [Metric.mem_sphere,dist_zero_right] at hu
  · intro i
    apply isClosed_closure.mem_of_tendsto (ht' i i)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with s hi
    simp only [G,X,dif_pos (show i < φ s from hi)]
    exact subset_closure (hr (φ s) ⟨i,hi⟩).2.1
  · intro i j l hi hj
    apply tendsto_nhds_unique_of_eventuallyEq (ha i) (ha j)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop j),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop l),
      (ht' i l).eventually (mem_interior_iff_mem_nhds.mp hi),
      (ht' j l).eventually (mem_interior_iff_mem_nhds.mp hj)] with s h₁ h₂ h₃ h₄ h₅
    change i < φ s at h₁
    change j < φ s at h₂
    change l < φ s at h₃
    change G (φ s) i = G (φ s) j
    simp only [G,X,dif_pos h₁,dif_pos h₂,dif_pos h₃] at h₄ h₅ ⊢
    have hu := (hr (φ s) ⟨l,h₃⟩).2.2
    exact (hu ⟨i,h₁⟩ h₄).trans (hu ⟨j,h₂⟩ h₅).symm

lemma limit_tiles {U : Set ℂ} (ho : IsOpen U)
    (hM : ∃ M : ℝ, ∀ z ∈ closure U, ‖z‖ ≤ M)
    (hf : ∀ (k : ℕ) (x : Fin k → ℂ) (ε : ℝ), 0 < ε →
      ∃ (q : Fin k → ℂ) (r : Fin k → ℂ × ℂ), (∀ i, dist (q i) (x i) < ε) ∧
      ∀ i, ‖(r i).1‖ = 1 ∧ (r i).1*q i+(r i).2 ∈ U ∧
        ∀ j, (r j).1*q i+(r j).2 ∈ U → r j = r i) :
    TilesPlane (closure U) := by
  obtain ⟨loc,hl⟩ := TopologicalSpace.exists_dense_seq ℂ
  obtain ⟨A,hA,hx,hu⟩ := cluster hM loc hf
  let G : ℕ → Circle × ℂ := fun i =>
    ((⟨(A i).1,show (A i).1 ∈ Metric.sphere (0:ℂ) 1 by
      rw [Metric.mem_sphere,dist_zero_right]; exact hA i⟩ : Circle)⁻¹,-((A i).1⁻¹*(A i).2))
  have hr (i : ℕ) : ((G i).1:ℂ) = (A i).1⁻¹ := Circle.coe_inv (⟨(A i).1,by change dist _ _ = 1; rw [dist_zero_right]; exact hA i⟩ : Circle)
  choose R hR using rigid_formula
  have he (i : ℕ) (S : Set ℂ) (z : ℂ) :
      z ∈ place S (G i) ↔ (A i).1*z+(A i).2 ∈ S := by
    obtain ⟨w,rfl⟩ := (R (G i)).surjective z
    have hn : (A i).1 ≠ 0 := norm_ne_zero_iff.mp ((hA i).symm ▸ one_ne_zero)
    rw [place_eq (hR _),(R (G i)).injective.mem_set_image,hR,hr]
    simp [G,mul_add,mul_inv_cancel_left₀ hn]
  have hd : (range G).PairwiseDisjoint (fun g => interior (place (closure U) g)) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hc (l : ℕ) : place (closure U) (G l) = closure (place U (G l)) := by
      rw [place_eq (hR _),place_eq (hR _),Homeomorph.image_closure]
    have hop (l : ℕ) : IsOpen (place U (G l)) := by
      rw [place_eq (hR _)]
      exact (R (G l)).isOpenMap _ ho
    change x ∈ interior (place (closure U) (G i)) at hi
    change x ∈ interior (place (closure U) (G j)) at hj
    rw [hc] at hi hj
    obtain ⟨l,h1,h2⟩ := common_loc (loc := loc) hl (hop i) (hop j) hi hj
    have heq := hu i j l (by rw [ho.interior_eq]; exact (he i _ _).mp h1)
      (by rw [ho.interior_eq]; exact (he j _ _).mp h2)
    apply hij
    exact Prod.ext (Circle.ext (by rw [hr,hr,heq])) (by simp [G,heq])
  have hn : (interior (closure U)).Nonempty :=
    ⟨_,interior_maximal subset_closure ho (closure_nonempty_iff.mp ⟨_,hx 0⟩).choose_spec⟩
  have hlfin : LocallyFinite (fun i : range G => place (closure U) i.val) :=
    discrete_copies Subtype.val hM hn (fun i j h => hd i.property j.property
      (fun e => h (Subtype.ext e)))
  have hcl := hlfin.isClosed_iUnion (fun i => by
    rw [place_eq (hR _)]
    exact (R i.val).isClosedMap _ isClosed_closure)
  have hsub : range loc ⊆ ⋃ i : range G, place (closure U) i.val := by
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨⟨G i,mem_range_self _⟩,(he i _ _).mpr (hx i)⟩
  refine ⟨range G,eq_univ_of_forall ?_,hd⟩
  intro z
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal hsub hcl (hl z))
  exact mem_iUnion₂.mpr ⟨i.val,i.property,hi⟩

/-! Rational directions and translations -/

lemma rational_approx :
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  ∀ (r t : ℂ), ‖r‖ = 1 → ∀ P : ℂ × ℂ → Prop,
    (∀ᶠ a in 𝓝 (r,t), P a) → ∃ p q, ‖Q p‖ = 1 ∧ P (Q p,Q q) := by
  intro point
  let cp (a : ℚ × ℚ) : ℂ := ⟨a.1,a.2⟩
  let Zval (a : ℕ × ℕ) := (a.1:ℝ)-a.2

  have code_int (z : ℤ) : ∃ v : ℕ × ℕ, Zval v = z := by
    refine ⟨(z.toNat,(-z).toNat),?_⟩
    change (z.toNat:ℝ)-((-z).toNat:ℝ) = (z:ℝ)
    exact_mod_cast (show (z.toNat:ℤ)-((-z).toNat:ℤ) = z by omega)

  have code_rat (a : ℚ × ℚ) : ∃ p, point p = cp a := by
    obtain ⟨x,hx⟩ := code_int (a.1.num*a.2.den)
    obtain ⟨y,hy⟩ := code_int (a.2.num*a.1.den)
    have h1 : (0:ℝ) < (a.1.den:ℝ) := by exact_mod_cast a.1.den_pos
    have h2 : (0:ℝ) < (a.2.den:ℝ) := by exact_mod_cast a.2.den_pos
    have he : (((a.1.den*a.2.den-1:ℕ):ℝ)+1) = (a.1.den:ℝ)*a.2.den := by
      have h₀ := Nat.mul_pos a.1.den_pos a.2.den_pos
      rw [← Nat.cast_add_one,Nat.sub_add_cancel h₀,Nat.cast_mul]
    have ha (q : ℚ) : (q.num:ℝ)/q.den = q := by exact_mod_cast Rat.num_div_den q
    refine ⟨(x,y,a.1.den*a.2.den-1),?_⟩
    change (⟨Zval x / (((a.1.den*a.2.den-1:ℕ):ℝ)+1),
      Zval y / (((a.1.den*a.2.den-1:ℕ):ℝ)+1)⟩:ℂ) = _
    apply Complex.ext <;> simp only [cp,hx,hy,he,Int.cast_mul,Int.cast_natCast]
    · rw [← ha a.1]
      field_simp
    · rw [← ha a.2]
      field_simp

  have dense_rat : Dense (range cp) := by
    intro z
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn (show z.re-ε/2 < z.re+ε/2 by linarith)
    obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show z.im-ε/2 < z.im+ε/2 by linarith)
    refine ⟨cp (r,s),mem_range_self _,?_⟩
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re,Complex.sub_im,cp]
    have h₁ : |z.re-r| < ε/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have h₂ : |z.im-s| < ε/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith

  have near_point {x : ℂ} {P : ℂ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
      ∃ a, P (point a) := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := ((mem_closure_iff_frequently.mp (dense_rat x)).and_eventually h).exists
    obtain ⟨p,hp⟩ := code_rat a
    exact ⟨p,hp.symm ▸ ha⟩

  have rational_div_conj (a : ℚ × ℚ) : ∃ q : ℚ × ℚ, cp a / (starRingEnd ℂ) (cp a) = cp q := by
    let d := a.1*a.1+a.2*a.2
    refine ⟨(a.1*a.1/d + a.2*(-a.2)/d,a.2*a.1/d - a.1*(-a.2)/d),?_⟩
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,cp,d]

  have near_unit {r : ℂ} (hr : ‖r‖ = 1) {P : ℂ → Prop} (h : ∀ᶠ y in 𝓝 r, P y) :
      ∃ a, ‖point a‖ = 1 ∧ P (point a) := by
    have hex : ∃ z : ℂ, z ≠ 0 ∧ z = r * (starRingEnd ℂ) z := by
      by_cases he : r = -1
      · exact ⟨Complex.I,Complex.I_ne_zero,by simp [he]⟩
      · refine ⟨r+1,mt eq_neg_of_add_eq_zero_left he,?_⟩
        rw [map_add,map_one,mul_add,Complex.mul_conj,Complex.normSq_eq_norm_sq,hr]
        simp [add_comm]
    obtain ⟨z,hz,he⟩ := hex
    have hc : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).mpr hz
    have ht : Tendsto (fun x => x / (starRingEnd ℂ) x) (𝓝 z) (𝓝 r) := by
      have hq : z / (starRingEnd ℂ) z = r := (div_eq_iff hc).mpr he
      rw [← hq]
      exact (continuousAt_id.div (by fun_prop) hc)
    have hn : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne_fun continuous_id (continuous_const (y:=0)) |>.mem_nhds hz
    obtain ⟨w,⟨a,rfl⟩,hw,hh⟩ := ((mem_closure_iff_frequently.mp (dense_rat z)).and_eventually
      (hn.and (ht.eventually h))).exists
    obtain ⟨q,hq⟩ := rational_div_conj a
    obtain ⟨u,hu⟩ := code_rat q
    rw [← hq] at hu
    refine ⟨u,?_,by rwa [hu]⟩
    rw [hu,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hw)]

  intro r t hr P h
  rw [nhds_prod_eq] at h
  obtain ⟨a,ha,he⟩ := near_unit hr h.curry
  obtain ⟨b,hb⟩ := near_point he
  exact ⟨a,b,ha,hb⟩

/- A common translation suffices for all samples in a given test. Only
the winners at those samples need to be approximated. -/

set_option maxHeartbeats 850000 in
lemma finite_rows {U : Set ℂ} (ho : IsOpen U) (ht : TilesPlane (closure U)) (k : ℕ) :
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  let sample (i : ℕ) := Q ((Encodable.decode i).getD 0)
  let row (L : List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) (i : ℕ) := L.getD i 0
  let hit (r : ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)) (i : ℕ) := Q r.1 * sample i + Q r.2 ∈ U
  ∃ L, ∀ i < k, ‖Q (row L i).1‖ = 1 ∧ hit (row L i) i ∧
    ∀ j < k, hit (row L j) i → row L j = row L i := by
  intro Q sample row hit
  obtain ⟨T,hT,hd⟩ := ht
  choose R hR using rigid_formula
  have hop (g : Circle × ℂ) : IsOpen (place U g) := by
    rw [place_eq (hR g)]
    exact (R g).isOpenMap _ ho
  have hc (g : Circle × ℂ) : place (closure U) g = closure (place U g) := by
    rw [place_eq (hR g),place_eq (hR g),Homeomorph.image_closure]
  have hu (g : Circle × ℂ) : place U g ⊆ interior (place (closure U) g) := by
    rw [hc]
    exact interior_maximal subset_closure (hop g)
  let D := ⋃ g ∈ T, place U g
  have hdense : Dense D := by
    intro z
    obtain ⟨g,hg,hz⟩ := mem_iUnion₂.mp (show z ∈ ⋃ g ∈ T, place (closure U) g by rw [hT]; trivial)
    rw [hc] at hz
    exact closure_mono (show place U g ⊆ D from fun x hx => mem_iUnion₂.mpr ⟨g,hg,hx⟩) hz
  have hdop : IsOpen D := isOpen_iUnion fun g => isOpen_iUnion fun _ => hop g
  let shifts (i : Fin k) := (Homeomorph.addLeft (sample i)) ⁻¹' D
  have hs : Dense (⋂ i, shifts i) := dense_iInter_of_isOpen
    (fun i => hdop.preimage (Homeomorph.addLeft _).continuous)
    (fun i => hdense.preimage (Homeomorph.addLeft _).isOpenMap)
  obtain ⟨s,hs⟩ := hs.nonempty
  have he (i : Fin k) : ∃ g : T, sample i + s ∈ place U g.val := by
    obtain ⟨g,hg,hx⟩ := mem_iUnion₂.mp (show sample i + s ∈ D from mem_iInter.mp hs i)
    exact ⟨⟨g,hg⟩,hx⟩
  choose G hG using he
  let P := fun (g : T) (a : ℂ × ℂ) => ∀ i : Fin k, a.1 * sample i + a.2 ∈ U ↔ g = G i
  have hr (g : T) : ∃ a b, ‖Q a‖ = 1 ∧ P g (Q a,Q b) := by
    let r := (g.val.1:ℂ)⁻¹
    let t := r*(s-g.val.2)
    have hn : ‖r‖ = 1 := by unfold r; rw [norm_inv,Circle.norm_coe,inv_one]
    apply rational_approx r t hn (P g)
    unfold P
    rw [eventually_all]
    intro i
    let f := fun a : ℂ × ℂ => a.1 * sample i + a.2
    have hf : Continuous f := by unfold f; fun_prop
    have heq (V : Set ℂ) : f (r,t) ∈ V ↔ sample i + s ∈ place V g.val := by
      have ha : R g.val (f (r,t)) = sample i + s := by
        simp only [hR,f,t,r,← mul_add,mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
        abel
      rw [place_eq (hR _),← ha,(R _).injective.mem_set_image]
    by_cases h : g = G i
    · have h₁ := (heq U).mpr (by rw [h]; exact hG i)
      filter_upwards [(hf.tendsto _).eventually (ho.mem_nhds h₁)] with a ha using iff_of_true ha h
    · have h₁ : f (r,t) ∉ closure U := by
        intro hc'
        have hm := (heq _).mp hc'
        rw [hc] at hm
        obtain ⟨x,hx,hx'⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually
          ((hop _).mem_nhds (hG i))).exists
        exact Set.disjoint_left.mp (hd g.property (G i).property (fun e => h (Subtype.ext e)))
          (hu _ hx) (hu _ hx')
      filter_upwards [(hf.tendsto _).eventually (isClosed_closure.isOpen_compl.mem_nhds h₁)]
        with a ha using iff_of_false (fun h' => ha (subset_closure h')) h
  choose A B hA hB using hr
  let L := List.ofFn (fun i : Fin k => (A (G i),B (G i)))
  have get (i : ℕ) (hi : i < k) : row L i = (A (G ⟨i,hi⟩),B (G ⟨i,hi⟩)) := by
    simp only [L,row,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
  refine ⟨L,fun i hi => ?_⟩
  rw [get i hi]
  refine ⟨hA _,(hB _ ⟨i,hi⟩).mpr rfl,?_⟩
  intro j hj
  rw [get j hj]
  intro hh
  rw [(hB (G ⟨j,hj⟩) ⟨i,hi⟩).mp hh]

/-! Primitive recursive Boolean operations and search -/

section
variable {X : Type} [Primcodable X]

lemma pr_const (a : Prop) : PrimrecPred (fun _ : X => a) := by
  classical
  exact ⟨fun _ => Classical.propDecidable a,Primrec.const (decide a)⟩

lemma pr_all {J : Type} [Finite J] {p : X → J → Prop}
    (hp : ∀ j, PrimrecPred fun x => p x j) : PrimrecPred fun x => ∀ j, p x j := by
  suffices he : ∀ s : Set J, s.Finite → PrimrecPred (fun x => ∀ j ∈ s, p x j) by
    simpa using he univ finite_univ
  intro s hs
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using (pr_const (X := X) True)
  | @insert j t _ _ ih => simpa using (hp j).and ih

lemma pr_bound [Inhabited X] {k : X → ℕ} (hk : Primrec k) {p : X → ℕ → Prop}
    (hp : PrimrecPred (fun a : X × ℕ => p a.1 a.2)) :
    PrimrecPred fun x => ∀ i < k x, p x i := by
  let d := fun r => (Encodable.decode r : Option X).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have he : PrimrecRel (fun i r => p (d r) i) :=
    hp.comp ((hd.comp Primrec.snd).pair Primrec.fst)
  exact (he.forall_lt.comp hk Primrec.encode).of_eq (fun x => by simp [d])

lemma pr_bool {J : Type} [Finite J] {p : X → Set J} (h : ∀ j, PrimrecPred fun x => j ∈ p x)
    (G : Set J → Prop) : PrimrecPred fun x => G (p x) := by
  have ht : PrimrecPred fun x => ∀ s : Set J, ¬(p x = s ∧ G s) := by
    apply pr_all
    intro s
    have he : PrimrecPred (fun x => p x = s) := by
      simp_rw [Set.ext_iff]
      apply pr_all
      intro j
      by_cases hs : j ∈ s
      · simpa [hs] using h j
      · simpa [hs] using (h j).not
    exact (he.and (pr_const _)).not
  exact ht.not.of_eq fun x => by simp

lemma search {Y : Type} [Primcodable Y] [Inhabited Y] {p : X → Y → Prop}
    (hp : ComputablePred (fun z : X × Y => p z.1 z.2)) :
    REPred fun x => ∃ y, p x y := by
  let d := fun r => (Encodable.decode r : Option Y).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  obtain ⟨dec,h⟩ := hp
  let b : X → ℕ → Bool := fun x i => @decide (p x (d i)) (dec (x,d i))
  have hb : Computable₂ b := h.comp (Computable.fst.pair (hd.to_comp.comp Computable.snd))
  apply (Partrec.rfind hb.partrec₂).dom_re.of_eq
  intro x
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨d i,@of_decide_eq_true _ (dec (x,d i)) (Part.mem_some_iff.mp hi.1).symm⟩
  · rintro ⟨y,hy⟩
    refine ⟨Encodable.encode y,Part.mem_some_iff.mpr ?_,fun _ => trivial⟩
    exact (@decide_eq_true _ (dec (x,d (Encodable.encode y))) (by simpa [d] using hy)).symm

end

/- A scalar is represented by a difference of natural numbers divided by
a positive difference. Inversion multiplies by the numerator and uses its
square as denominator, assigning zero to the inverse of zero. -/

set_option maxHeartbeats 900000 in
lemma signed_rationals (T : Type) [Primcodable T] :
    ∃ C : (T → ℝ) → Prop,
      (∀ {a : T → ℕ}, Primrec a → C (fun x => (a x : ℝ))) ∧
      C (fun _ => 1) ∧
      (∀ {a b}, C a → C b → C (fun x => a x + b x)) ∧
      (∀ {a b}, C a → C b → C (fun x => a x - b x)) ∧
      (∀ {a b}, C a → C b → C (fun x => a x * b x)) ∧
      (∀ {a b}, C a → C b → C (fun x => a x / b x)) ∧
      (∀ {a b}, C a → C b → PrimrecPred (fun x => a x < b x)) ∧
      (∀ {a b}, C a → C b → PrimrecPred (fun x => a x = b x)) := by
  let val (a : ℕ × ℕ) := (a.1:ℝ)-a.2
  let plus (x y : ℕ × ℕ) := (x.1+y.1,x.2+y.2)
  let minus (x y : ℕ × ℕ) := (x.1+y.2,x.2+y.1)
  let times (x y : ℕ × ℕ) := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
  have va (x y) : val (plus x y) = val x+val y := by simp only [val,plus,Nat.cast_add]; ring
  have vs (x y) : val (minus x y) = val x-val y := by simp only [val,minus,Nat.cast_add]; ring
  have vm (x y) : val (times x y) = val x*val y := by
    simp only [val,times,Nat.cast_add,Nat.cast_mul]; ring
  have plus_pr {a b : T → ℕ × ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun x => plus (a x) (b x) :=
    (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))

  have minus_pr {a b : T → ℕ × ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun x => minus (a x) (b x) :=
    (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp ha) (Primrec.fst.comp hb))

  have times_pr {a b : T → ℕ × ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun x => times (a x) (b x) := by
    have h₁ := Primrec.fst.comp ha
    have h₂ := Primrec.snd.comp ha
    have h₃ := Primrec.fst.comp hb
    have h₄ := Primrec.snd.comp hb
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp h₁ h₃) (Primrec.nat_mul.comp h₂ h₄)).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp h₁ h₄) (Primrec.nat_mul.comp h₂ h₃))

  let C := fun f : T → ℝ => ∃ a d : T → ℕ × ℕ, Primrec a ∧ Primrec d ∧
    ∀ x, 0 < val (d x) ∧ f x = val (a x) / val (d x)
  have cast {a : T → ℕ} (ha : Primrec a) : C (fun x => (a x : ℝ)) :=
    ⟨fun x => (a x,0),fun _ => (1,0),ha.pair (Primrec.const _),Primrec.const _,by simp [val]⟩
  have one : C (fun _ => 1) := by simpa using cast (Primrec.const (1 : ℕ))
  have plusC {a b} (ha : C a) (hb : C b) : C (fun x => a x + b x) := by
    obtain ⟨u,d,hu,hd,h₁⟩ := ha
    obtain ⟨v,e,hv,he,h₂⟩ := hb
    refine ⟨_,_,plus_pr (times_pr hu he) (times_pr hv hd),times_pr hd he,fun x => ?_⟩
    simp only [vm,va,(h₁ x).2,(h₂ x).2]
    refine ⟨mul_pos (h₁ x).1 (h₂ x).1,?_⟩
    have h := (h₁ x).1
    have k := (h₂ x).1
    field_simp
  have subC {a b} (ha : C a) (hb : C b) : C (fun x => a x - b x) := by
    obtain ⟨u,d,hu,hd,h₁⟩ := ha
    obtain ⟨v,e,hv,he,h₂⟩ := hb
    refine ⟨_,_,minus_pr (times_pr hu he) (times_pr hv hd),times_pr hd he,fun x => ?_⟩
    simp only [vm,vs,(h₁ x).2,(h₂ x).2]
    refine ⟨mul_pos (h₁ x).1 (h₂ x).1,?_⟩
    have h := (h₁ x).1
    have k := (h₂ x).1
    field_simp
  have mulC {a b} (ha : C a) (hb : C b) : C (fun x => a x * b x) := by
    obtain ⟨u,d,hu,hd,h₁⟩ := ha
    obtain ⟨v,e,hv,he,h₂⟩ := hb
    refine ⟨_,_,times_pr hu hv,times_pr hd he,fun x => ?_⟩
    simp only [vm,(h₁ x).2,(h₂ x).2]
    exact ⟨mul_pos (h₁ x).1 (h₂ x).1,div_mul_div_comm _ _ _ _⟩
  have invC {a} (ha : C a) : C (fun x => (a x)⁻¹) := by
    obtain ⟨u,d,hu,hd,h₁⟩ := ha
    let f := fun x => if (u x).1 = (u x).2 then (1,0) else times (u x) (u x)
    have hf : Primrec f := Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.snd.comp hu)) (Primrec.const _) (times_pr hu hu)
    refine ⟨_,_,times_pr hd hu,hf,fun x => ?_⟩
    simp only [vm,(h₁ x).2,inv_div]
    by_cases he : (u x).1 = (u x).2
    · simp [val,f,he]
    · have h : val (u x) ≠ 0 := by simpa [val,sub_eq_zero] using he
      simp only [f,if_neg he,vm]
      exact ⟨mul_self_pos.mpr h,(mul_div_mul_right _ _ h).symm⟩
  refine ⟨C,@cast,one,@plusC,@subC,@mulC,?_,?_,?_⟩
  · intro a b ha hb; simp only [div_eq_mul_inv]; exact mulC ha (invC hb)
  · intro a b ha hb
    obtain ⟨u,d,hu,_,hh⟩ := subC ha hb
    apply (Primrec.nat_lt.comp (Primrec.fst.comp hu) (Primrec.snd.comp hu)).of_eq
    intro x
    have h' : a x-b x = val (u x)/val (d x) := (hh x).2
    rw [← sub_neg (a := a x) (b := b x),h',div_neg_iff]
    simp only [(hh x).1,not_lt_of_ge (hh x).1.le,and_true,and_false,false_or]
    simp [val]
  · intro a b ha hb
    obtain ⟨u,d,hu,_,hh⟩ := subC ha hb
    apply (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.snd.comp hu)).of_eq
    intro x
    have h' : a x-b x = val (u x)/val (d x) := (hh x).2
    rw [← sub_eq_zero (a := a x) (b := b x),h',div_eq_zero_iff,or_iff_left (hh x).1.ne']
    simp [val,sub_eq_zero]

/-! Checking a rational table by primitive recursion -/

set_option maxHeartbeats 800000 in
lemma row_tests {n : ℕ} :
  let U := fun v : Fin n → ℕ × ℕ =>
    let X (i : Fin n) : ℝ := (v i).1
    let Y (i : Fin n) : ℝ := (v i).2
    let D (z : ℂ) (i : Fin n) :=
      let j := finRotate n i
      z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
    {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
      Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  ∀ {T : Type} [Primcodable T] {v : T → Fin n → ℕ × ℕ}
    {r : T → ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)} {p : T → (ℕ × ℕ) × (ℕ × ℕ) × ℕ},
    Primrec v → Primrec r → Primrec p →
    PrimrecPred (fun x => ‖Q (r x).1‖ = 1) ∧
    PrimrecPred (fun x => Q (r x).1 * Q (p x) + Q (r x).2 ∈ U (v x)) := by
  intro U Q T inst v r p hv hr hp
  obtain ⟨C,cast,one,add,sub,mul,div,lt,eq⟩ := signed_rationals T
  have coord {q : T → (ℕ × ℕ) × (ℕ × ℕ) × ℕ} (h : Primrec q) :
      C (fun x => (Q (q x)).re) ∧ C (fun x => (Q (q x)).im) := by
    have aux {z : T → ℕ × ℕ} (hz : Primrec z) :=
      sub (cast (Primrec.fst.comp hz)) (cast (Primrec.snd.comp hz))
    have hd := add (cast (Primrec.snd.comp (Primrec.snd.comp h))) one
    exact ⟨div (aux (Primrec.fst.comp h)) hd,div (aux (Primrec.fst.comp (Primrec.snd.comp h))) hd⟩
  obtain ⟨a,b⟩ := coord (Primrec.fst.comp hr)
  obtain ⟨c,d⟩ := coord (Primrec.snd.comp hr)
  obtain ⟨e,f⟩ := coord hp
  constructor
  · apply (eq (add (mul a a) (mul b b)) one).of_eq
    intro x
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    constructor
    · intro h
      nlinarith [norm_nonneg (Q (r x).1)]
    · intro h; rw [h]; ring
  let z := fun x => Q (r x).1 * Q (p x) + Q (r x).2
  have hx : C (fun x => (z x).re) := add (sub (mul a e) (mul b f)) c
  have hy : C (fun x => (z x).im) := add (add (mul a f) (mul b e)) d
  let X := fun (i : Fin n) x => ((v x i).1 : ℝ)
  let Y := fun (i : Fin n) x => ((v x i).2 : ℝ)
  have app (i : Fin n) : Primrec fun x => v x i := Primrec.fin_app.comp hv (Primrec.const i)
  have ha (i : Fin n) : C (X i) := cast (Primrec.fst.comp (app i))
  have hb (i : Fin n) : C (Y i) := cast (Primrec.snd.comp (app i))
  have hz : C (fun _ => 0) := by simpa using sub one one
  have hd (i : Fin n) :=
    let j := finRotate n i
    sub (sub hx (ha i)) (mul (div (sub (ha j) (ha i)) (sub (hb j) (hb i))) (sub hy (hb i)))
  let S (x : T) : Set (Fin n) := {i |
    (¬ ((z x).im < Y i x ↔ (z x).im < Y (finRotate n i) x)) ∧
    (z x).re-X i x-(X (finRotate n i) x-X i x)/(Y (finRotate n i) x-Y i x)*((z x).im-Y i x)<0}
  have hs (i : Fin n) : PrimrecPred (fun x => i ∈ S x) := by
    have h₁ := lt hy (hb i)
    have h₂ := lt hy (hb (finRotate n i))
    apply (((h₁.and h₂.not).or (h₁.not.and h₂)).and (lt (hd i) hz)).of_eq
    intro x
    change (_ ∧ _) ↔ (¬ (_ ↔ _) ∧ _)
    tauto
  exact (pr_all (fun i => (eq hy (hb i)).not.and (eq (hd i) hz).not)).and
    (pr_bool hs (fun s => Odd s.ncard))

set_option maxHeartbeats 650000 in
lemma finite_re {n : ℕ} {b : (Fin n → ℕ × ℕ) → ℕ} (hb : Computable b) :
  let U := fun v : Fin n → ℕ × ℕ =>
    let X (i : Fin n) : ℝ := (v i).1
    let Y (i : Fin n) : ℝ := (v i).2
    let D (z : ℂ) (i : Fin n) :=
      let j := finRotate n i
      z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
    {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
      Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  let sample (i : ℕ) := Q ((Encodable.decode i).getD 0)
  let row (L : List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) (i : ℕ) := L.getD i 0
  let hit (v : Fin n → ℕ × ℕ) (r : ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)) (i : ℕ) := Q r.1 * sample i + Q r.2 ∈ U v
  let passes (v : Fin n → ℕ × ℕ) (k : ℕ) (L : List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) :=
    ∀ i < k, ‖Q (row L i).1‖ = 1 ∧ hit v (row L i) i ∧
      ∀ j < k, hit v (row L j) i → row L j = row L i
  REPred (fun v : Fin n → ℕ × ℕ => ∃ L, passes v (b v) L) := by
  intro U Q sample row hit passes
  have hs : Primrec (fun i => (Encodable.decode i : Option ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)).getD 0) := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have check {T : Type} [Primcodable T] [Inhabited T] {v : T → Fin n → ℕ × ℕ}
      {k : T → ℕ} {L : T → List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))} (hv : Primrec v)
      (hk : Primrec k) (hl : Primrec L) : PrimrecPred fun x => passes (v x) (k x) (L x) := by
    unfold passes
    apply pr_bound hk
    have hv' := hv.comp (Primrec.fst (β := ℕ))
    have hl' := hl.comp (Primrec.fst (β := ℕ))
    have hi : Primrec fun a : T × ℕ => a.2 := Primrec.snd
    have hr : Primrec fun a : T × ℕ => row (L a.1) a.2 := (Primrec.list_getD _).comp hl' hi
    have hq := hs.comp hi
    have ha := row_tests hv' hr hq
    apply ha.1.and
    apply ha.2.and
    apply pr_bound (hk.comp Primrec.fst)
    have hj : Primrec fun a : (T × ℕ) × ℕ => a.2 := Primrec.snd
    have hr' := (Primrec.list_getD 0).comp (hl'.comp Primrec.fst) hj
    have he := row_tests (hv'.comp Primrec.fst) hr' (hq.comp Primrec.fst)
    apply (he.2.not.or (Primrec.eq.comp hr' (hr.comp Primrec.fst))).of_eq
    intro x
    change (¬hit (v x.1.1) (row (L x.1.1) x.2) x.1.2 ∨
      row (L x.1.1) x.2 = row (L x.1.1) x.1.2) ↔ _
    rw [or_iff_not_imp_left,not_not]
  apply search (Y := List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) (p := fun v l => passes v (b v) l)
  have h : PrimrecPred (fun z : ((Fin n → ℕ × ℕ) × ℕ) × List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)) =>
      passes z.1.1 z.1.2 z.2) :=
    check (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
  obtain ⟨dec,hdec⟩ := h
  let f := fun z : (Fin n → ℕ × ℕ) × List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)) => ((z.1,b z.1),z.2)
  have hf : Computable f := (Computable.fst.pair (hb.comp Computable.fst)).pair Computable.snd
  exact ⟨fun z => dec (f z),hdec.to_comp.comp hf⟩

/-! Positive recognition with the two estimates -/

set_option maxHeartbeats 950000 in
theorem main : H1 → H2 → OMA.R_mo_296204_R1.H1 := by
  intro h₁ h₂ n hn
  obtain ⟨f,hf,hsize⟩ := h₁ n hn
  obtain ⟨g,hg,hcode⟩ := h₂ n hn
  let b := fun v => g (v,f v)
  have hb : Computable b := hg.comp (Computable.id.pair hf)
  let U := fun v : Fin n → ℕ × ℕ =>
    let X (i : Fin n) : ℝ := (v i).1
    let Y (i : Fin n) : ℝ := (v i).2
    let D (z : ℂ) (i : Fin n) :=
      let j := finRotate n i
      z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
    {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
      Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}
  let Q (p : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℂ :=
    ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
  let sample (i : ℕ) := Q ((Encodable.decode i).getD 0)
  let row (L : List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) (i : ℕ) := L.getD i 0
  let hit (v : Fin n → ℕ × ℕ) (r : ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ)) (i : ℕ) := Q r.1 * sample i + Q r.2 ∈ U v
  let passes (v : Fin n → ℕ × ℕ) (k : ℕ) (L : List (((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ))) :=
    ∀ i < k, ‖Q (row L i).1‖ = 1 ∧ hit v (row L i) i ∧
      ∀ j < k, hit v (row L j) i → row L j = row L i
  have hsearch : REPred fun v => ∃ L, passes v (b v) L := finite_re hb
  apply hsearch.of_eq
  intro v
  let p : Polygon ℂ n := ⟨fun i => (v i).1 + (v i).2 * Complex.I⟩
  have hc : IsOpen (U v) ∧ region p = closure (U v) := by
    have hx (i : Fin n) : (p i).re = (v i).1 := by simp [p]
    have hy (i : Fin n) : (p i).im = (v i).2 := by simp [p]
    simpa only [hx,hy] using describe_region p
  change (∃ L, passes v (b v) L) ↔
    ¬ Collinear ℝ (range p.vertices) ∧ TilesPlane (region p)
  constructor
  · rintro ⟨L,hL⟩
    have ht : TilesPlane (region p) := by
      have hM := bound_region p
      rw [hc.2] at hM ⊢
      apply limit_tiles hc.1 hM
      intro k x ε hε
      by_contra hno
      obtain ⟨m,a,_,ha,hbad⟩ := hcode v (f v) (hsize v
        ⟨k,x,ε,hε,fun q hq ⟨r,hr⟩ => hno ⟨q,r,hq,hr⟩⟩)
      · apply hbad
        let A := fun i => row L (a i)
        refine ⟨fun i => (Q (A i).1,Q (A i).2),?_⟩
        intro i
        have hh := hL _ (ha i)
        refine ⟨hh.1,hh.2.1,?_⟩
        intro j hj
        have he : A j = A i := hh.2.2 _ (ha j) hj
        exact congrArg (fun w => (Q w.1,Q w.2)) he
    exact ⟨tiling_noncollinear ht,ht⟩
  · rintro ⟨_,ht⟩
    rw [hc.2] at ht
    exact finite_rows hc.1 ht (b v)

end OMA.R_mo_296204_R1_H1_R1

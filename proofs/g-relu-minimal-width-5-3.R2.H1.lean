import OMAReductions.R_g_relu_minimal_width_5_3_R2
import Mathlib


/-!
# ReLU width (5,3), nonvanishing of the double suspension
We prove H1 in the pinned environment. A quaternionic projection removes
the final suspension. A mod-two Alexander-Spanier cochain argument detects
the remaining composite. The only finite certificate is a coboundary
identity for degree-three cocycles, checked below by kernel reduction.
The primary calculations reduce to two ordinary Hopf maps. A square with
opposite sides identified computes the product of the two circle classes.

Compare Hatcher, Algebraic Topology, Proposition 4L.11 for the idea of
detecting the composite via the relation between Steenrod squares.
The local cochain formulas and their verification here are self-contained.
-/
noncomputable section
open OMA.S_g_relu_minimal_width_5_3
open scoped unitInterval
namespace ReLU53Work

abbrev X := Vec 5
abbrev Y := Vec 3
abbrev Input := {p : X × ℂ // p ≠ 0}
abbrev Output := {p : Y × ℂ // p ≠ 0}

def P (x : X) : Y :=
  let p := 2 * (x 1 * x 2 - x 0 * x 3)
  let q := 2 * (x 0 * x 2 + x 1 * x 3)
  let r := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
  ![2 * (p*q - x 4*r), 2 * (x 4*q + p*r), x 4 ^ 2 + p^2 - q^2 - r^2]

/-- One fixed map, on punctured spaces, with no network quantifiers. -/
def PolynomialObstruction : Prop :=
  ¬ ∃ c : Y × ℂ, ∃ f g : C(Input, Output),
    (∀ x, (f x).val = (P x.val.1, x.val.2)) ∧
    (∀ x, (g x).val = c) ∧ f.Homotopic g

lemma contP : Continuous P := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [P] <;> fun_prop

lemma square_identity (x : X) :
    (P x 0)^2 + (P x 1)^2 + (P x 2)^2 =
    ((x 0^2 + x 1^2 + x 2^2 + x 3^2)^2 + x 4^2)^2 := by
  have formula (p q r t : ℝ) :
      (2*(p*q-t*r))^2+(2*(t*q+p*r))^2+(t^2+p^2-q^2-r^2)^2 =
        (p^2+q^2+r^2+t^2)^2 := by ring
  let p := 2 * (x 1 * x 2 - x 0 * x 3)
  let q := 2 * (x 0 * x 2 + x 1 * x 3)
  let r := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
  have h : p^2+q^2+r^2 = (x 0^2 + x 1^2 + x 2^2 + x 3^2)^2 := by
    unfold p q r
    ring
  exact (formula p q r (x 4)).trans (congrArg (fun u : ℝ => (u + x 4^2)^2) h)

lemma P_ne {x : X} (hx : x ≠ 0) : P x ≠ 0 := by
  intro h
  have hh := square_identity x
  simp only [h,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
  have ha := sq_eq_zero_iff.mp hh.symm
  have hb := sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp ha).1
  have hc := sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp ha).2
  apply hx
  funext i
  simp only [Pi.zero_apply]
  have hs : ∀ u : ℝ, u^2 ≤ 0 → u = 0 := fun u hu =>
    sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg u))
  have h0 : x 0 = 0 := hs _ (by linarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)])
  have h1 : x 1 = 0 := hs _ (by linarith [sq_nonneg (x 0),sq_nonneg (x 2),sq_nonneg (x 3)])
  have h2 : x 2 = 0 := hs _ (by linarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 3)])
  have h3 : x 3 = 0 := hs _ (by linarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)])
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact hc

def F (x : X) : Y := (‖x‖ / ‖P x‖) • P x

lemma normF (x : X) : ‖F x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [F,hx]
  have hpos := norm_pos_iff.mpr (P_ne hx)
  rw [F,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ hpos.ne'

lemma contF : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    have h0 : F 0 = 0 := by simp [F]
    simpa only [h0,dist_zero_right,normF] using hy
  · have h := (continuousAt_id (x := x)).norm.div contP.continuousAt.norm
      (norm_ne_zero_iff.mpr (P_ne hx))
    exact h.smul contP.continuousAt

def slide (u : I × Input) : Y × ℂ :=
  let x := u.2.val.1
  ((1-u.1.val) • P x + u.1.val • F x, u.2.val.2)

lemma slide_cont : Continuous slide := by
  have hp := contP
  have hf := contF
  unfold slide
  fun_prop

lemma slide_ne (u : I × Input) : slide u ≠ 0 := by
  intro h
  have hz : u.2.val.2 = 0 := congrArg Prod.snd h
  have hx : u.2.val.1 ≠ 0 := fun e => u.2.property (Prod.ext e hz)
  have hpos := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (P_ne hx))
  have hscale : 0 < 1-u.1.val + u.1.val * (‖u.2.val.1‖ / ‖P u.2.val.1‖) := by
    rcases lt_or_eq_of_le u.1.property.2 with ht|ht
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg u.1.property.1 hpos.le)
    · rw [ht,sub_self,zero_add,one_mul]
      exact hpos
  have he : (1-u.1.val) • P u.2.val.1 + u.1.val • F u.2.val.1 = 0 := congrArg Prod.fst h
  rw [F,smul_smul,← add_smul] at he
  exact smul_ne_zero hscale.ne' (P_ne hx) he

/-- Positive radial rescaling preserves the required obstruction. -/
theorem h1_of_polynomial (hP : PolynomialObstruction) :
    OMA.R_g_relu_minimal_width_5_3_R2.H1 := by
  refine ⟨F,contF,normF,?_⟩
  rintro ⟨c,f,g,hf,hg,hfg⟩
  let A : C(I × Input, Output) := ⟨fun u => ⟨slide u,slide_ne u⟩,slide_cont.subtype_mk _⟩
  let p : C(Input, Output) := ⟨fun x => A (0,x),by fun_prop⟩
  have hp (x : Input) : (p x).val = (P x.val.1,x.val.2) := by
    change slide (0,x) = _
    simp [slide]
  have hpf : p.Homotopic f := by
    refine ⟨⟨A,fun _ => rfl,?_⟩⟩
    intro x
    apply Subtype.ext
    change slide (1,x) = (f x).val
    rw [hf]
    simp [slide]
  exact hP ⟨c,p,g,hp,hg,hpf.trans hfg⟩

end ReLU53Work
end


/-!
A direct desuspension over compact parameter spaces.
The positive eigenspaces of the two-by-two quaternionic matrix
with diagonal t, -t and off-diagonal q, star q give the lift.
-/
noncomputable section
open Set Topology
open scoped unitInterval Quaternion
namespace ReLU53Work.Clutch

abbrev W := ℍ × ℝ
abbrev V := ℍ × ℍ

def rad (w : W) : ℝ := Real.sqrt (w.2^2 + Quaternion.normSq w.1)

lemma rad_sq (w : W) : rad w ^ 2 = w.2^2 + Quaternion.normSq w.1 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) Quaternion.normSq_nonneg)

lemma rad_pos (w : W) (hw : w ≠ 0) : 0 < rad w := by
  unfold rad
  apply Real.sqrt_pos.mpr
  by_cases h : w.1 = 0
  · have ht : w.2 ≠ 0 := fun e => hw (Prod.ext h e)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) Quaternion.normSq_nonneg
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr h).symm)

def D (w : W) (v : V) : V :=
  (w.2 • v.1 + w.1 * v.2, star w.1 * v.1 - w.2 • v.2)

lemma D_add (w : W) (u v : V) : D w (u + v) = D w u + D w v := by
  ext1 <;> simp only [D, Prod.fst_add, Prod.snd_add, smul_add, mul_add] <;> abel

lemma D_smul (w : W) (a : ℝ) (v : V) : D w (a • v) = a • D w v := by
  ext1 <;> simp only [D, Prod.smul_fst, Prod.smul_snd, smul_add, smul_sub,
    Algebra.mul_smul_comm, smul_comm w.2 a]

lemma D_sq (w : W) (v : V) : D w (D w v) = (rad w ^ 2) • v := by
  rw [rad_sq, add_smul, sq, mul_smul]
  ext1 <;> simp only [D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_add, smul_sub, mul_add, mul_sub, Algebra.mul_smul_comm,
    ← mul_assoc, Quaternion.star_mul_self, Quaternion.self_mul_star,
    Quaternion.coe_mul_eq_smul] <;> abel

def proj (w : W) (v : V) : V := D w v + rad w • v

def Lies (w : W) (v : V) : Prop := D w v = rad w • v

lemma lies_proj (w : W) (v : V) : Lies w (proj w v) := by
  unfold Lies proj
  rw [D_add,D_sq,D_smul,sq,mul_smul,smul_add,add_comm]

lemma proj_ne_self (w : W) (hw : w ≠ 0) (v : V) (h : Lies w v) (hv : v ≠ 0) :
    proj w v ≠ 0 := by
  rw [proj,h,← add_smul]
  exact smul_ne_zero (add_pos (rad_pos w hw) (rad_pos w hw)).ne' hv

lemma cont_rad : Continuous rad :=
  ((continuous_snd.pow 2).add (Quaternion.continuous_normSq.comp continuous_fst)).sqrt

lemma cont_D : Continuous (fun p : W × V => D p.1 p.2) := by
  unfold D
  fun_prop

lemma cont_proj : Continuous (fun p : W × V => proj p.1 p.2) :=
  cont_D.add ((cont_rad.comp continuous_fst).smul continuous_snd)

lemma fst_ne {w : W} {v : V} (hw : w ≠ 0) (hv : v ≠ 0) (h : Lies w v)
    (ht : 0 ≤ w.2) : v.1 ≠ 0 := by
  intro he
  have e : star w.1 * v.1 - w.2 • v.2 = rad w • v.2 := congrArg Prod.snd h
  rw [he, mul_zero, sub_eq_iff_eq_add, ← add_smul] at e
  exact smul_ne_zero (add_pos_of_pos_of_nonneg (rad_pos w hw) ht).ne'
    (show v.2 ≠ 0 from fun h' => hv (Prod.ext he h')) e.symm

lemma snd_ne {w : W} {v : V} (hw : w ≠ 0) (hv : v ≠ 0) (h : Lies w v)
    (ht : w.2 ≤ 0) : v.2 ≠ 0 := by
  intro he
  have e : w.2 • v.1 + w.1 * v.2 = rad w • v.1 := congrArg Prod.fst h
  rw [he,mul_zero,add_zero] at e
  exact smul_ne_zero (sub_pos.mpr (ht.trans_lt (rad_pos w hw))).ne'
    (show v.1 ≠ 0 from fun h' => hv (Prod.ext h' he)) (by rw [sub_smul,e,sub_self])

lemma exists_vec (w : W) (hw : w ≠ 0) : ∃ v : V, Lies w v ∧ v ≠ 0 := by
  rcases le_total 0 w.2 with h|h
  · refine ⟨_,lies_proj w (1,0),?_⟩
    intro e
    have z : w.2 • (1 : ℍ) + w.1 * 0 + rad w • 1 = 0 := congrArg Prod.fst e
    rw [mul_zero,add_zero,← add_smul] at z
    exact smul_ne_zero (add_pos_of_nonneg_of_pos h (rad_pos w hw)).ne' one_ne_zero z
  · refine ⟨_,lies_proj w (0,1),?_⟩
    intro e
    have z : star w.1 * 0 - w.2 • (1 : ℍ) + rad w • 1 = 0 := congrArg Prod.snd e
    rw [mul_zero,zero_sub,← neg_smul,← add_smul] at z
    exact smul_ne_zero (add_pos_of_nonneg_of_pos (neg_nonneg.mpr h) (rad_pos w hw)).ne'
      one_ne_zero z

variable {K : Type} [TopologicalSpace K]

def HasFrame (u : K → W) : Prop :=
  ∃ v : K → V, Continuous v ∧ ∀ x, Lies (u x) (v x) ∧ v x ≠ 0

lemma carry (u u' : K → W) (hc : Continuous u') (h : HasFrame u)
    (ht : ∀ x, ∀ v : Metric.sphere (0 : V) 1,
      Lies (u x) v.val → proj (u' x) v.val ≠ 0) : HasFrame u' := by
  obtain ⟨v,cv,hv⟩ := h
  refine ⟨fun x => proj (u' x) (v x),cont_proj.comp (hc.prodMk cv),fun x =>
    ⟨lies_proj _ _,?_⟩⟩
  intro he
  let r : ℝ := ‖v x‖⁻¹
  have hnorm : ‖r • v x‖ = 1 := by
    have h0 := norm_pos_iff.mpr (hv x).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
    exact inv_mul_cancel₀ h0.ne'
  have hh : Lies (u x) (r • v x) := by
    rw [Lies, D_smul, (hv x).1, smul_comm]
  apply ht x ⟨_,by simpa [Metric.mem_sphere] using hnorm⟩ hh
  change proj (u' x) (r • v x) = 0
  rw [proj, D_smul, smul_comm (rad _) r, ← smul_add]
  exact (congrArg (fun y : V => r • y) he).trans (smul_zero _)

theorem frame_of_deformation [CompactSpace K] (H : I × K → W)
    (hc : Continuous H) (hn : ∀ p, H p ≠ 0)
    (he : HasFrame (fun x => H (0,x))) : HasFrame (fun x => H (1,x)) := by
  let B := (I × I) × K × Metric.sphere (0 : V) 1
  let f (p : B) := H (p.1.1,p.2.1)
  let g (p : B) := H (p.1.2,p.2.1)
  let v (p : B) := p.2.2.val
  have cf : Continuous f := hc.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have cg : Continuous g := hc.comp (continuous_fst.snd.prodMk continuous_snd.fst)
  have cv : Continuous v := continuous_subtype_val.comp continuous_snd.snd
  let bad : Set B := {p | Lies (f p) (v p) ∧ proj (g p) (v p) = 0}
  have hbad : IsCompact bad :=
    ((isClosed_eq (cont_D.comp (cf.prodMk cv)) ((cont_rad.comp cf).smul cv)).inter
      (isClosed_eq (cont_proj.comp (cg.prodMk cv)) continuous_const)).isCompact
  let U := (Prod.fst '' bad)ᶜ
  have op : IsOpen U := (hbad.image continuous_fst).isClosed.isOpen_compl
  have diag (t : I) : (t,t) ∈ U := by
    rintro ⟨⟨⟨s,r⟩,x,w⟩,⟨h1,h2⟩,e⟩
    change (s,r) = (t,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have hw : (w : V) ≠ 0 := by
      have hd := w.property
      rw [Metric.mem_sphere,dist_zero_right] at hd
      exact norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
    exact proj_ne_self _ (hn (r,x)) _ h1 hw h2
  have step (s t : I) (h : (s,t) ∈ U) (hs : HasFrame (fun x => H (s,x))) :
      HasFrame (fun x => H (t,x)) := by
    refine carry _ _ (hc.comp (continuous_const.prodMk continuous_id)) hs ?_
    intro x w hw h0
    exact h ⟨((s,t),x,w),⟨hw,h0⟩,rfl⟩
  let S : Set I := {s | HasFrame (fun x => H (s,x))}
  have hu : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      have hq : Continuous (fun s : I => (s,t)) := continuous_id.prodMk continuous_const
      exact Filter.mem_of_superset ((op.preimage hq).mem_nhds (diag t))
        (fun s hs hmem => ht (step s t hs hmem))
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      have hq : Continuous (fun t : I => (s,t)) := continuous_const.prodMk continuous_id
      exact Filter.mem_of_superset ((op.preimage hq).mem_nhds (diag s))
        (fun t ht => step s t ht hs)
  change (1 : I) ∈ S
  rw [hu.eq_univ ⟨0,he⟩]
  exact mem_univ _


variable {K : Type} [TopologicalSpace K] {T : Type} [TopologicalSpace T]

def Contracts (q : K → ℍ) : Prop :=
  ∃ H : I × K → ℍ, Continuous H ∧ (∀ p, H p ≠ 0) ∧
    (∀ x, H (0,x) = q x) ∧ ∃ c : ℍ, ∀ x, H (1,x) = c

lemma restricted_frame {U : Type} [TopologicalSpace U]
    {f g : C(T,U)} (h : f.Homotopic g) (hg : ∀ x y, g x = g y)
    (j : U → W) (cj : Continuous j) (nj : ∀ u, j u ≠ 0)
    (A : Set T) (ha : IsCompact A) : HasFrame (fun x : A => j (f x.val)) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha
  obtain ⟨F⟩ := h.symm
  let H (p : I × A) := j (F (p.1,p.2.val))
  have ch : Continuous H :=
    cj.comp (F.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val))
  have h0 : HasFrame (fun x : A => H (0,x)) := by
    rcases isEmpty_or_nonempty A with hem | hh
    · exact ⟨fun _ => 0, continuous_const, fun x => isEmptyElim x⟩
    obtain ⟨a⟩ := hh
    obtain ⟨v,hv⟩ := exists_vec _ (nj (g a.val))
    refine ⟨fun _ => v, continuous_const, fun x => ?_⟩
    change Lies (j (F (0,x.val))) v ∧ v ≠ 0
    rw [F.apply_zero,hg x.val a.val]
    exact hv
  have h1 := frame_of_deformation H ch (fun _ => nj _) h0
  simpa only [H,F.apply_one] using h1

lemma quotient_contract (q : K → ℍ) (a b : I × K → ℍ)
    (ca : Continuous a) (cb : Continuous b) (na : ∀ p, a p ≠ 0) (nb : ∀ p, b p ≠ 0)
    (endA : ∃ c, ∀ x, a (1,x) = c) (endB : ∃ c, ∀ x, b (1,x) = c)
    (r : K → ℝ) (cr : Continuous r) (nr : ∀ x, 0 < r x)
    (eq : ∀ x, q x * b (0,x) = r x • a (0,x)) : Contracts q := by
  let k (p : I × K) := (1 - p.1.val) * r p.2 + p.1.val
  let G (p : I × K) := (k p • a p) * (b p)⁻¹
  have ck : Continuous k := by unfold k; fun_prop
  refine ⟨G,(ck.smul ca).mul (cb.inv₀ nb),?_,?_,?_⟩
  · intro p
    have hk : 0 < k p := by
      rcases lt_or_eq_of_le p.1.property.2 with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (nr _)) p.1.property.1
      · simp [k,h]
    exact mul_ne_zero (smul_ne_zero hk.ne' (na p)) (inv_ne_zero (nb p))
  · intro x
    change (((1 - (0 : I).val) * r x + (0 : I).val) • a (0,x)) * (b (0,x))⁻¹ = _
    simp only [show (0 : I).val = 0 from rfl,sub_zero,one_mul,add_zero,← eq x,mul_assoc,
      mul_inv_cancel₀ (nb _),mul_one]
  · obtain ⟨u,hu⟩ := endA
    obtain ⟨v,hv⟩ := endB
    exact ⟨u*v⁻¹,fun x => by simp [G,k,hu,hv]⟩

/-- Restrict the lifted section to the two cones. At the equator the
    transition quaternion is the original map up to a positive factor. -/
theorem desuspend [CompactSpace K] {U : Type} [TopologicalSpace U]
    {f g : C(T,U)} (h : f.Homotopic g) (hg : ∀ x y, g x = g y)
    (j : U → W) (cj : Continuous j) (nj : ∀ u, j u ≠ 0)
    (N S : I × K → T) (cn : Continuous N) (cs : Continuous S)
    (hn : ∃ p, ∀ x, N (1,x) = p) (hs : ∃ p, ∀ x, S (1,x) = p)
    (h0 : ∀ x, N (0,x) = S (0,x))
    (tn : ∀ p, 0 ≤ (j (f (N p))).2) (ts : ∀ p, (j (f (S p))).2 ≤ 0)
    (q : K → ℍ) (he : ∀ x, (j (f (N (0,x)))).1 = q x) : Contracts q := by
  let A := range N ∪ range S
  obtain ⟨v,hv,hv'⟩ := restricted_frame h hg j cj nj A
    ((isCompact_range cn).union (isCompact_range cs))
  let n (p : I × K) : A := ⟨N p,Or.inl (mem_range_self _)⟩
  let s (p : I × K) : A := ⟨S p,Or.inr (mem_range_self _)⟩
  have cn' : Continuous n := cn.subtype_mk _
  have cs' : Continuous s := cs.subtype_mk _
  have agree (x : K) : n (0,x) = s (0,x) := Subtype.ext (h0 x)
  have eqn (x : K) : (j (f (N (0,x)))).2 = 0 :=
    le_antisymm (by rw [h0]; exact ts _) (tn _)
  refine quotient_contract q (fun p => (v (n p)).1) (fun p => (v (s p)).2)
    (hv.comp cn').fst (hv.comp cs').snd
    (fun p => fst_ne (nj _) (hv' _).2 (hv' _).1 (tn p))
    (fun p => snd_ne (nj _) (hv' _).2 (hv' _).1 (ts p)) ?_ ?_
    (fun x => rad (j (f (N (0,x)))))
    (cont_rad.comp (cj.comp (f.continuous.comp (cn.comp
      (continuous_const.prodMk continuous_id))))) (fun _ => rad_pos _ (nj _)) ?_
  · rcases isEmpty_or_nonempty K with e | hh
    · exact ⟨0,fun x => isEmptyElim x⟩
    obtain ⟨y⟩ := hh
    obtain ⟨p,hp⟩ := hn
    exact ⟨(v (n (1,y))).1,fun x => congrArg (fun z => (v z).1)
      (Subtype.ext ((hp x).trans (hp y).symm))⟩
  · rcases isEmpty_or_nonempty K with e | hh
    · exact ⟨0,fun x => isEmptyElim x⟩
    obtain ⟨y⟩ := hh
    obtain ⟨p,hp⟩ := hs
    exact ⟨(v (s (1,y))).2,fun x => congrArg (fun z => (v z).2)
      (Subtype.ext ((hp x).trans (hp y).symm))⟩
  · intro x
    have e := congrArg Prod.fst (hv' (n (0,x))).1
    change (j (f (N (0,x)))).2 • (v (n (0,x))).1 +
      (j (f (N (0,x)))).1 * (v (n (0,x))).2 =
      rad (j (f (N (0,x)))) • (v (n (0,x))).1 at e
    rw [eqn, zero_smul, zero_add, he] at e
    rw [← agree]
    exact e


def pack (y : Y) (s : ℝ) : ℍ := ⟨s,y 0,y 1,y 2⟩

def view (u : Output) : W := (pack u.val.1 u.val.2.re, u.val.2.im)

lemma pack_cont : Continuous (fun w : Y × ℝ => pack w.1 w.2) := by
  let e₀ : ℍ := ⟨1,0,0,0⟩
  let e₁ : ℍ := ⟨0,1,0,0⟩
  let e₂ : ℍ := ⟨0,0,1,0⟩
  let e₃ : ℍ := ⟨0,0,0,1⟩
  have eq : (fun w : Y × ℝ => pack w.1 w.2) =
      (fun w : Y × ℝ => w.2 • e₀ + (w.1 0) • e₁ + (w.1 1) • e₂ + (w.1 2) • e₃) := by
    funext w
    apply Quaternion.ext
    · change w.2 = w.2 * 1 + w.1 0 * 0 + w.1 1 * 0 + w.1 2 * 0
      ring
    · change w.1 0 = w.2 * 0 + w.1 0 * 1 + w.1 1 * 0 + w.1 2 * 0
      ring
    · change w.1 1 = w.2 * 0 + w.1 0 * 0 + w.1 1 * 1 + w.1 2 * 0
      ring
    · change w.1 2 = w.2 * 0 + w.1 0 * 0 + w.1 1 * 0 + w.1 2 * 1
      ring
  rw [eq]
  fun_prop

lemma view_cont : Continuous view :=
  (pack_cont.comp (continuous_subtype_val.fst.prodMk
    (Complex.continuous_re.comp continuous_subtype_val.snd))).prodMk
    (Complex.continuous_im.comp continuous_subtype_val.snd)

lemma view_ne (u : Output) : view u ≠ 0 := by
  intro h
  have he : pack u.val.1 u.val.2.re = 0 := congrArg Prod.fst h
  apply u.property
  apply Prod.ext
  · funext i
    fin_cases i
    · exact congrArg QuaternionAlgebra.imI he
    · exact congrArg QuaternionAlgebra.imJ he
    · exact congrArg QuaternionAlgebra.imK he
  · exact Complex.ext (congrArg QuaternionAlgebra.re he) (congrArg Prod.snd h)

abbrev Equator := Metric.sphere (0 : X × ℝ) 1

def Q (x : X × ℝ) : ℍ := pack (P x.1) x.2

def cap (k : ℝ) (p : I × Equator) : X × ℂ :=
  ((1-p.1.val) • p.2.val.1, ((1-p.1.val) * p.2.val.2 : ℝ) + (k*p.1.val : ℝ) * Complex.I)

lemma cap_cont (k : ℝ) : Continuous (cap k) := by
  unfold cap
  fun_prop

lemma cap_ne (k : ℝ) (hk : k ≠ 0) (p : I × Equator) : cap k p ≠ 0 := by
  intro e
  have h : (cap k p).2 = 0 := congrArg Prod.snd e
  have ht : k*p.1.val = 0 := by simpa [cap] using congrArg Complex.im h
  have hz := (mul_eq_zero.mp ht).resolve_left hk
  have hx : p.2.val.1 = 0 := by simpa [cap,hz] using congrArg Prod.fst e
  have hy : p.2.val.2 = 0 := by simpa [cap,hz] using congrArg Complex.re h
  have hn := p.2.property
  rw [Metric.mem_sphere,show p.2.val = 0 from Prod.ext hx hy,dist_self] at hn
  exact zero_ne_one hn

def side (k : ℝ) (hk : k ≠ 0) (p : I × Equator) : Input := ⟨cap k p,cap_ne k hk p⟩

lemma side_const (k : ℝ) (hk : k ≠ 0) : ∃ c, ∀ x, side k hk (1,x) = c := by
  refine ⟨⟨(0,k*Complex.I),fun e => ?_⟩,?_⟩
  · have hz : (k : ℂ) * Complex.I = 0 := congrArg Prod.snd e
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero hz
  · intro x
    apply Subtype.ext
    change cap k (1,x) = _
    simp [cap]

def SingleObstruction : Prop := ¬ Contracts (fun x : Equator => Q x.val)

theorem polynomial_of_single (hs : SingleObstruction) : PolynomialObstruction := by
  rintro ⟨c,f,g,hf,hg,hfg⟩
  apply hs
  refine desuspend hfg (fun x y => Subtype.ext ((hg x).trans (hg y).symm))
    view view_cont view_ne (side 1 one_ne_zero) (side (-1) (neg_ne_zero.mpr one_ne_zero))
    ((cap_cont _).subtype_mk _) ((cap_cont _).subtype_mk _) (side_const _ _) (side_const _ _)
    ?_ ?_ ?_ _ ?_
  · intro x
    apply Subtype.ext
    simp [side,cap]
  · intro p
    simp [view,hf,side,cap,p.1.property.1]
  · intro p
    simp [view,hf,side,cap,p.1.property.1]
  · intro x
    simp [view,hf,side,cap,Q]

theorem h1_of_single (hs : SingleObstruction) : OMA.R_g_relu_minimal_width_5_3_R2.H1 :=
  h1_of_polynomial (polynomial_of_single hs)


end ReLU53Work.Clutch
end


/-!
Cochain identity in degree three. All finite calculations are checked by
kernel reduction. A monomial is stored as four decimal face numbers in
nondecreasing order. Addition is symmetric difference of sorted lists.
-/
namespace ReLU53Work.ModTwo
abbrev F := ZMod 2

lemma twice (x : F) : x + x = 0 := by
  revert x
  decide

abbrev L := List ℕ

def val (a : ℕ → F) (l : L) : F := (l.map a).sum

@[simp] lemma val_nil (a : ℕ → F) : val a [] = 0 := rfl

@[simp] lemma val_cons (a : ℕ → F) (i : ℕ) (l : L) :
    val a (i::l) = a i + val a l := by simp [val]

def aux (x : ℕ) (xs : L) (k : L → L) : L → L
  | [] => x :: xs
  | y :: ys => if Nat.ble x y then
      if Nat.beq x y then k ys else x :: k (y::ys)
    else y :: aux x xs k ys

def combine : L → L → L
  | [] => id
  | x::xs => aux x xs (combine xs)

lemma val_aux (a : ℕ → F) (x : ℕ) (xs : L) (k : L → L)
    (h : ∀ ys, val a (k ys) = val a xs + val a ys) (l : L) :
    val a (aux x xs k l) = val a (x::xs) + val a l := by
  induction l with
  | nil => simp [aux]
  | cons y ys ih =>
    rw [aux]
    split
    · split
      · rename_i he
        have e : x = y := by simpa using he
        subst y
        rw [h,val_cons,val_cons]
        calc
          _ = 0 + (val a xs + val a ys) := (zero_add _).symm
          _ = _ := by rw [← twice (a x)]; ac_rfl
      · simp only [val_cons,h,add_assoc]
    · rw [val_cons,ih,val_cons a y ys]
      ac_rfl

lemma val_combine (a : ℕ → F) (l r : L) :
    val a (combine l r) = val a l + val a r := by
  induction l generalizing r with
  | nil => simp [combine]
  | cons x xs ih => exact val_aux a x xs _ ih r

def c4 (i j k l : ℕ) := ((i * 10000 + j) * 10000 + k) * 10000 + l
def ord2 (i j : ℕ) (k : ℕ → ℕ → ℕ) := if Nat.ble i j then k i j else k j i
def mono (i j k l : ℕ) :=
  ord2 i j fun a b => ord2 k l fun c d => ord2 a c fun e f =>
    ord2 b d fun g h => ord2 f g fun u v => c4 e u v h

def mv (a : ℕ → F) (p : ℕ) : F :=
  a (p / 1000000000000) * a (p / 100000000 % 10000) * a (p / 10000 % 10000) * a (p % 10000)

lemma mv_c4 (a : ℕ → F) (i j k l : ℕ) (hj : j < 10000)
    (hk : k < 10000) (hl : l < 10000) :
    mv a (c4 i j k l) = a i * a j * a k * a l := by
  unfold mv c4
  congr 4 <;> omega

set_option maxHeartbeats 2000000 in
lemma val_mono (a : ℕ → F) (i j k l : ℕ) (hi : i < 10000) (hj : j < 10000)
    (hk : k < 10000) (hl : l < 10000) :
    mv a (mono i j k l) = a i * a j * a k * a l := by
  simp only [mono,ord2]
  split_ifs <;> rw [mv_c4 a _ _ _ _ (by assumption) (by assumption) (by assumption)] <;> ac_rfl


end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
abbrev Co3 (X : Type) := X → X → X → X → F

def cycle {X : Type} (a : Co3 X) (i j k l m : X) :=
  a j k l m + a i k l m + a i j l m + a i j k m + a i j k l = 0

def digits (a : Co3 ℕ) (p : ℕ) : F :=
  a (p / 1000 % 10) (p / 100 % 10) (p / 10 % 10) (p % 10)

def num (i j k l : ℕ) := ((i * 10 + j) * 10 + k) * 10 + l

lemma small (i j k l : ℕ) (hi : i < 10) (hj : j < 10)
    (hk : k < 10) (hl : l < 10) : num i j k l < 10000 := by unfold num; omega

lemma digits_num (a : Co3 ℕ) (i j k l : ℕ) (hi : i < 10) (hj : j < 10)
    (hk : k < 10) (hl : l < 10) : digits a (num i j k l) = a i j k l := by
  unfold digits num
  congr 1 <;> omega

def relBlock (x y z i j k l m : ℕ) : L :=
  combine (combine [mono x y z (num j k l m)] [mono x y z (num i k l m)])
    (combine [mono x y z (num i j l m)]
      (combine [mono x y z (num i j k m)] [mono x y z (num i j k l)]))

abbrev Closed3 (a : Co3 ℕ) := ∀ i j k l m, cycle a i j k l m

lemma rel_zero (a : Co3 ℕ) (ha : Closed3 a) (x y z i j k l m : ℕ)
    (hx : x < 10000) (hy : y < 10000) (hz : z < 10000)
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hl : l < 10) (hm : m < 10) :
    val (mv (digits a)) (relBlock x y z i j k l m) = 0 := by
  simp only [relBlock,val_combine,val_cons,val_nil,add_zero,
    val_mono _ x y z _ hx hy hz (small _ _ _ _ hj hk hl hm),
    val_mono _ x y z _ hx hy hz (small _ _ _ _ hi hk hl hm),
    val_mono _ x y z _ hx hy hz (small _ _ _ _ hi hj hl hm),
    val_mono _ x y z _ hx hy hz (small _ _ _ _ hi hj hk hm),
    val_mono _ x y z _ hx hy hz (small _ _ _ _ hi hj hk hl),
    digits_num a _ _ _ _ hj hk hl hm,digits_num a _ _ _ _ hi hk hl hm,
    digits_num a _ _ _ _ hi hj hl hm,digits_num a _ _ _ _ hi hj hk hm,
    digits_num a _ _ _ _ hi hj hk hl,← mul_add]
  have h := ha i j k l m
  unfold cycle at h
  simp only [add_assoc] at h ⊢
  rw [h, mul_zero]

def decode (p : ℕ) : L :=
  relBlock (p / 10000000000000 % 10000) (p / 1000000000 % 10000) (p / 100000 % 10000)
    (p / 10000 % 10) (p / 1000 % 10) (p / 100 % 10) (p / 10 % 10) (p % 10)

lemma decode_zero (a : Co3 ℕ) (ha : Closed3 a) (p : ℕ) :
    val (mv (digits a)) (decode p) = 0 :=
  rel_zero a ha _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

inductive Tree where
  | t : ℕ → Tree
  | b : Tree → Tree → Tree

def sweep (f : ℕ → L) : Tree → L
  | .t p => f p
  | .b s t => combine (sweep f s) (sweep f t)

lemma sweep_zero (a : Co3 ℕ) (ha : Closed3 a) (t : Tree) :
    val (mv (digits a)) (sweep decode t) = 0 := by
  induction t with
  | t n => exact decode_zero a ha n
  | b l r hl hr => rw [sweep,val_combine,hl,hr,zero_add]

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
def oneTerm (p : ℕ) : L :=
  [mono (p / 1000000000000 % 10000) (p / 100000000 % 10000)
    (p / 10000 % 10000) (p % 10000)]

def readTerm (a : Co3 ℕ) (p : ℕ) : F :=
  digits a (p / 1000000000000 % 10000) * digits a (p / 100000000 % 10000) *
    (digits a (p / 10000 % 10000) * digits a (p % 10000))

def readAll (a : Co3 ℕ) : Tree → F
  | .t p => readTerm a p
  | .b s t => readAll a s + readAll a t

lemma read_correct (a : Co3 ℕ) (t : Tree) :
    readAll a t = val (mv (digits a)) (sweep oneTerm t) := by
  induction t with
  | t n =>
    rw [readAll,readTerm,sweep,oneTerm,val_cons,val_nil,add_zero,
      val_mono _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),mul_assoc _ _ (digits a (n % 10000))]
  | b l r hl hr => rw [readAll,sweep,val_combine,hl,hr]

lemma vanishes (s t : Tree) (h : sweep oneTerm s = sweep decode t)
    (a : Co3 ℕ) (ha : Closed3 a) : readAll a s = 0 := by
  rw [read_correct,h,sweep_zero a ha]


end ReLU53Work.ModTwo

/- The four squares and the six-cochain correcting the Adem relation. -/
namespace ReLU53Work.ModTwo
def sq32 {X : Type} (a : X → X → X → X → F) (x0 x1 x2 x3 x4 x5 : X) : F :=
  ((a x0 x1 x2 x5 * a x2 x3 x4 x5) +
    ((a x0 x1 x4 x5 * a x1 x2 x3 x4) +
    (a x0 x3 x4 x5 * a x0 x1 x2 x3)))

def sq52 {X : Type} (a : X → X → X → X → X → X → F) (x0 x1 x2 x3 x4 x5 x6 x7 : X) : F :=
  (((((a x0 x1 x2 x5 x6 x7 * a x2 x3 x4 x5 x6 x7) +
    (a x0 x1 x2 x4 x5 x7 * a x2 x3 x4 x5 x6 x7)) +
    ((a x0 x1 x2 x3 x4 x7 * a x2 x3 x4 x5 x6 x7) +
    (a x0 x1 x4 x5 x6 x7 * a x1 x2 x3 x4 x6 x7))) +
    (((a x0 x1 x4 x5 x6 x7 * a x1 x2 x3 x4 x5 x6) +
    (a x0 x1 x3 x4 x5 x7 * a x1 x2 x3 x5 x6 x7)) +
    ((a x0 x1 x3 x4 x6 x7 * a x1 x2 x3 x4 x5 x6) +
    ((a x0 x1 x2 x3 x4 x7 * a x1 x2 x4 x5 x6 x7) +
    (a x0 x1 x2 x3 x6 x7 * a x1 x2 x3 x4 x5 x6))))) +
    ((((a x0 x3 x4 x5 x6 x7 * a x0 x1 x2 x3 x6 x7) +
    (a x0 x3 x4 x5 x6 x7 * a x0 x1 x2 x3 x5 x6)) +
    ((a x0 x3 x4 x5 x6 x7 * a x0 x1 x2 x3 x4 x5) +
    (a x0 x2 x3 x4 x5 x7 * a x0 x1 x2 x5 x6 x7))) +
    (((a x0 x2 x3 x4 x6 x7 * a x0 x1 x2 x4 x5 x6) +
    (a x0 x2 x3 x5 x6 x7 * a x0 x1 x2 x3 x4 x5)) +
    ((a x0 x1 x2 x3 x4 x7 * a x0 x1 x4 x5 x6 x7) +
    ((a x0 x1 x2 x3 x6 x7 * a x0 x1 x3 x4 x5 x6) +
    (a x0 x1 x2 x5 x6 x7 * a x0 x1 x2 x3 x4 x5))))))

def sq31 {X : Type} (a : X → X → X → X → F) (x0 x1 x2 x3 x4 : X) : F :=
  (((a x0 x1 x3 x4 * a x1 x2 x3 x4) +
    (a x0 x1 x2 x3 * a x1 x2 x3 x4)) +
    ((a x0 x2 x3 x4 * a x0 x1 x2 x4) +
    (a x0 x1 x2 x3 * a x0 x1 x3 x4)))

def sq43 {X : Type} (a : X → X → X → X → X → F) (x0 x1 x2 x3 x4 x5 x6 x7 : X) : F :=
  (((a x0 x1 x2 x3 x7 * a x3 x4 x5 x6 x7) +
    (a x0 x1 x2 x6 x7 * a x2 x3 x4 x5 x6)) +
    ((a x0 x1 x5 x6 x7 * a x1 x2 x3 x4 x5) +
    (a x0 x4 x5 x6 x7 * a x0 x1 x2 x3 x4)))

def correction {X : Type} (a : Co3 X) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  ((((((((a x0 x1 x2 x3 * a x1 x2 x3 x4) * (a x1 x2 x3 x4 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x2 x3 x4 x5) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x3 x4 x5 x6) * (a x3 x4 x5 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x2 x3) * (a x0 x1 x3 x4 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x1 x2 x3 x4 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x1 x2 x3 x4) * (a x1 x2 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x1 x2 x4 x5) * (a x2 x3 x4 x5 * a x3 x4 x5 x6))))) +
    ((((a x0 x1 x2 x3 * a x2 x3 x4 x5) * (a x2 x3 x5 x6 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x2 x3 x5 x6) * (a x3 x4 x5 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x2 x5) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x1 x2 x5 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x1 x2 x3 x4) * (a x1 x2 x3 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x0 x1 x2 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)))))) +
    (((((a x0 x1 x2 x3 * a x0 x1 x2 x4) * (a x0 x1 x3 x4 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x0 x2 x3 x4 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x1 x2 x3 x5) * (a x1 x2 x4 x5 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x1 x2 x4 x5) * (a x1 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x2 x3 x4 x6) * (a x2 x3 x5 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x2 x3 x5 x6) * (a x2 x4 x5 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x1 x2 x3 x4))))) +
    ((((a x0 x1 x2 x6 * a x2 x3 x4 x5) * (a x3 x4 x5 x6 * a x3 x4 x5 x6)) +
    (((a x0 x1 x5 x6 * a x1 x2 x3 x4) * (a x2 x3 x4 x5 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x3 * a x0 x1 x2 x3) * (a x0 x3 x4 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x1 x2 x3 x6) * (a x2 x4 x5 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x1 x2 x3 x6) * (a x2 x3 x4 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x1 x2 x3 x6) * (a x1 x2 x4 x5 * a x3 x4 x5 x6))))))) +
    ((((((a x0 x1 x2 x3 * a x0 x1 x4 x5) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x1 x2 x3 x6) * (a x1 x2 x5 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x6 * a x2 x3 x5 x6) * (a x3 x4 x5 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x3 x4 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x1 x2 x3 x4)) +
    ((a x0 x1 x5 x6 * a x1 x2 x4 x5) * (a x2 x3 x4 x5 * a x2 x3 x4 x5))) +
    (((a x0 x1 x2 x5 * a x1 x2 x3 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x4 x5) * (a x0 x1 x4 x5 * a x3 x4 x5 x6))))) +
    ((((a x0 x1 x2 x3 * a x1 x2 x3 x6) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x1 x2 x5 x6) * (a x1 x2 x5 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x4 x5 x6) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x4 x5 x6) * (a x1 x2 x5 x6 * a x2 x3 x4 x5))) +
    (((a x0 x1 x2 x5 * a x0 x1 x2 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x2 x5) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)))))) +
    (((((a x0 x1 x2 x3 * a x0 x3 x4 x5) * (a x0 x4 x5 x6 * a x1 x2 x3 x4)) +
    (((a x0 x1 x2 x6 * a x1 x2 x5 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x4 x5 * a x0 x1 x5 x6) * (a x1 x2 x3 x4 * a x2 x3 x4 x5)))) +
    ((((a x0 x1 x2 x5 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x2 x3 x4 x5)) +
    ((a x0 x1 x5 x6 * a x1 x2 x3 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x6 * a x0 x1 x2 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6))))) +
    (((((a x0 x1 x2 x3 * a x0 x1 x2 x6) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x6 * a x0 x1 x5 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6))) +
    (((a x0 x1 x5 x6 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x0 x1 x5 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x0 x1 x3 x4 * a x0 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x3 x6) * (a x1 x2 x3 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x6 * a x2 x3 x4 x5) * (a x2 x3 x5 x6 * a x2 x3 x5 x6)) +
    ((a x0 x1 x5 x6 * a x1 x2 x3 x4) * (a x1 x2 x4 x5 * a x1 x2 x4 x5)))))))) +
    (((((((a x0 x1 x2 x3 * a x0 x3 x5 x6) * (a x1 x2 x5 x6 * a x2 x3 x4 x5)) +
    (((a x0 x1 x3 x6 * a x0 x1 x4 x5) * (a x1 x2 x3 x4 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x2 x5 x6) * (a x0 x3 x4 x5 * a x2 x3 x4 x5)))) +
    ((((a x0 x1 x4 x6 * a x1 x2 x3 x4) * (a x1 x2 x3 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x5 * a x0 x1 x3 x6) * (a x2 x3 x4 x5 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x0 x1 x4 x5) * (a x0 x3 x5 x6 * a x1 x2 x3 x4)) +
    ((a x0 x1 x4 x6 * a x1 x2 x3 x4) * (a x1 x2 x5 x6 * a x2 x3 x4 x5))))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x2 x6) * (a x0 x3 x4 x6 * a x3 x4 x5 x6)) +
    (((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x0 x3 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x4 * a x0 x4 x5 x6) * (a x1 x2 x5 x6 * a x2 x3 x4 x5)))) +
    ((((a x0 x1 x2 x6 * a x0 x1 x4 x5) * (a x1 x2 x3 x4 * a x2 x3 x5 x6)) +
    ((a x0 x1 x2 x3 * a x0 x1 x2 x6) * (a x0 x3 x5 x6 * a x2 x3 x4 x5))) +
    (((a x0 x1 x2 x4 * a x0 x1 x2 x5) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x3 x6 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x3 x4 x5 x6)))))) +
    (((((a x0 x1 x2 x3 * a x0 x3 x5 x6) * (a x0 x4 x5 x6 * a x1 x2 x3 x4)) +
    (((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x0 x3 x4 x5 * a x0 x4 x5 x6)) +
    ((a x0 x1 x2 x6 * a x1 x2 x3 x6) * (a x2 x3 x5 x6 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x6 * a x1 x2 x5 x6) * (a x2 x3 x4 x5 * a x2 x3 x5 x6)) +
    ((a x0 x1 x3 x4 * a x0 x1 x4 x5) * (a x0 x4 x5 x6 * a x1 x2 x3 x4))) +
    (((a x0 x1 x4 x5 * a x0 x1 x5 x6) * (a x1 x2 x3 x4 * a x1 x2 x4 x5)) +
    ((a x0 x1 x5 x6 * a x1 x2 x4 x5) * (a x1 x2 x5 x6 * a x2 x3 x4 x5))))) +
    ((((a x0 x1 x2 x5 * a x0 x1 x3 x4) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)) +
    (((a x0 x1 x5 x6 * a x1 x2 x3 x6) * (a x1 x2 x4 x5 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x5 * a x1 x2 x5 x6) * (a x1 x2 x5 x6 * a x2 x3 x4 x5)))) +
    ((((a x0 x1 x2 x4 * a x0 x1 x5 x6) * (a x0 x4 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x2 x6 * a x0 x1 x2 x6) * (a x2 x3 x4 x5 * a x2 x3 x5 x6))) +
    (((a x0 x1 x3 x4 * a x0 x4 x5 x6) * (a x0 x4 x5 x6 * a x1 x2 x3 x4)) +
    ((a x0 x1 x2 x4 * a x0 x1 x2 x6) * (a x0 x4 x5 x6 * a x2 x3 x4 x5))))))) +
    ((((((a x0 x1 x2 x6 * a x0 x1 x5 x6) * (a x2 x3 x4 x5 * a x2 x3 x5 x6)) +
    (((a x0 x1 x5 x6 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x1 x2 x4 x5)) +
    ((a x0 x1 x2 x6 * a x0 x4 x5 x6) * (a x1 x2 x3 x4 * a x2 x3 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x3 x6) * (a x0 x3 x4 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x4 * a x0 x1 x2 x4) * (a x0 x2 x3 x4 * a x0 x4 x5 x6))) +
    (((a x0 x1 x2 x6 * a x2 x3 x4 x6) * (a x2 x3 x4 x6 * a x2 x4 x5 x6)) +
    ((a x0 x1 x5 x6 * a x1 x2 x3 x5) * (a x1 x2 x3 x5 * a x1 x3 x4 x5))))) +
    ((((a x0 x1 x4 x5 * a x0 x1 x4 x5) * (a x0 x4 x5 x6 * a x1 x2 x3 x4)) +
    (((a x0 x1 x5 x6 * a x1 x2 x5 x6) * (a x1 x2 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x3 x6 * a x0 x1 x5 x6) * (a x1 x2 x3 x5 * a x3 x4 x5 x6)))) +
    ((((a x0 x1 x2 x3 * a x0 x1 x2 x6) * (a x0 x3 x4 x6 * a x2 x4 x5 x6)) +
    ((a x0 x1 x2 x4 * a x0 x2 x3 x6) * (a x0 x4 x5 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x2 x3 * a x0 x1 x3 x4) * (a x0 x3 x5 x6 * a x0 x4 x5 x6)) +
    ((a x0 x1 x2 x6 * a x0 x1 x3 x6) * (a x2 x3 x5 x6 * a x3 x4 x5 x6)))))) +
    (((((a x0 x1 x2 x3 * a x0 x1 x5 x6) * (a x0 x3 x4 x6 * a x1 x2 x4 x5)) +
    (((a x0 x1 x2 x5 * a x0 x1 x5 x6) * (a x0 x1 x5 x6 * a x2 x3 x4 x5)) +
    ((a x0 x1 x4 x5 * a x0 x1 x5 x6) * (a x0 x1 x5 x6 * a x1 x2 x3 x4)))) +
    ((((a x0 x1 x2 x3 * a x0 x3 x4 x5) * (a x0 x3 x4 x5 * a x0 x3 x5 x6)) +
    ((a x0 x1 x3 x6 * a x1 x2 x3 x6) * (a x1 x2 x3 x6 * a x3 x4 x5 x6))) +
    (((a x0 x1 x4 x6 * a x1 x2 x3 x4) * (a x1 x4 x5 x6 * a x1 x4 x5 x6)) +
    ((a x0 x1 x2 x4 * a x0 x2 x3 x4) * (a x0 x4 x5 x6 * a x0 x4 x5 x6))))) +
    (((((a x0 x1 x2 x6 * a x0 x1 x2 x6) * (a x2 x3 x4 x6 * a x2 x4 x5 x6)) +
    ((a x0 x1 x2 x6 * a x0 x1 x5 x6) * (a x1 x2 x4 x5 * a x2 x3 x4 x6))) +
    (((a x0 x1 x3 x4 * a x0 x1 x5 x6) * (a x0 x4 x5 x6 * a x1 x2 x3 x5)) +
    ((a x0 x1 x2 x6 * a x0 x1 x3 x4) * (a x0 x4 x5 x6 * a x2 x3 x5 x6)))) +
    ((((a x0 x1 x5 x6 * a x0 x1 x5 x6) * (a x0 x4 x5 x6 * a x1 x2 x3 x4)) +
    ((a x0 x1 x2 x3 * a x0 x3 x4 x6) * (a x0 x4 x5 x6 * a x0 x4 x5 x6))) +
    (((a x0 x1 x2 x6 * a x0 x1 x2 x6) * (a x0 x2 x3 x6 * a x3 x4 x5 x6)) +
    ((a x0 x1 x2 x6 * a x0 x1 x2 x6) * (a x0 x2 x5 x6 * a x2 x3 x4 x5)))))))))

def boundary6 {X : Type} (e : X → X → X → X → X → X → X → F) (x0 x1 x2 x3 x4 x5 x6 x7 : X) : F :=
  (((e x1 x2 x3 x4 x5 x6 x7 +
    e x0 x2 x3 x4 x5 x6 x7) +
    (e x0 x1 x3 x4 x5 x6 x7 +
    e x0 x1 x2 x4 x5 x6 x7)) +
    ((e x0 x1 x2 x3 x5 x6 x7 +
    e x0 x1 x2 x3 x4 x6 x7) +
    (e x0 x1 x2 x3 x4 x5 x7 +
    e x0 x1 x2 x3 x4 x5 x6)))

set_option maxHeartbeats 10000000 in
def expression : Tree :=
  (.b (.b (.b (.b (.b (.b (.b (.b (.b (.b (.t 1234234523454567) (.b (.t 1234345634564567) (.t 1234456745674567))) (.b (.b (.t 1234123412454567) (.t 1234124523454567)) (.b (.t 1234234523564567) (.t 1234235634564567)))) (.b (.b (.t 1234345634674567) (.b (.t 1234346745674567) (.t 1234123634564567))) (.b (.b (.t 1234236734564567) (.t 1234234523474567)) (.b (.t 1234123734564567) (.t 1234126734564567))))) (.b (.b (.b (.t 1234123512454567) (.b (.t 1234124513454567) (.t 1234234623564567))) (.b (.b (.t 1234235624564567) (.t 1234345734674567)) (.b (.t 1234346735674567) (.t 1234156723452345)))) (.b (.b (.t 1237345645674567) (.b (.t 1267234534563456) (.t 1234123414574567))) (.b (.b (.t 1234124523474567) (.t 1234234735674567)) (.b (.t 1234234734574567) (.t 1234234723564567)))))) (.b (.b (.b (.b (.t 1234125623474567) (.b (.t 1234234723674567) (.t 1237346745674567))) (.b (.b (.t 1245156723452345) (.t 1267235634563456)) (.b (.t 1236234734564567) (.t 1234125612564567)))) (.b (.b (.t 1234234723474567) (.b (.t 1234236723674567) (.t 1234126723474567))) (.b (.b (.t 1234156723474567) (.t 1234156723673456)) (.b (.t 1236123734564567) (.t 1234123615673456))))) (.b (.b (.b (.t 1234145615672345) (.b (.t 1237236734564567) (.t 1256126723453456))) (.b (.b (.t 1236156723453456) (.t 1267234734564567)) (.b (.t 1234126715673456) (.t 1237123734564567)))) (.b (.b (.b (.t 1234123715673456) (.t 1237126734564567)) (.b (.t 1267156723453456) (.t 1234126712674567))) (.b (.b (.t 1234124512451567) (.t 1234124723474567)) (.b (.t 1237345634673467) (.t 1267234523562356))))))) (.b (.b (.b (.b (.b (.t 1234146723673456) (.b (.t 1247125623454567) (.t 1234136714563456))) (.b (.b (.t 1257234523474567) (.t 1236124734564567)) (.b (.t 1234125614672345) (.t 1257234523673456)))) (.b (.b (.t 1234123714574567) (.b (.t 1234126714673456) (.t 1235156723673456))) (.b (.b (.t 1237125623453467) (.t 1234123714673456)) (.b (.t 1235123615673456) (.t 1247156723454567))))) (.b (.b (.b (.t 1234146715672345) (.b (.t 1234124514561567) (.t 1237234734674567))) (.b (.b (.t 1237236734563467) (.t 1245125615672345)) (.b (.t 1256126723452356) (.t 1267235623673456)))) (.b (.b (.t 1236124515673456) (.b (.t 1267234723564567) (.t 1236236723673456))) (.b (.b (.t 1235126715673456) (.t 1237123734563467)) (.b (.t 1245156715672345) (.t 1235123715673456)))))) (.b (.b (.b (.b (.t 1237126734563467) (.b (.t 1267156723452356) (.t 1237156723453467))) (.b (.b (.t 1234124714574567) (.t 1235123513451567)) (.b (.t 1237345734573567) (.t 1267234623462456)))) (.b (.b (.t 1256125615672345) (.b (.t 1267236723673456) (.t 1247126723464567))) (.b (.b (.t 1234123714573567) (.t 1235134715674567)) (.b (.t 1234124514671567) (.t 1237124734674567))))) (.b (.b (.b (.t 1234126714572356) (.b (.t 1236126712673456) (.t 1256126712672345))) (.b (.b (.t 1234145614561467) (.t 1247234723474567)) (.b (.t 1257234525672567) (.t 1235134515671567)))) (.b (.b (.b (.t 1237123734573567) (.t 1237126723563457)) (.b (.t 1245126715672346) (.t 1237124515673467))) (.b (.b (.t 1267126715672345) (.t 1234145715671567)) (.b (.t 1237123713474567) (.t 1237123713673456)))))))) (.b (.b (.b (.b (.b (.b (.t 234234523454567) (.b (.t 234345634564567) (.t 234456745674567))) (.b (.b (.t 234023402454567) (.t 234024523454567)) (.b (.t 234234523564567) (.t 234235634564567)))) (.b (.b (.t 234345634674567) (.b (.t 234346745674567) (.t 234023634564567))) (.b (.b (.t 234236734564567) (.t 234234523474567)) (.b (.t 234023734564567) (.t 234026734564567))))) (.b (.b (.b (.t 234023502454567) (.b (.t 234024503454567) (.t 234234623564567))) (.b (.b (.t 234235624564567) (.t 234345734674567)) (.b (.t 234346735674567) (.t 234056723452345)))) (.b (.b (.t 237345645674567) (.b (.t 267234534563456) (.t 234023404574567))) (.b (.b (.t 234024523474567) (.t 234234735674567)) (.b (.t 234234734574567) (.t 234234723564567)))))) (.b (.b (.b (.b (.t 234025623474567) (.b (.t 234234723674567) (.t 237346745674567))) (.b (.b (.t 245056723452345) (.t 267235634563456)) (.b (.t 236234734564567) (.t 234025602564567)))) (.b (.b (.t 234234723474567) (.b (.t 234236723674567) (.t 234026723474567))) (.b (.b (.t 234056723474567) (.t 234056723673456)) (.b (.t 236023734564567) (.t 234023605673456))))) (.b (.b (.b (.t 234045605672345) (.b (.t 237236734564567) (.t 256026723453456))) (.b (.b (.t 236056723453456) (.t 267234734564567)) (.b (.t 234026705673456) (.t 237023734564567)))) (.b (.b (.b (.t 234023705673456) (.t 237026734564567)) (.b (.t 267056723453456) (.t 234026702674567))) (.b (.b (.t 234024502450567) (.t 234024723474567)) (.b (.t 237345634673467) (.t 267234523562356))))))) (.b (.b (.b (.b (.b (.t 234046723673456) (.b (.t 247025623454567) (.t 234036704563456))) (.b (.b (.t 257234523474567) (.t 236024734564567)) (.b (.t 234025604672345) (.t 257234523673456)))) (.b (.b (.t 234023704574567) (.b (.t 234026704673456) (.t 235056723673456))) (.b (.b (.t 237025623453467) (.t 234023704673456)) (.b (.t 235023605673456) (.t 247056723454567))))) (.b (.b (.b (.t 234046705672345) (.b (.t 234024504560567) (.t 237234734674567))) (.b (.b (.t 237236734563467) (.t 245025605672345)) (.b (.t 256026723452356) (.t 267235623673456)))) (.b (.b (.t 236024505673456) (.b (.t 267234723564567) (.t 236236723673456))) (.b (.b (.t 235026705673456) (.t 237023734563467)) (.b (.t 245056705672345) (.t 235023705673456)))))) (.b (.b (.b (.b (.t 237026734563467) (.b (.t 267056723452356) (.t 237056723453467))) (.b (.b (.t 234024704574567) (.t 235023503450567)) (.b (.t 237345734573567) (.t 267234623462456)))) (.b (.b (.t 256025605672345) (.b (.t 267236723673456) (.t 247026723464567))) (.b (.b (.t 234023704573567) (.t 235034705674567)) (.b (.t 234024504670567) (.t 237024734674567))))) (.b (.b (.b (.t 234026704572356) (.b (.t 236026702673456) (.t 256026702672345))) (.b (.b (.t 234045604560467) (.t 247234723474567)) (.b (.t 257234525672567) (.t 235034505670567)))) (.b (.b (.b (.t 237023734573567) (.t 237026723563457)) (.b (.t 245026705672346) (.t 237024505673467))) (.b (.b (.t 267026705672345) (.t 234045705670567)) (.b (.t 237023703474567) (.t 237023703673456))))))))) (.b (.b (.b (.b (.b (.b (.b (.t 134134513454567) (.b (.t 134345634564567) (.t 134456745674567))) (.b (.b (.t 134013401454567) (.t 134014513454567)) (.b (.t 134134513564567) (.t 134135634564567)))) (.b (.b (.t 134345634674567) (.b (.t 134346745674567) (.t 134013634564567))) (.b (.b (.t 134136734564567) (.t 134134513474567)) (.b (.t 134013734564567) (.t 134016734564567))))) (.b (.b (.b (.t 134013501454567) (.b (.t 134014503454567) (.t 134134613564567))) (.b (.b (.t 134135614564567) (.t 134345734674567)) (.b (.t 134346735674567) (.t 134056713451345)))) (.b (.b (.t 137345645674567) (.b (.t 167134534563456) (.t 134013404574567))) (.b (.b (.t 134014513474567) (.t 134134735674567)) (.b (.t 134134734574567) (.t 134134713564567)))))) (.b (.b (.b (.b (.t 134015613474567) (.b (.t 134134713674567) (.t 137346745674567))) (.b (.b (.t 145056713451345) (.t 167135634563456)) (.b (.t 136134734564567) (.t 134015601564567)))) (.b (.b (.t 134134713474567) (.b (.t 134136713674567) (.t 134016713474567))) (.b (.b (.t 134056713474567) (.t 134056713673456)) (.b (.t 136013734564567) (.t 134013605673456))))) (.b (.b (.b (.t 134045605671345) (.b (.t 137136734564567) (.t 156016713453456))) (.b (.b (.t 136056713453456) (.t 167134734564567)) (.b (.t 134016705673456) (.t 137013734564567)))) (.b (.b (.b (.t 134013705673456) (.t 137016734564567)) (.b (.t 167056713453456) (.t 134016701674567))) (.b (.b (.t 134014501450567) (.t 134014713474567)) (.b (.t 137345634673467) (.t 167134513561356))))))) (.b (.b (.b (.b (.b (.t 134046713673456) (.b (.t 147015613454567) (.t 134036704563456))) (.b (.b (.t 157134513474567) (.t 136014734564567)) (.b (.t 134015604671345) (.t 157134513673456)))) (.b (.b (.t 134013704574567) (.b (.t 134016704673456) (.t 135056713673456))) (.b (.b (.t 137015613453467) (.t 134013704673456)) (.b (.t 135013605673456) (.t 147056713454567))))) (.b (.b (.b (.t 134046705671345) (.b (.t 134014504560567) (.t 137134734674567))) (.b (.b (.t 137136734563467) (.t 145015605671345)) (.b (.t 156016713451356) (.t 167135613673456)))) (.b (.b (.t 136014505673456) (.b (.t 167134713564567) (.t 136136713673456))) (.b (.b (.t 135016705673456) (.t 137013734563467)) (.b (.t 145056705671345) (.t 135013705673456)))))) (.b (.b (.b (.b (.t 137016734563467) (.b (.t 167056713451356) (.t 137056713453467))) (.b (.b (.t 134014704574567) (.t 135013503450567)) (.b (.t 137345734573567) (.t 167134613461456)))) (.b (.b (.t 156015605671345) (.b (.t 167136713673456) (.t 147016713464567))) (.b (.b (.t 134013704573567) (.t 135034705674567)) (.b (.t 134014504670567) (.t 137014734674567))))) (.b (.b (.b (.t 134016704571356) (.b (.t 136016701673456) (.t 156016701671345))) (.b (.b (.t 134045604560467) (.t 147134713474567)) (.b (.t 157134515671567) (.t 135034505670567)))) (.b (.b (.b (.t 137013734573567) (.t 137016713563457)) (.b (.t 145016705671346) (.t 137014505673467))) (.b (.b (.t 167016705671345) (.t 134045705670567)) (.b (.t 137013703474567) (.t 137013703673456)))))))) (.b (.b (.b (.b (.b (.b (.t 124124512454567) (.b (.t 124245624564567) (.t 124456745674567))) (.b (.b (.t 124012401454567) (.t 124014512454567)) (.b (.t 124124512564567) (.t 124125624564567)))) (.b (.b (.t 124245624674567) (.b (.t 124246745674567) (.t 124012624564567))) (.b (.b (.t 124126724564567) (.t 124124512474567)) (.b (.t 124012724564567) (.t 124016724564567))))) (.b (.b (.b (.t 124012501454567) (.b (.t 124014502454567) (.t 124124612564567))) (.b (.b (.t 124125614564567) (.t 124245724674567)) (.b (.t 124246725674567) (.t 124056712451245)))) (.b (.b (.t 127245645674567) (.b (.t 167124524562456) (.t 124012404574567))) (.b (.b (.t 124014512474567) (.t 124124725674567)) (.b (.t 124124724574567) (.t 124124712564567)))))) (.b (.b (.b (.b (.t 124015612474567) (.b (.t 124124712674567) (.t 127246745674567))) (.b (.b (.t 145056712451245) (.t 167125624562456)) (.b (.t 126124724564567) (.t 124015601564567)))) (.b (.b (.t 124124712474567) (.b (.t 124126712674567) (.t 124016712474567))) (.b (.b (.t 124056712474567) (.t 124056712672456)) (.b (.t 126012724564567) (.t 124012605672456))))) (.b (.b (.b (.t 124045605671245) (.b (.t 127126724564567) (.t 156016712452456))) (.b (.b (.t 126056712452456) (.t 167124724564567)) (.b (.t 124016705672456) (.t 127012724564567)))) (.b (.b (.b (.t 124012705672456) (.t 127016724564567)) (.b (.t 167056712452456) (.t 124016701674567))) (.b (.b (.t 124014501450567) (.t 124014712474567)) (.b (.t 127245624672467) (.t 167124512561256))))))) (.b (.b (.b (.b (.b (.t 124046712672456) (.b (.t 147015612454567) (.t 124026704562456))) (.b (.b (.t 157124512474567) (.t 126014724564567)) (.b (.t 124015604671245) (.t 157124512672456)))) (.b (.b (.t 124012704574567) (.b (.t 124016704672456) (.t 125056712672456))) (.b (.b (.t 127015612452467) (.t 124012704672456)) (.b (.t 125012605672456) (.t 147056712454567))))) (.b (.b (.b (.t 124046705671245) (.b (.t 124014504560567) (.t 127124724674567))) (.b (.b (.t 127126724562467) (.t 145015605671245)) (.b (.t 156016712451256) (.t 167125612672456)))) (.b (.b (.t 126014505672456) (.b (.t 167124712564567) (.t 126126712672456))) (.b (.b (.t 125016705672456) (.t 127012724562467)) (.b (.t 145056705671245) (.t 125012705672456)))))) (.b (.b (.b (.b (.t 127016724562467) (.b (.t 167056712451256) (.t 127056712452467))) (.b (.b (.t 124014704574567) (.t 125012502450567)) (.b (.t 127245724572567) (.t 167124612461456)))) (.b (.b (.t 156015605671245) (.b (.t 167126712672456) (.t 147016712464567))) (.b (.b (.t 124012704572567) (.t 125024705674567)) (.b (.t 124014504670567) (.t 127014724674567))))) (.b (.b (.b (.t 124016704571256) (.b (.t 126016701672456) (.t 156016701671245))) (.b (.b (.t 124045604560467) (.t 147124712474567)) (.b (.t 157124515671567) (.t 125024505670567)))) (.b (.b (.b (.t 127012724572567) (.t 127016712562457)) (.b (.t 145016705671246) (.t 127014505672467))) (.b (.b (.t 167016705671245) (.t 124045705670567)) (.b (.t 127012702474567) (.t 127012702672456)))))))))) (.b (.b (.b (.b (.b (.b (.b (.b (.t 123123512353567) (.b (.t 123235623563567) (.t 123356735673567))) (.b (.b (.t 123012301353567) (.t 123013512353567)) (.b (.t 123123512563567) (.t 123125623563567)))) (.b (.b (.t 123235623673567) (.b (.t 123236735673567) (.t 123012623563567))) (.b (.b (.t 123126723563567) (.t 123123512373567)) (.b (.t 123012723563567) (.t 123016723563567))))) (.b (.b (.b (.t 123012501353567) (.b (.t 123013502353567) (.t 123123612563567))) (.b (.b (.t 123125613563567) (.t 123235723673567)) (.b (.t 123236725673567) (.t 123056712351235)))) (.b (.b (.t 127235635673567) (.b (.t 167123523562356) (.t 123012303573567))) (.b (.b (.t 123013512373567) (.t 123123725673567)) (.b (.t 123123723573567) (.t 123123712563567)))))) (.b (.b (.b (.b (.t 123015612373567) (.b (.t 123123712673567) (.t 127236735673567))) (.b (.b (.t 135056712351235) (.t 167125623562356)) (.b (.t 126123723563567) (.t 123015601563567)))) (.b (.b (.t 123123712373567) (.b (.t 123126712673567) (.t 123016712373567))) (.b (.b (.t 123056712373567) (.t 123056712672356)) (.b (.t 126012723563567) (.t 123012605672356))))) (.b (.b (.b (.t 123035605671235) (.b (.t 127126723563567) (.t 156016712352356))) (.b (.b (.t 126056712352356) (.t 167123723563567)) (.b (.t 123016705672356) (.t 127012723563567)))) (.b (.b (.b (.t 123012705672356) (.t 127016723563567)) (.b (.t 167056712352356) (.t 123016701673567))) (.b (.b (.t 123013501350567) (.t 123013712373567)) (.b (.t 127235623672367) (.t 167123512561256))))))) (.b (.b (.b (.b (.b (.t 123036712672356) (.b (.t 137015612353567) (.t 123026703562356))) (.b (.b (.t 157123512373567) (.t 126013723563567)) (.b (.t 123015603671235) (.t 157123512672356)))) (.b (.b (.t 123012703573567) (.b (.t 123016703672356) (.t 125056712672356))) (.b (.b (.t 127015612352367) (.t 123012703672356)) (.b (.t 125012605672356) (.t 137056712353567))))) (.b (.b (.b (.t 123036705671235) (.b (.t 123013503560567) (.t 127123723673567))) (.b (.b (.t 127126723562367) (.t 135015605671235)) (.b (.t 156016712351256) (.t 167125612672356)))) (.b (.b (.t 126013505672356) (.b (.t 167123712563567) (.t 126126712672356))) (.b (.b (.t 125016705672356) (.t 127012723562367)) (.b (.t 135056705671235) (.t 125012705672356)))))) (.b (.b (.b (.b (.t 127016723562367) (.b (.t 167056712351256) (.t 127056712352367))) (.b (.b (.t 123013703573567) (.t 125012502350567)) (.b (.t 127235723572567) (.t 167123612361356)))) (.b (.b (.t 156015605671235) (.b (.t 167126712672356) (.t 137016712363567))) (.b (.b (.t 123012703572567) (.t 125023705673567)) (.b (.t 123013503670567) (.t 127013723673567))))) (.b (.b (.b (.t 123016703571256) (.b (.t 126016701672356) (.t 156016701671235))) (.b (.b (.t 123035603560367) (.t 137123712373567)) (.b (.t 157123515671567) (.t 125023505670567)))) (.b (.b (.b (.t 127012723572567) (.t 127016712562357)) (.b (.t 135016705671236) (.t 127013505672367))) (.b (.b (.t 167016705671235) (.t 123035705670567)) (.b (.t 127012702373567) (.t 127012702672356)))))))) (.b (.b (.b (.b (.b (.b (.t 123123412343467) (.b (.t 123234623463467) (.t 123346734673467))) (.b (.b (.t 123012301343467) (.t 123013412343467)) (.b (.t 123123412463467) (.t 123124623463467)))) (.b (.b (.t 123234623673467) (.b (.t 123236734673467) (.t 123012623463467))) (.b (.b (.t 123126723463467) (.t 123123412373467)) (.b (.t 123012723463467) (.t 123016723463467))))) (.b (.b (.b (.t 123012401343467) (.b (.t 123013402343467) (.t 123123612463467))) (.b (.b (.t 123124613463467) (.t 123234723673467)) (.b (.t 123236724673467) (.t 123046712341234)))) (.b (.b (.t 127234634673467) (.b (.t 167123423462346) (.t 123012303473467))) (.b (.b (.t 123013412373467) (.t 123123724673467)) (.b (.t 123123723473467) (.t 123123712463467)))))) (.b (.b (.b (.b (.t 123014612373467) (.b (.t 123123712673467) (.t 127236734673467))) (.b (.b (.t 134046712341234) (.t 167124623462346)) (.b (.t 126123723463467) (.t 123014601463467)))) (.b (.b (.t 123123712373467) (.b (.t 123126712673467) (.t 123016712373467))) (.b (.b (.t 123046712373467) (.t 123046712672346)) (.b (.t 126012723463467) (.t 123012604672346))))) (.b (.b (.b (.t 123034604671234) (.b (.t 127126723463467) (.t 146016712342346))) (.b (.b (.t 126046712342346) (.t 167123723463467)) (.b (.t 123016704672346) (.t 127012723463467)))) (.b (.b (.b (.t 123012704672346) (.t 127016723463467)) (.b (.t 167046712342346) (.t 123016701673467))) (.b (.b (.t 123013401340467) (.t 123013712373467)) (.b (.t 127234623672367) (.t 167123412461246))))))) (.b (.b (.b (.b (.b (.t 123036712672346) (.b (.t 137014612343467) (.t 123026703462346))) (.b (.b (.t 147123412373467) (.t 126013723463467)) (.b (.t 123014603671234) (.t 147123412672346)))) (.b (.b (.t 123012703473467) (.b (.t 123016703672346) (.t 124046712672346))) (.b (.b (.t 127014612342367) (.t 123012703672346)) (.b (.t 124012604672346) (.t 137046712343467))))) (.b (.b (.b (.t 123036704671234) (.b (.t 123013403460467) (.t 127123723673467))) (.b (.b (.t 127126723462367) (.t 134014604671234)) (.b (.t 146016712341246) (.t 167124612672346)))) (.b (.b (.t 126013404672346) (.b (.t 167123712463467) (.t 126126712672346))) (.b (.b (.t 124016704672346) (.t 127012723462367)) (.b (.t 134046704671234) (.t 124012704672346)))))) (.b (.b (.b (.b (.t 127016723462367) (.b (.t 167046712341246) (.t 127046712342367))) (.b (.b (.t 123013703473467) (.t 124012402340467)) (.b (.t 127234723472467) (.t 167123612361346)))) (.b (.b (.t 146014604671234) (.b (.t 167126712672346) (.t 137016712363467))) (.b (.b (.t 123012703472467) (.t 124023704673467)) (.b (.t 123013403670467) (.t 127013723673467))))) (.b (.b (.b (.t 123016703471246) (.b (.t 126016701672346) (.t 146016701671234))) (.b (.b (.t 123034603460367) (.t 137123712373467)) (.b (.t 147123414671467) (.t 124023404670467)))) (.b (.b (.b (.t 127012723472467) (.t 127016712462347)) (.b (.t 134016704671236) (.t 127013404672367))) (.b (.b (.t 167016704671234) (.t 123034704670467)) (.b (.t 127012702373467) (.t 127012702672346))))))))) (.b (.b (.b (.b (.b (.b (.b (.t 123123412343457) (.b (.t 123234523453457) (.t 123345734573457))) (.b (.b (.t 123012301343457) (.t 123013412343457)) (.b (.t 123123412453457) (.t 123124523453457)))) (.b (.b (.t 123234523573457) (.b (.t 123235734573457) (.t 123012523453457))) (.b (.b (.t 123125723453457) (.t 123123412373457)) (.b (.t 123012723453457) (.t 123015723453457))))) (.b (.b (.b (.t 123012401343457) (.b (.t 123013402343457) (.t 123123512453457))) (.b (.b (.t 123124513453457) (.t 123234723573457)) (.b (.t 123235724573457) (.t 123045712341234)))) (.b (.b (.t 127234534573457) (.b (.t 157123423452345) (.t 123012303473457))) (.b (.b (.t 123013412373457) (.t 123123724573457)) (.b (.t 123123723473457) (.t 123123712453457)))))) (.b (.b (.b (.b (.t 123014512373457) (.b (.t 123123712573457) (.t 127235734573457))) (.b (.b (.t 134045712341234) (.t 157124523452345)) (.b (.t 125123723453457) (.t 123014501453457)))) (.b (.b (.t 123123712373457) (.b (.t 123125712573457) (.t 123015712373457))) (.b (.b (.t 123045712373457) (.t 123045712572345)) (.b (.t 125012723453457) (.t 123012504572345))))) (.b (.b (.b (.t 123034504571234) (.b (.t 127125723453457) (.t 145015712342345))) (.b (.b (.t 125045712342345) (.t 157123723453457)) (.b (.t 123015704572345) (.t 127012723453457)))) (.b (.b (.b (.t 123012704572345) (.t 127015723453457)) (.b (.t 157045712342345) (.t 123015701573457))) (.b (.b (.t 123013401340457) (.t 123013712373457)) (.b (.t 127234523572357) (.t 157123412451245))))))) (.b (.b (.b (.b (.b (.t 123035712572345) (.b (.t 137014512343457) (.t 123025703452345))) (.b (.b (.t 147123412373457) (.t 125013723453457)) (.b (.t 123014503571234) (.t 147123412572345)))) (.b (.b (.t 123012703473457) (.b (.t 123015703572345) (.t 124045712572345))) (.b (.b (.t 127014512342357) (.t 123012703572345)) (.b (.t 124012504572345) (.t 137045712343457))))) (.b (.b (.b (.t 123035704571234) (.b (.t 123013403450457) (.t 127123723573457))) (.b (.b (.t 127125723452357) (.t 134014504571234)) (.b (.t 145015712341245) (.t 157124512572345)))) (.b (.b (.t 125013404572345) (.b (.t 157123712453457) (.t 125125712572345))) (.b (.b (.t 124015704572345) (.t 127012723452357)) (.b (.t 134045704571234) (.t 124012704572345)))))) (.b (.b (.b (.b (.t 127015723452357) (.b (.t 157045712341245) (.t 127045712342357))) (.b (.b (.t 123013703473457) (.t 124012402340457)) (.b (.t 127234723472457) (.t 157123512351345)))) (.b (.b (.t 145014504571234) (.b (.t 157125712572345) (.t 137015712353457))) (.b (.b (.t 123012703472457) (.t 124023704573457)) (.b (.t 123013403570457) (.t 127013723573457))))) (.b (.b (.b (.t 123015703471245) (.b (.t 125015701572345) (.t 145015701571234))) (.b (.b (.t 123034503450357) (.t 137123712373457)) (.b (.t 147123414571457) (.t 124023404570457)))) (.b (.b (.b (.t 127012723472457) (.t 127015712452347)) (.b (.t 134015704571235) (.t 127013404572357))) (.b (.b (.t 157015704571234) (.t 123034704570457)) (.b (.t 127012702373457) (.t 127012702572345)))))))) (.b (.b (.b (.b (.b (.b (.t 123123412343456) (.b (.t 123234523453456) (.t 123345634563456))) (.b (.b (.t 123012301343456) (.t 123013412343456)) (.b (.t 123123412453456) (.t 123124523453456)))) (.b (.b (.t 123234523563456) (.b (.t 123235634563456) (.t 123012523453456))) (.b (.b (.t 123125623453456) (.t 123123412363456)) (.b (.t 123012623453456) (.t 123015623453456))))) (.b (.b (.b (.t 123012401343456) (.b (.t 123013402343456) (.t 123123512453456))) (.b (.b (.t 123124513453456) (.t 123234623563456)) (.b (.t 123235624563456) (.t 123045612341234)))) (.b (.b (.t 126234534563456) (.b (.t 156123423452345) (.t 123012303463456))) (.b (.b (.t 123013412363456) (.t 123123624563456)) (.b (.t 123123623463456) (.t 123123612453456)))))) (.b (.b (.b (.b (.t 123014512363456) (.b (.t 123123612563456) (.t 126235634563456))) (.b (.b (.t 134045612341234) (.t 156124523452345)) (.b (.t 125123623453456) (.t 123014501453456)))) (.b (.b (.t 123123612363456) (.b (.t 123125612563456) (.t 123015612363456))) (.b (.b (.t 123045612363456) (.t 123045612562345)) (.b (.t 125012623453456) (.t 123012504562345))))) (.b (.b (.b (.t 123034504561234) (.b (.t 126125623453456) (.t 145015612342345))) (.b (.b (.t 125045612342345) (.t 156123623453456)) (.b (.t 123015604562345) (.t 126012623453456)))) (.b (.b (.b (.t 123012604562345) (.t 126015623453456)) (.b (.t 156045612342345) (.t 123015601563456))) (.b (.b (.t 123013401340456) (.t 123013612363456)) (.b (.t 126234523562356) (.t 156123412451245))))))) (.b (.b (.b (.b (.b (.t 123035612562345) (.b (.t 136014512343456) (.t 123025603452345))) (.b (.b (.t 146123412363456) (.t 125013623453456)) (.b (.t 123014503561234) (.t 146123412562345)))) (.b (.b (.t 123012603463456) (.b (.t 123015603562345) (.t 124045612562345))) (.b (.b (.t 126014512342356) (.t 123012603562345)) (.b (.t 124012504562345) (.t 136045612343456))))) (.b (.b (.b (.t 123035604561234) (.b (.t 123013403450456) (.t 126123623563456))) (.b (.b (.t 126125623452356) (.t 134014504561234)) (.b (.t 145015612341245) (.t 156124512562345)))) (.b (.b (.t 125013404562345) (.b (.t 156123612453456) (.t 125125612562345))) (.b (.b (.t 124015604562345) (.t 126012623452356)) (.b (.t 134045604561234) (.t 124012604562345)))))) (.b (.b (.b (.b (.t 126015623452356) (.b (.t 156045612341245) (.t 126045612342356))) (.b (.b (.t 123013603463456) (.t 124012402340456)) (.b (.t 126234623462456) (.t 156123512351345)))) (.b (.b (.t 145014504561234) (.b (.t 156125612562345) (.t 136015612353456))) (.b (.b (.t 123012603462456) (.t 124023604563456)) (.b (.t 123013403560456) (.t 126013623563456))))) (.b (.b (.b (.t 123015603461245) (.b (.t 125015601562345) (.t 145015601561234))) (.b (.b (.t 123034503450356) (.t 136123612363456)) (.b (.t 146123414561456) (.t 124023404560456)))) (.b (.b (.b (.t 126012623462456) (.t 126015612452346)) (.b (.t 134015604561235) (.t 126013404562356))) (.b (.b (.t 156015604561234) (.t 123034604560456)) (.b (.t 126012602363456) (.t 126012602562345))))))))))) (.b (.b (.b (.b (.b (.b (.b (.t 127256723474567) (.b (.t 167125623474567) (.t 567012523474567))) (.b (.b (.t 127256723673456) (.b (.t 167125623673456) (.t 567012523673456))) (.b (.t 127256725672345) (.b (.t 167125625672345) (.t 567012525672345))))) (.b (.b (.t 127245723474567) (.b (.t 157124523474567) (.t 457012423474567))) (.b (.b (.t 127245723673456) (.b (.t 157124523673456) (.t 457012423673456))) (.b (.t 127245725672345) (.b (.t 157124525672345) (.t 457012425672345)))))) (.b (.b (.b (.t 127234723474567) (.b (.t 147123423474567) (.t 347012323474567))) (.b (.b (.t 127234723673456) (.b (.t 147123423673456) (.t 347012323673456))) (.b (.t 127234725672345) (.b (.t 147123425672345) (.t 347012325672345))))) (.b (.b (.t 147456712373467) (.b (.t 167145612373467) (.t 567014512373467))) (.b (.b (.t 147456712672346) (.b (.t 167145612672346) (.t 567014512672346))) (.b (.t 147456714671234) (.b (.t 167145614671234) (.t 567014514671234))))))) (.b (.b (.b (.b (.t 147456712363456) (.b (.t 167145612363456) (.t 567014512363456))) (.b (.b (.t 147456712562345) (.b (.t 167145612562345) (.t 567014512562345))) (.b (.t 147456714561234) (.b (.t 167145614561234) (.t 567014514561234))))) (.b (.b (.t 137345712373567) (.b (.t 157134512373567) (.t 457013412373567))) (.b (.b (.t 137345712672356) (.b (.t 157134512672356) (.t 457013412672356))) (.b (.t 137345715671235) (.b (.t 157134515671235) (.t 457013415671235)))))) (.b (.b (.b (.t 137346712363456) (.b (.t 167134612363456) (.t 467013412363456))) (.b (.b (.t 137346712562345) (.b (.t 167134612562345) (.t 467013412562345))) (.b (.t 137346714561234) (.b (.t 167134614561234) (.t 467013414561234))))) (.b (.b (.b (.t 127234712474567) (.b (.t 147123412474567) (.t 347012312474567))) (.b (.b (.t 127234712672456) (.b (.t 147123412672456) (.t 347012312672456))) (.b (.t 127234715671245) (.b (.t 147123415671245) (.t 347012315671245))))) (.b (.b (.t 127236712363456) (.b (.t 167123612363456) (.t 367012312363456))) (.b (.b (.t 127236712562345) (.b (.t 167123612562345) (.t 367012312562345))) (.b (.t 127236714561234) (.b (.t 167123614561234) (.t 367012314561234))))))))) (.b (.b (.b (.b (.b (.t 347456701272367) (.b (.t 367345601272367) (.t 567034501272367))) (.b (.b (.t 347456701671236) (.b (.t 367345601671236) (.t 567034501671236))) (.b (.t 347456703670123) (.b (.t 367345603670123) (.t 567034503670123))))) (.b (.b (.t 347456701262356) (.b (.t 367345601262356) (.t 567034501262356))) (.b (.b (.t 347456701561235) (.b (.t 367345601561235) (.t 567034501561235))) (.b (.t 347456703560123) (.b (.t 367345603560123) (.t 567034503560123)))))) (.b (.b (.b (.t 347456701252345) (.b (.t 367345601252345) (.t 567034501252345))) (.b (.b (.t 347456701451234) (.b (.t 367345601451234) (.t 567034501451234))) (.b (.t 347456703450123) (.b (.t 367345603450123) (.t 567034503450123))))) (.b (.b (.t 237345701272567) (.b (.t 257234501272567) (.t 457023401272567))) (.b (.b (.t 237345701671256) (.b (.t 257234501671256) (.t 457023401671256))) (.b (.t 237345705670125) (.b (.t 257234505670125) (.t 457023405670125))))))) (.b (.b (.b (.b (.t 237346701262456) (.b (.t 267234601262456) (.t 467023401262456))) (.b (.b (.t 237346701561245) (.b (.t 267234601561245) (.t 467023401561245))) (.b (.t 237346704560124) (.b (.t 267234604560124) (.t 467023404560124))))) (.b (.b (.t 237356701252345) (.b (.t 267235601252345) (.t 567023501252345))) (.b (.b (.t 237356701451234) (.b (.t 267235601451234) (.t 567023501451234))) (.b (.t 237356703450123) (.b (.t 267235603450123) (.t 567023503450123)))))) (.b (.b (.b (.t 127234701474567) (.b (.t 147123401474567) (.t 347012301474567))) (.b (.b (.t 127234701671456) (.b (.t 147123401671456) (.t 347012301671456))) (.b (.t 127234705670145) (.b (.t 147123405670145) (.t 347012305670145))))) (.b (.b (.b (.t 127236701363456) (.b (.t 167123601363456) (.t 367012301363456))) (.b (.b (.t 127236701561345) (.b (.t 167123601561345) (.t 367012301561345))) (.b (.t 127236704560134) (.b (.t 167123604560134) (.t 367012304560134))))) (.b (.b (.t 127256701252345) (.b (.t 167125601252345) (.t 567012501252345))) (.b (.b (.t 127256701451234) (.b (.t 167125601451234) (.t 567012501451234))) (.b (.t 127256703450123) (.b (.t 167125603450123) (.t 567012503450123)))))))))) (.b (.b (.b (.b (.b (.b (.t 137123734674567) (.t 123123734674567)) (.b (.t 237012734674567) (.t 123013734674567))) (.b (.b (.t 137123734564567) (.t 123123734564567)) (.b (.t 237012734564567) (.t 123013734564567)))) (.b (.b (.b (.t 137123735673457) (.t 123123735673457)) (.b (.t 237012735673457) (.t 123013735673457))) (.b (.b (.t 137123734563467) (.t 123123734563467)) (.b (.t 237012734563467) (.t 123013734563467))))) (.b (.b (.b (.b (.t 167126723563456) (.t 126126723563456)) (.b (.t 267012723563456) (.t 126016723563456))) (.b (.b (.t 167126723453456) (.t 126126723453456)) (.b (.t 267012723453456) (.t 126016723453456)))) (.b (.b (.b (.t 167126724562346) (.t 126126724562346)) (.b (.t 267012724562346) (.t 126016724562346))) (.b (.b (.t 167126723452356) (.t 126126723452356)) (.b (.t 267012723452356) (.t 126016723452356)))))) (.b (.b (.b (.b (.b (.t 167156712452345) (.t 156156712452345)) (.b (.t 567015712452345) (.t 156016712452345))) (.b (.b (.t 167156712342345) (.t 156156712342345)) (.b (.t 567015712342345) (.t 156016712342345)))) (.b (.b (.b (.t 167156713451235) (.t 156156713451235)) (.b (.t 567015713451235) (.t 156016713451235))) (.b (.b (.t 167156712341245) (.t 156156712341245)) (.b (.t 567015712341245) (.t 156016712341245))))) (.b (.b (.b (.b (.t 467456701341234) (.t 456456701341234)) (.b (.t 567045701341234) (.t 456046701341234))) (.b (.b (.t 467456701231234) (.t 456456701231234)) (.b (.t 567045701231234) (.t 456046701231234)))) (.b (.b (.b (.t 467456702340124) (.t 456456702340124)) (.b (.t 567045702340124) (.t 456046702340124))) (.b (.b (.t 467456701230134) (.t 456456701230134)) (.b (.t 567045701230134) (.t 456046701230134)))))))))

set_option maxHeartbeats 20000000 in
lemma expression_eval (a : Co3 ℕ) :
    boundary6 (correction a) 0 1 2 3 4 5 6 7 +
      (sq52 (sq32 a) 0 1 2 3 4 5 6 7 + sq43 (sq31 a) 0 1 2 3 4 5 6 7) = readAll a expression := by
  simp only [sq52,sq43,sq32,sq31,mul_add,add_mul]
  rfl

end ReLU53Work.ModTwo

/- Each leaf uses one five-vertex cocycle equation. The balanced tree checks all 3870 terms. -/
namespace ReLU53Work.ModTwo
def Good (u : L) := ∀ (a : Co3 ℕ), Closed3 a → val (mv (digits a)) u = 0

lemma leaves (u : L) (t : Tree) (h : sweep decode t = u) : Good u := by
  intro a ha
  rw [← h]
  exact sweep_zero a ha t

lemma branches (l r u : L) (hl : Good l) (hr : Good r) (h : combine l r = u) : Good u := by
  intro a ha
  rw [← h,val_combine,hl a ha,hr a ha,zero_add]

lemma final_check (u : L) (h : Good u) (he : sweep oneTerm expression = u)
    (a : Co3 ℕ) (ha : Closed3 a) : readAll a expression = 0 := by
  rw [read_correct,he]
  exact h a ha


set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values0 : L :=
  [123012301243567,123012301250567,123012301253567,123012301340567,123012301343567,123012301350567,123012301353567,123012302340567,123012302343567,123012302350567,123012302353567,123012303450456,123012303450457,123012303450567,123012303460467,123012303474567,123012303560456,123012303560567,123012303570457,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012312353567,123012334564567,123012334674567,123012401243456,123012401243457,123012401243467,123012401243567,123012401244567,123012401250567,123012401340567,123012401450567,123012402340567,123012402344567,123012402361234,123012402371234,123012402374567,123012402450567,123012402452456,123012402452457,123012402462456,123012402462467,123012402472457,123012402472467,123012402474567,123012402561234,123012402562457,123012402562467,123012402571234,123012402572456,123012402572467,123012402672456,123012402672457,123012403450456,123012403450457,123012403460467,123012403470567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404562345,123012404562356,123012404562367,123012404562456,123012404562457,123012404564567,123012404570567,123012404572345,123012404572356,123012404572367,123012404573567,123012404670567,123012404672345,123012404672356,123012404672367,123012404672457,123012404672467,123012404673456,123012404674567,123012405671245,123012405672345,123012405672356,123012405672367,123012405672456,123012405672467,123012405673456,123012405673467,123012412342345,123012412342346,123012412342356,123012412342367,123012412342456,123012412342567,123012412343456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid0 : Good values0 :=
  leaves values0 (.b (.b (.b (.b (.b (.b (.t 1230123023402456) (.b (.t 1230123023402457) (.t 1230123023402467))) (.b (.b (.t 1230123023402567) (.t 1230123023424567)) (.b (.t 1230123023702456) (.t 1230123023702457))))
  (.b (.b (.b (.t 1230123023702467) (.t 1230123023702567)) (.b (.t 1230123023724567) (.t 1230123024502456)))
  (.b (.b (.t 1230123024502457) (.t 1230123024502567)) (.b (.t 1230123024602456) (.t 1230123024602467)))))
  (.b (.b (.b (.t 1230123024702456) (.b (.t 1230123024724567) (.t 1230123025602456))) (.b (.b (.t 1230123025602457) (.t 1230123025602567)) (.b (.t 1230123026702457) (.t 1230123026702467))))
  (.b (.b (.b (.t 1230123026702567) (.t 1230123045602345)) (.b (.t 1230123045602356) (.t 1230123045602367)))
  (.b (.b (.t 1230123045602467) (.t 1230123045624567)) (.b (.t 1230123045702345) (.t 1230123045702357))))))
  (.b (.b (.b (.b (.t 1230123045702567) (.b (.t 1230123045723567) (.t 1230123046702346))) (.b (.b (.t 1230123046702367) (.t 1230123046723456)) (.b (.t 1230123046724567) (.t 1230123056701234))))
  (.b (.b (.b (.t 1230123056701235) (.t 1230123056702345)) (.b (.t 1230123056702356) (.t 1230123056702367)))
  (.b (.b (.t 1230123234502456) (.t 1230123234502457)) (.b (.t 1230123234502467) (.t 1230123234502567)))))
  (.b (.b (.b (.t 1230123234524567) (.b (.t 1230123235602456) (.t 1230123235602457))) (.b (.b (.t 1230123235602467) (.t 1230123235602567)) (.b (.t 1230123235624567) (.t 1230123236702456))))
  (.b (.b (.b (.t 1230123236702457) (.t 1230123236702467)) (.b (.t 1230123236702567) (.t 1230123236724567)))
  (.b (.b (.t 1230123245602456) (.t 1230123245624567)) (.b (.t 1230123245702456) (.t 1230123245702467)))))))
  (.b (.b (.b (.b (.b (.t 1230123246702467) (.b (.t 1230123246724567) (.t 1230123256702456))) (.b (.b (.t 1230123256702467) (.t 1230123356701234)) (.b (.t 1230123356701235) (.t 1230123456702347))))
  (.b (.b (.b (.t 1230123456723456) (.t 1230123456723467)) (.b (.t 1230124012423456) (.t 1230124012423457)))
  (.b (.b (.t 1230124012423467) (.t 1230124012423567)) (.b (.t 1230124012424567) (.t 1230124023402456)))))
  (.b (.b (.b (.t 1230124023402457) (.b (.t 1230124023402467) (.t 1230124023402567))) (.b (.b (.t 1230124023424567) (.t 1230124023702456)) (.b (.t 1230124023702457) (.t 1230124023702467))))
  (.b (.b (.b (.t 1230124023702567) (.t 1230124023724567)) (.b (.t 1230124024502456) (.t 1230124024502457)))
  (.b (.b (.t 1230124024602456) (.t 1230124024602467)) (.b (.t 1230124024702456) (.t 1230124024702567))))))
  (.b (.b (.b (.b (.t 1230124024724567) (.b (.t 1230124025602457) (.t 1230124025602467))) (.b (.b (.t 1230124025702456) (.t 1230124025702467)) (.b (.t 1230124026702456) (.t 1230124026702457))))
  (.b (.b (.b (.t 1230124045602345) (.t 1230124045602356)) (.b (.t 1230124045602367) (.t 1230124045602467)))
  (.b (.b (.t 1230124045602567) (.t 1230124045624567)) (.b (.t 1230124045702345) (.t 1230124045702357)))))
  (.b (.b (.b (.t 1230124045702567) (.b (.t 1230124045723567) (.t 1230124046702346))) (.b (.b (.t 1230124046702367) (.t 1230124046702567)) (.b (.t 1230124046723456) (.t 1230124046724567))))
  (.b (.b (.b (.t 1230124056701234) (.t 1230124056701245)) (.b (.t 1230124056702347) (.t 1230124056723456)))
  (.b (.b (.t 1230124056723467) (.t 1230124123402367)) (.b (.t 1230124123402567) (.t 1230124123423456)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values1 : L :=
  [123012301243567,123012301250567,123012301253567,123012401243456,123012401243457,123012401243467,123012401243567,123012401244567,123012401250567,123012401263467,123012401343567,123012401453456,123012401453457,123012401454567,123012401463467,123012402343567,123012402344567,123012402374567,123012402452456,123012402452457,123012402453456,123012402453457,123012402454567,123012402462456,123012402462467,123012402463467,123012402472457,123012402472467,123012402474567,123012402562457,123012402562467,123012402572456,123012402572467,123012402672456,123012402672457,123012403474567,123012404562345,123012404562356,123012404562367,123012404562456,123012404562457,123012404572345,123012404572356,123012404572367,123012404672345,123012404672356,123012404672367,123012404672457,123012404672467,123012405672345,123012405672356,123012405672367,123012405672456,123012405672467,123012412342345,123012412342346,123012412342357,123012412342367,123012412342456,123012412342567,123012412343457,123012412343467,123012412343567,123012412344567,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012501263456,123012501263567,123012501264567,123012501273457,123012501350567,123012501353567,123012501450567,123012501453456,123012501453457,123012501454567,123012501563456,123012501563567,123012501564567,123012501573457,123012502341245,123012502350567,123012502353567,123012502361245,123012502362345,123012502372345,123012502450567,123012502453456,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012602341245,123012602361234,123012602361245,123012602362345,123012602362456,123012602363456,123012602371234,123012602372345,123012602372456,123012602373456,123012602451256,123012602471245,123012602471256,123012602562356,123012602571256,123012602572356,123012602671234,123012602671245,123012602672345,123012602672356,123012602672456,123012602673456,123012603461245,123012603671234,123012603672346,123012603672356,123012604561235,123012604561236,123012604562356,123012604571235,123012604571236,123012604571256,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012604672456,123012604673456,123012605671235,123012605671236,123012612342367,123012612353456,123012612353457,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612562345,123012612562347,123012612562357,123012612563457,123012623462367,123012623562367,123012623562456,123012623562457,123012623562467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid1 : Good values1 :=
  leaves values1 (.b (.b (.b (.b (.b (.b (.t 1230124123423457) (.b (.t 1230124123423467) (.t 1230124123424567))) (.b (.b (.t 1230124234502456) (.t 1230124234502457)) (.b (.t 1230124234502467) (.t 1230124234502567))))
  (.b (.b (.b (.t 1230124234524567) (.t 1230124235602456)) (.b (.t 1230124235602457) (.t 1230124235602467)))
  (.b (.b (.t 1230124235602567) (.t 1230124235624567)) (.b (.t 1230124236702456) (.t 1230124236702457)))))
  (.b (.b (.b (.t 1230124236702467) (.b (.t 1230124236702567) (.t 1230124236724567))) (.b (.b (.t 1230124245602456) (.t 1230124245602567)) (.b (.t 1230124245624567) (.t 1230124245702456))))
  (.b (.b (.b (.t 1230124245702467) (.t 1230124246702467)) (.b (.t 1230124246702567) (.t 1230124246724567)))
  (.b (.b (.t 1230124345601245) (.t 1230124345701245)) (.b (.t 1230124346701246) (.t 1230124356701234))))))
  (.b (.b (.b (.b (.t 1230124456701245) (.b (.t 1230124456702347) (.t 1230124456723456))) (.b (.b (.t 1230124456723467) (.t 1230125024502567)) (.b (.t 1230125024702567) (.t 1230125025602456))))
  (.b (.b (.b (.t 1230125025602467) (.t 1230125025602567)) (.b (.t 1230125025702456) (.t 1230125025702467)))
  (.b (.b (.t 1230125026702456) (.t 1230125026702467)) (.b (.t 1230125026702567) (.t 1230125045602567)))))
  (.b (.b (.b (.t 1230125046702567) (.b (.t 1230125056701235) (.t 1230125056701245))) (.b (.b (.t 1230125056702345) (.t 1230125056702347)) (.b (.t 1230125056702356) (.t 1230125056702367))))
  (.b (.b (.b (.t 1230125056723456) (.t 1230125056723467)) (.b (.t 1230125123402567) (.t 1230125123423456)))
  (.b (.b (.t 1230125123423457) (.t 1230125123423467)) (.b (.t 1230125123424567) (.t 1230125123502456)))))))
  (.b (.b (.b (.b (.b (.t 1230125123502457) (.b (.t 1230125123502467) (.t 1230125123502567))) (.b (.b (.t 1230125123523456) (.t 1230125123523457)) (.b (.t 1230125123523467) (.t 1230125123523567))))
  (.b (.b (.b (.t 1230125124502346) (.t 1230125124502467)) (.b (.t 1230125124523467) (.t 1230125234502356)))
  (.b (.b (.t 1230125234502357) (.t 1230125234502456)) (.b (.t 1230125234502457) (.t 1230125234502467)))))
  (.b (.b (.b (.t 1230125234523456) (.b (.t 1230125234523457) (.t 1230125234523467))) (.b (.b (.t 1230125245602567) (.t 1230125246702567)) (.b (.t 1230125256702456) (.t 1230125256702467))))
  (.b (.b (.b (.t 1230125345601245) (.t 1230125345601256)) (.b (.t 1230125345701245) (.t 1230125345701257)))
  (.b (.b (.t 1230125356701235) (.t 1230125356701256)) (.b (.t 1230125456701245) (.t 1230125456701256))))))
  (.b (.b (.b (.b (.t 1230126023623456) (.b (.t 1230126023723456) (.t 1230126026723456))) (.b (.b (.t 1230126046723456) (.t 1230126123402367)) (.b (.t 1230126123502456) (.t 1230126123502457))))
  (.b (.b (.b (.t 1230126123502467) (.t 1230126123502567)) (.b (.t 1230126123523456) (.t 1230126123523457)))
  (.b (.b (.t 1230126123523467) (.t 1230126123523567)) (.b (.t 1230126123602456) (.t 1230126123602457)))))
  (.b (.b (.b (.b (.t 1230126123602467) (.t 1230126123602567)) (.b (.t 1230126123623456) (.t 1230126123623457)))
  (.b (.b (.t 1230126123623467) (.t 1230126123623567)) (.b (.t 1230126124502346) (.t 1230126124502467))))
  (.b (.b (.b (.t 1230126124523467) (.t 1230126125602457)) (.b (.t 1230126125623457) (.t 1230126234602367)))
  (.b (.b (.t 1230126235602367) (.t 1230126235602456)) (.b (.t 1230126235602457) (.t 1230126235602467)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values2 : L :=
  [123012301340567,123012301343567,123012301350567,123012301353567,123012302340567,123012302343567,123012302350567,123012302353567,123012303450456,123012303450457,123012303450567,123012303460467,123012303474567,123012303560456,123012303560567,123012303570457,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012312353567,123012334564567,123012334674567,123012401263467,123012401340567,123012401343567,123012401450567,123012401453456,123012401453457,123012401454567,123012401463467,123012402340567,123012402343567,123012402361234,123012402371234,123012402450567,123012402453456,123012402453457,123012402454567,123012402463467,123012402561234,123012402571234,123012403450456,123012403450457,123012403460467,123012403470567,123012403474567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404564567,123012404570567,123012404573567,123012404670567,123012404673456,123012404674567,123012405671245,123012405673456,123012405673467,123012412342356,123012412342357,123012412343456,123012412343457,123012412343467,123012412343567,123012412344567,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012501263456,123012501263567,123012501264567,123012501273457,123012501350567,123012501353567,123012501450567,123012501453456,123012501453457,123012501454567,123012501563456,123012501563567,123012501564567,123012501573457,123012502341245,123012502350567,123012502353567,123012502361245,123012502362345,123012502372345,123012502450567,123012502453456,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012602341245,123012602361234,123012602361245,123012602362345,123012602362456,123012602363456,123012602371234,123012602372345,123012602372456,123012602373456,123012602451256,123012602471245,123012602471256,123012602562356,123012602571256,123012602572356,123012602671234,123012602671245,123012602672345,123012602672356,123012602672456,123012602673456,123012603461245,123012603671234,123012603672346,123012603672356,123012604561235,123012604561236,123012604562356,123012604571235,123012604571236,123012604571256,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012604672456,123012604673456,123012605671235,123012605671236,123012612342367,123012612353456,123012612353457,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612562345,123012612562347,123012612562357,123012612563457,123012623462367,123012623562367,123012623562456,123012623562457,123012623562467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid2 : Good values2 :=
  branches values0 values1 values2 valid0 valid1 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values3 : L :=
  [123012301340567,123012301343456,123012301343457,123012301343467,123012301343567,123012301350567,123012401263467,123012401340567,123012401343456,123012401343457,123012401343467,123012401343567,123012401450567,123012401453456,123012401453457,123012401454567,123012401463467,123012501263456,123012501263567,123012501264567,123012501273457,123012501350567,123012501450567,123012501453456,123012501453457,123012501454567,123012501563456,123012501563567,123012501564567,123012501573457,123012602342456,123012602362456,123012602363456,123012602373456,123012602463467,123012602472456,123012602562356,123012602563456,123012602563567,123012602564567,123012602572356,123012602672356,123012602672456,123012602673467,123012602673567,123012602674567,123012603462456,123012603673456,123012604672456,123012605672356,123012612463467,123012612563456,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453467,123012623462367,123012623463467,123012623472456,123012623562367,123012623562456,123012623562457,123012623562467,123012623563456,123012623563457,123012623563567,123012634563467,123012702342456,123012702372456,123012702451256,123012702471256,123012702472456,123012702571256,123012702573457,123012702673456,123012702673467,123012702673567,123012702674567,123012703452567,123012703472457,123012703472467,123012703474567,123012703572567,123012704561236,123012704562367,123012704571236,123012704571256,123012704572356,123012704572357,123012704573567,123012704671236,123012704672367,123012705671236,123012705672367,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723472456,123012723563457,123012723573457,123012723673456,123012723673467,123012723673567,123012734573567,123013401340456,123013401340457,123013401340467,123013402340567,123013402343456,123013402343457,123013402343467,123013402343567,123013405671234,123013412343456,123013412343457,123013412343467,123013412343567,123013501350567,123013502350567,123013505671235,123014501450567,123014501453456,123014501453457,123014501454567,123014502361234,123014502371234,123014502450567,123014502453456,123014502453457,123014502454567,123014502561234,123014502571234,123014503561234,123014503571234,123014505671245,123014512342356,123014512342357,123014512453456,123014512453457,123014512454567,123014601463467,123014602463467,123014612463467,123015601563456,123015601563567,123015601564567,123015602361234,123015602361245,123015602362345,123015602371234,123015602371245,123015602372345,123015602563456,123015602563567,123015602564567,123015602671234,123015602671245,123015602672345,123015603671235,123015603671345,123015612342367,123015612452367,123015612563456,123015612563567,123015612564567,123015623452367,123015701573457,123015702341245,123015702371245,123015702471245,123015702573457,123015703471245,123015712452347,123015712573457,123016701673456,123016701673467,123016701673567,123016701674567,123016702341245,123016702342456,123016702371245,123016702372456,123016702451256,123016702471245,123016702471256,123016702472456,123016702571256,123016702673456,123016702673467,123016702673567,123016702674567,123016703451256,123016703471246,123016703471456,123016703571256,123016704571235,123016704571236,123016704571256,123016704571356,123016704572356,123016712353457,123016712363457,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016713563457,123016723472456,123016723563457,123023402340267,123023402340367,123023402340456,123023402340457,123023402340467,123023402340567,123023402342367,123023402344567,123023402360236,123023402360237,123023402360246,123023402360346,123023402362346,123023402370246,123023402370346,123023402370456,123023402370457,123023402370467,123023402370567,123023402372346,123023402373456,123023402373457,123023402373467,123023402373567,123023402450267,123023402450567,123023402452456,123023402452457,123023402452467,123023402454567,123023402470267,123023402470456,123023402470457,123023402470467,123023402472456,123023402472457,123023402472467,123023402560457,123023402562456,123023402562467,123023402562567,123023402564567,123023402570267,123023402570457,123023402570567,123023402572457,123023402572567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid3 : Good values3 :=
  leaves values3 (.b (.b (.b (.b (.b (.b (.t 1230126235602567) (.b (.t 1230126235623456) (.t 1230126235623457))) (.b (.b (.t 1230126235623467) (.t 1230126235623567)) (.b (.t 1230126236723456) (.t 1230126245602346))))
  (.b (.b (.b (.t 1230126245602467) (.t 1230126245623467)) (.b (.t 1230126345601256) (.t 1230126345601267)))
  (.b (.b (.t 1230126345602367) (.t 1230126346701246)) (.b (.t 1230126346701267) (.t 1230126346723456)))))
  (.b (.b (.b (.t 1230126356701256) (.b (.t 1230126356701267) (.t 1230126456701256))) (.b (.b (.t 1230126456701267) (.t 1230127012723456)) (.b (.t 1230127012723457) (.t 1230127012723467))))
  (.b (.b (.b (.t 1230127012723567) (.t 1230127012724567)) (.b (.t 1230127023424567) (.t 1230127023724567)))
  (.b (.b (.t 1230127024724567) (.t 1230127045723567)) (.b (.t 1230127123602456) (.t 1230127123602457))))))
  (.b (.b (.b (.b (.t 1230127123602467) (.b (.t 1230127123602567) (.t 1230127123623456))) (.b (.b (.t 1230127123623457) (.t 1230127123623467)) (.b (.t 1230127123623567) (.t 1230127125602457))))
  (.b (.b (.b (.t 1230127125623457) (.t 1230127234724567)) (.b (.t 1230127236702456) (.t 1230127236702457)))
  (.b (.b (.t 1230127236702467) (.t 1230127236702567)) (.b (.t 1230127236723456) (.t 1230127236723457)))))
  (.b (.b (.b (.t 1230127236723467) (.b (.t 1230127236723567) (.t 1230127245702347))) (.b (.b (.t 1230127246702347) (.t 1230127256702345)) (.b (.t 1230127256702357) (.t 1230127256702457))))
  (.b (.b (.b (.t 1230127256723457) (.t 1230127345601267)) (.b (.t 1230127345701257) (.t 1230127345723567)))
  (.b (.b (.t 1230127346701267) (.t 1230127356701267)) (.b (.t 1230127456701267) (.t 1230127456702347)))))))
  (.b (.b (.b (.b (.b (.t 1230134013404567) (.b (.t 1230134013434567) (.t 1230134056701234))) (.b (.b (.t 1230134345601234) (.t 1230134345701234)) (.b (.t 1230134346701234) (.t 1230134356701234))))
  (.b (.b (.b (.t 1230135056701235) (.t 1230145056701245)) (.b (.t 1230145123402356) (.t 1230145123402357)))
  (.b (.b (.t 1230145345601245) (.t 1230145345701245)) (.b (.t 1230145456701245) (.t 1230146346701246)))))
  (.b (.b (.b (.t 1230156036712345) (.b (.t 1230156123402367) (.t 1230156124502367))) (.b (.b (.t 1230156234502367) (.t 1230156345601256)) (.b (.t 1230156356701256) (.t 1230156456701256))))
  (.b (.b (.b (.t 1230157124502347) (.t 1230157345701257)) (.b (.t 1230167034712456) (.t 1230167045712356)))
  (.b (.b (.t 1230167124502347) (.t 1230167125602345)) (.b (.t 1230167125602347) (.t 1230167125602357))))))
  (.b (.b (.b (.b (.t 1230167245602347) (.b (.t 1230167345601267) (.t 1230167345712356))) (.b (.b (.t 1230167346701267) (.t 1230167356701267)) (.b (.t 1230167456701267) (.t 1230234023402367))))
  (.b (.b (.b (.t 1230234023402456) (.t 1230234023402457)) (.b (.t 1230234023402467) (.t 1230234023402567)))
  (.b (.b (.t 1230234023424567) (.t 1230234023602346)) (.b (.t 1230234023702346) (.t 1230234023702456)))))
  (.b (.b (.b (.b (.t 1230234023702457) (.t 1230234023702467)) (.b (.t 1230234023702567) (.t 1230234023723456)))
  (.b (.b (.t 1230234023723457) (.t 1230234023723467)) (.b (.t 1230234023723567) (.t 1230234024502567))))
  (.b (.b (.b (.t 1230234024524567) (.t 1230234024702456)) (.b (.t 1230234024702457) (.t 1230234024702467)))
  (.b (.b (.t 1230234025602457) (.t 1230234025624567)) (.b (.t 1230234025702457) (.t 1230234025702567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values4 : L :=
  [123012302340567,123012302343567,123012302350567,123012302353567,123012402340567,123012402343567,123012402361234,123012502341245,123012502350567,123012502353567,123012502361245,123012502362345,123012602341245,123012602342456,123012602361234,123012602361245,123012602362345,123012702342456,123013402340567,123013402343567,123013502350567,123013502353567,123014502361234,123015602361234,123015602361245,123015602362345,123015702341245,123016702341245,123016702342456,123023402340267,123023402340367,123023402340456,123023402340457,123023402340467,123023402340567,123023402342367,123023402344567,123023402360236,123023402360237,123023402360246,123023402360346,123023402362346,123023402370456,123023402370457,123023402370467,123023402370567,123023402373456,123023402374567,123023402450267,123023402450367,123023402452456,123023402452457,123023402452467,123023402453567,123023402460267,123023402462367,123023402470267,123023402470456,123023402470457,123023402470467,123023402472456,123023402472457,123023402472467,123023402474567,123023402560457,123023402561245,123023402562345,123023402562456,123023402562467,123023402562567,123023402570267,123023402570457,123023402570567,123023402572345,123023402572457,123023402572567,123023402670346,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023404573567,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023502450367,123023502450567,123023502453567,123023502560367,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023505671235,123023505672345,123023512353567,123023523453567,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023604573456,123023604673456,123023605673456,123023612341245,123023612341256,123023612342456,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid4 : Good values4 :=
  leaves values4 (.b (.b (.b (.b (.b (.b (.t 1230234026702346) (.b (.t 1230234026702457) (.t 1230234026723456))) (.b (.b (.t 1230234026724567) (.t 1230234036702345)) (.b (.t 1230234045602345) (.t 1230234045602356))))
  (.b (.b (.b (.t 1230234045602367) (.t 1230234045602456)) (.b (.t 1230234045602467) (.t 1230234045624567)))
  (.b (.b (.t 1230234045702345) (.t 1230234045702357)) (.b (.t 1230234045702457) (.t 1230234045702567)))))
  (.b (.b (.b (.t 1230234045723567) (.b (.t 1230234045724567) (.t 1230234046702346))) (.b (.b (.t 1230234046702367) (.t 1230234046702467)) (.b (.t 1230234046723456) (.t 1230234046724567))))
  (.b (.b (.b (.t 1230234056701234) (.t 1230234056702356)) (.b (.t 1230234056702367) (.t 1230234056702567)))
  (.b (.b (.t 1230234056724567) (.t 1230234124501257)) (.b (.t 1230234124501267) (.t 1230234124502567))))))
  (.b (.b (.b (.b (.t 1230234124512567) (.b (.t 1230234234502456) (.t 1230234234502457))) (.b (.b (.t 1230234234502467) (.t 1230234234524567)) (.b (.t 1230234235602456) (.t 1230234235602457))))
  (.b (.b (.b (.t 1230234235602467) (.t 1230234235602567)) (.b (.t 1230234235624567) (.t 1230234236702346)))
  (.b (.b (.t 1230234236702456) (.t 1230234236702457)) (.b (.t 1230234236702467) (.t 1230234236702567)))))
  (.b (.b (.b (.t 1230234236724567) (.b (.t 1230234245601267) (.t 1230234245602457))) (.b (.b (.t 1230234245602567) (.t 1230234245702456)) (.b (.t 1230234245702467) (.t 1230234245702567))))
  (.b (.b (.b (.t 1230234246702457) (.t 1230234246702567)) (.b (.t 1230234256702456) (.t 1230234256702457)))
  (.b (.b (.t 1230234256702467) (.t 1230234345602367)) (.b (.t 1230234356701234) (.t 1230234356702345)))))))
  (.b (.b (.b (.b (.b (.t 1230234456702347) (.b (.t 1230235036702345) (.t 1230235036702356))) (.b (.b (.t 1230235056701235) (.t 1230235056702345)) (.b (.t 1230235356701235) (.t 1230235356702345))))
  (.b (.b (.b (.t 1230236023602346) (.t 1230236023602367)) (.b (.t 1230236023702346) (.t 1230236024502456)))
  (.b (.b (.t 1230236024523456) (.t 1230236024602346)) (.b (.t 1230236024602456) (.t 1230236024623456)))))
  (.b (.b (.b (.t 1230236025602456) (.b (.t 1230236025623456) (.t 1230236026702346))) (.b (.b (.t 1230236034602346) (.t 1230236036702356)) (.b (.t 1230236045602456) (.t 1230236045723456))))
  (.b (.b (.b (.t 1230236046723456) (.t 1230236056723456)) (.b (.t 1230236123401245) (.t 1230236123401256)))
  (.b (.b (.t 1230236123402456) (.t 1230236124501256)) (.b (.t 1230236234501256) (.t 1230236234502457))))))
  (.b (.b (.b (.b (.t 1230236234502467) (.b (.t 1230236234502567) (.t 1230236234523456))) (.b (.b (.t 1230236234524567) (.t 1230236234602346)) (.b (.t 1230236234602457) (.t 1230236234602467))))
  (.b (.b (.b (.t 1230236234602567) (.t 1230236234623456)) (.b (.t 1230236234624567) (.t 1230236235602457)))
  (.b (.b (.t 1230236235602467) (.t 1230236235602567)) (.b (.t 1230236235623456) (.t 1230236235624567)))))
  (.b (.b (.b (.b (.t 1230236236702346) (.t 1230236245602456)) (.b (.t 1230236245602457) (.t 1230236245602467)))
  (.b (.b (.t 1230236245602567) (.t 1230236245624567)) (.b (.t 1230236345602346) (.t 1230236345602367))))
  (.b (.b (.b (.t 1230236456723456) (.t 1230237023723456)) (.b (.t 1230237023723457) (.t 1230237023723467)))
  (.b (.b (.t 1230237023723567) (.t 1230237023724567)) (.b (.t 1230237024502457) (.t 1230237024523456)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values5 : L :=
  [123012301340567,123012301343456,123012301343457,123012301343467,123012301343567,123012301350567,123012302340567,123012302343567,123012302350567,123012302353567,123012401263467,123012401340567,123012401343456,123012401343457,123012401343467,123012401343567,123012401450567,123012401453456,123012401453457,123012401454567,123012401463467,123012402340567,123012402343567,123012402361234,123012501263456,123012501263567,123012501264567,123012501273457,123012501350567,123012501450567,123012501453456,123012501453457,123012501454567,123012501563456,123012501563567,123012501564567,123012501573457,123012502341245,123012502350567,123012502353567,123012502361245,123012502362345,123012602341245,123012602361234,123012602361245,123012602362345,123012602362456,123012602363456,123012602373456,123012602463467,123012602472456,123012602562356,123012602563456,123012602563567,123012602564567,123012602572356,123012602672356,123012602672456,123012602673467,123012602673567,123012602674567,123012603462456,123012603673456,123012604672456,123012605672356,123012612463467,123012612563456,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453467,123012623462367,123012623463467,123012623472456,123012623562367,123012623562456,123012623562457,123012623562467,123012623563456,123012623563457,123012623563567,123012634563467,123012702372456,123012702451256,123012702471256,123012702472456,123012702571256,123012702573457,123012702673456,123012702673467,123012702673567,123012702674567,123012703452567,123012703472457,123012703472467,123012703474567,123012703572567,123012704561236,123012704562367,123012704571236,123012704571256,123012704572356,123012704572357,123012704573567,123012704671236,123012704672367,123012705671236,123012705672367,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723472456,123012723563457,123012723573457,123012723673456,123012723673467,123012723673567,123012734573567,123013401340456,123013401340457,123013401340467,123013402343456,123013402343457,123013402343467,123013405671234,123013412343456,123013412343457,123013412343467,123013412343567,123013501350567,123013502353567,123013505671235,123014501450567,123014501453456,123014501453457,123014501454567,123014502371234,123014502450567,123014502453456,123014502453457,123014502454567,123014502561234,123014502571234,123014503561234,123014503571234,123014505671245,123014512342356,123014512342357,123014512453456,123014512453457,123014512454567,123014601463467,123014602463467,123014612463467,123015601563456,123015601563567,123015601564567,123015602371234,123015602371245,123015602372345,123015602563456,123015602563567,123015602564567,123015602671234,123015602671245,123015602672345,123015603671235,123015603671345,123015612342367,123015612452367,123015612563456,123015612563567,123015612564567,123015623452367,123015701573457,123015702371245,123015702471245,123015702573457,123015703471245,123015712452347,123015712573457,123016701673456,123016701673467,123016701673567,123016701674567,123016702371245,123016702372456,123016702451256,123016702471245,123016702471256,123016702472456,123016702571256,123016702673456,123016702673467,123016702673567,123016702674567,123016703451256,123016703471246,123016703471456,123016703571256,123016704571235,123016704571236,123016704571256,123016704571356,123016704572356,123016712353457,123016712363457,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016713563457,123016723472456,123016723563457,123023402370246,123023402370346,123023402372346,123023402373457,123023402373467,123023402373567,123023402374567,123023402450367,123023402450567,123023402453567,123023402454567,123023402460267,123023402462367,123023402474567,123023402561245,123023402562345,123023402564567,123023402572345,123023402670346,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023404573567,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023502450367,123023502450567,123023502453567,123023502560367,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023505671235,123023505672345,123023512353567,123023523453567,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023604573456,123023604673456,123023605673456,123023612341245,123023612341256,123023612342456,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid5 : Good values5 :=
  branches values3 values4 values5 valid3 valid4 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values6 : L :=
  [123012301343456,123012301343457,123012301343467,123012301353567,123012303450456,123012303450457,123012303450567,123012303460467,123012303474567,123012303560456,123012303560567,123012303570457,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012312353567,123012334564567,123012334674567,123012401343456,123012401343457,123012401343467,123012402371234,123012402450567,123012402453456,123012402453457,123012402454567,123012402463467,123012402561234,123012402571234,123012403450456,123012403450457,123012403460467,123012403470567,123012403474567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404564567,123012404570567,123012404573567,123012404670567,123012404673456,123012404674567,123012405671245,123012405673456,123012405673467,123012412342356,123012412342357,123012412343456,123012412343457,123012412343467,123012412343567,123012412344567,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012501353567,123012502372345,123012502450567,123012502453456,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012602371234,123012602372345,123012602372456,123012602451256,123012602463467,123012602471245,123012602471256,123012602472456,123012602563456,123012602563567,123012602564567,123012602571256,123012602671234,123012602671245,123012602672345,123012602673456,123012602673467,123012602673567,123012602674567,123012603461245,123012603462456,123012603671234,123012603672346,123012603672356,123012603673456,123012604561235,123012604561236,123012604562356,123012604571235,123012604571236,123012604571256,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012604673456,123012605671235,123012605671236,123012605672356,123012612342367,123012612353456,123012612353457,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453467,123012623463467,123012623472456,123012623563456,123012623563457,123012623563567,123012634563467,123012702372456,123012702451256,123012702471256,123012702472456,123012702571256,123012702573457,123012702673456,123012702673467,123012702673567,123012702674567,123012703452567,123012703472457,123012703472467,123012703474567,123012703572567,123012704561236,123012704562367,123012704571236,123012704571256,123012704572356,123012704572357,123012704573567,123012704671236,123012704672367,123012705671236,123012705672367,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723472456,123012723563457,123012723573457,123012723673456,123012723673467,123012723673567,123012734573567,123013401340456,123013401340457,123013401340467,123013402343456,123013402343457,123013402343467,123013405671234,123013412343456,123013412343457,123013412343467,123013412343567,123013501350567,123013502353567,123013505671235,123014501450567,123014501453456,123014501453457,123014501454567,123014502371234,123014502450567,123014502453456,123014502453457,123014502454567,123014502561234,123014502571234,123014503561234,123014503571234,123014505671245,123014512342356,123014512342357,123014512453456,123014512453457,123014512454567,123014601463467,123014602463467,123014612463467,123015601563456,123015601563567,123015601564567,123015602371234,123015602371245,123015602372345,123015602563456,123015602563567,123015602564567,123015602671234,123015602671245,123015602672345,123015603671235,123015603671345,123015612342367,123015612452367,123015612563456,123015612563567,123015612564567,123015623452367,123015701573457,123015702371245,123015702471245,123015702573457,123015703471245,123015712452347,123015712573457,123016701673456,123016701673467,123016701673567,123016701674567,123016702371245,123016702372456,123016702451256,123016702471245,123016702471256,123016702472456,123016702571256,123016702673456,123016702673467,123016702673567,123016702674567,123016703451256,123016703471246,123016703471456,123016703571256,123016704571235,123016704571236,123016704571256,123016704571356,123016704572356,123016712353457,123016712363457,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016713563457,123016723472456,123016723563457,123023402370246,123023402370346,123023402372346,123023402373457,123023402373467,123023402373567,123023402374567,123023402450367,123023402450567,123023402453567,123023402454567,123023402460267,123023402462367,123023402474567,123023402561245,123023402562345,123023402564567,123023402572345,123023402670346,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023404573567,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023502450367,123023502450567,123023502453567,123023502560367,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023505671235,123023505672345,123023512353567,123023523453567,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023604573456,123023604673456,123023605673456,123023612341245,123023612341256,123023612342456,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid6 : Good values6 :=
  branches values2 values5 values6 valid2 valid5 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values7 : L :=
  [123012402371234,123012402450567,123012402453456,123012502372345,123012502450567,123012502453456,123012602371234,123012602372345,123012602372456,123012602451256,123012702372456,123012702451256,123014502371234,123014502450567,123014502453456,123015602371234,123015602371245,123015602372345,123015702371245,123016702371245,123016702372456,123016702451256,123023402370246,123023402370346,123023402372346,123023402373457,123023402373467,123023402373567,123023402374567,123023402450367,123023402450567,123023502450367,123023502450567,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456,123023702454567,123023702461234,123023702474567,123023702560256,123023702563456,123023702564567,123023702572345,123023702672346,123023702672356,123023702673456,123023702674567,123023703453567,123023703460346,123023703473457,123023703473467,123023703474567,123023703573567,123023703673456,123023704561234,123023704570457,123023704573456,123023704573567,123023704574567,123023704670467,123023705670567,123023705671245,123023705672345,123023705673456,123023705674567,123023712341245,123023712341256,123023712342456,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734563467,123023734573567,123023734674567,123024502453457,123024502453567,123024502454567,123024502460247,123024502460267,123024502462346,123024502462467,123024502470247,123024502470256,123024502470257,123024502470456,123024502470457,123024502472347,123024502472467,123024502472567,123024502474567,123024502560256,123024502560267,123024502561234,123024502562345,123024502562346,123024502562467,123024502570257,123024502571234,123024502572345,123024502572347,123024502670267,123024502670456,123024502671234,123024502671256,123024502672346,123024502672356,123024503450367,123024503470567,123024503560567,123024503670567,123024503672345,123024503673456,123024504560567,123024504562346,123024504562467,123024504572347,123024504670567,123024505670567,123024505671234,123024505671245,123024505673456,123024505673467,123024512342346,123024512342347,123024512342356,123024512342357,123024512342467,123024512343456,123024512343457,123024512344567,123024512453456,123024512561267,123024523452367,123024523452567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523474567,123024523562367,123024523672456,123024524562467,123024525672567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid7 : Good values7 :=
  leaves values7 (.b (.b (.b (.b (.b (.b (.t 1230237024523567) (.b (.t 1230237024524567) (.t 1230237024602346))) (.b (.b (.t 1230237024602467) (.t 1230237024702457)) (.b (.t 1230237024702467) (.t 1230237024723457))))
  (.b (.b (.b (.t 1230237024723467) (.t 1230237025602567)) (.b (.t 1230237025623456) (.t 1230237025624567)))
  (.b (.b (.t 1230237025702457) (.t 1230237025702567)) (.b (.t 1230237025723567) (.t 1230237026702467)))))
  (.b (.b (.b (.t 1230237026702567) (.b (.t 1230237026724567) (.t 1230237034602346))) (.b (.b (.t 1230237045702457) (.t 1230237045723456)) (.b (.t 1230237045723567) (.t 1230237045724567))))
  (.b (.b (.b (.t 1230237046702467) (.t 1230237056702567)) (.b (.t 1230237056723456) (.t 1230237056724567)))
  (.b (.b (.t 1230237123401245) (.t 1230237123401256)) (.b (.t 1230237123402456) (.t 1230237124501256))))))
  (.b (.b (.b (.b (.t 1230237124501257) (.b (.t 1230237124501267) (.t 1230237124502567))) (.b (.b (.t 1230237124512567) (.t 1230237234501256)) (.b (.t 1230237234502457) (.t 1230237234523456))))
  (.b (.b (.b (.t 1230237234523467) (.t 1230237234523567)) (.b (.t 1230237234524567) (.t 1230237234602346)))
  (.b (.b (.t 1230237234602457) (.t 1230237234602567)) (.b (.t 1230237234623467) (.t 1230237234624567)))))
  (.b (.b (.b (.t 1230237234723457) (.b (.t 1230237234723467) (.t 1230237234724567))) (.b (.b (.t 1230237235602567) (.t 1230237235623456)) (.b (.t 1230237235623457) (.t 1230237235623467))))
  (.b (.b (.b (.t 1230237235624567) (.t 1230237235702457)) (.b (.t 1230237235723457) (.t 1230237235723567)))
  (.b (.b (.t 1230237236702457) (.t 1230237236723456)) (.b (.t 1230237236723457) (.t 1230237245601267)))))))
  (.b (.b (.b (.b (.b (.t 1230237245623467) (.b (.t 1230237245702567) (.t 1230237246702457))) (.b (.b (.t 1230237246702467) (.t 1230237246702567)) (.b (.t 1230237246724567) (.t 1230237256723457))))
  (.b (.b (.b (.t 1230237345602367) (.t 1230237345702347)) (.b (.t 1230237345723567) (.t 1230237346702347)))
  (.b (.b (.t 1230237346723456) (.t 1230237356702345)) (.b (.t 1230237356702357) (.t 1230237456702347)))))
  (.b (.b (.b (.t 1230237456723467) (.b (.t 1230245024502367) (.t 1230245024502567))) (.b (.b (.t 1230245024523456) (.t 1230245024523457)) (.b (.t 1230245024523567) (.t 1230245024524567))))
  (.b (.b (.b (.t 1230245024702456) (.t 1230245024702457)) (.b (.t 1230245024702567) (.t 1230245024724567)))
  (.b (.b (.t 1230245025602456) (.t 1230245025602467)) (.b (.t 1230245025702456) (.t 1230245025702467))))))
  (.b (.b (.b (.b (.t 1230245025702567) (.b (.t 1230245026702467) (.t 1230245026723456))) (.b (.b (.t 1230245036702345) (.t 1230245045602567)) (.b (.t 1230245046702567) (.t 1230245056701245))))
  (.b (.b (.b (.t 1230245056702347) (.t 1230245056702356)) (.b (.t 1230245056702367) (.t 1230245056702567)))
  (.b (.b (.t 1230245056723456) (.t 1230245056723467)) (.b (.t 1230245123402567) (.t 1230245123423456)))))
  (.b (.b (.b (.b (.t 1230245123423457) (.t 1230245123424567)) (.b (.t 1230245125601267) (.t 1230245234502567)))
  (.b (.b (.t 1230245234602456) (.t 1230245234702457)) (.b (.t 1230245234724567) (.t 1230245236723456))))
  (.b (.b (.b (.t 1230245245602567) (.t 1230245246702456)) (.b (.t 1230245246702567) (.t 1230245256702456)))
  (.b (.b (.t 1230245256702467) (.t 1230245256702567)) (.b (.t 1230245345601245) (.t 1230245345602367)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values8 : L :=
  [123012402453457,123012402454567,123012402463467,123012402561234,123012402571234,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012602463467,123012602471245,123012602471256,123012602472456,123012602563456,123012602563567,123012602564567,123012602571256,123012602671234,123012702471256,123012702472456,123012702571256,123012702573457,123014502453457,123014502454567,123014502561234,123014502571234,123014602463467,123015602563456,123015602563567,123015602564567,123015602671234,123015702471245,123015702573457,123016702471245,123016702471256,123016702472456,123016702571256,123023402453567,123023402454567,123023402460267,123023402462367,123023402474567,123023402561245,123023402562345,123023402564567,123023402572345,123023402670346,123023502453567,123023502560367,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023702454567,123023702461234,123023702474567,123023702560256,123023702563456,123023702564567,123023702572345,123024502453457,123024502453567,123024502454567,123024502460247,123024502460267,123024502462346,123024502462467,123024502470247,123024502470256,123024502470257,123024502470456,123024502470457,123024502472347,123024502472467,123024502472567,123024502474567,123024502560256,123024502560267,123024502561234,123024502562345,123024502562346,123024502562467,123024502570257,123024502571234,123024502572345,123024502572347,123024502670267,123024502670456,123024502671234,123024503453567,123024503474567,123024512453457,123024512454567,123024523453567,123024523474567,123024602672346,123024602672347,123024602672456,123024603462367,123024603671234,123024604562346,123024604562467,123024604672347,123024612342346,123024612342347,123024612342467,123024612343467,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024702671256,123024702672347,123024702672456,123024702674567,123024703474567,123024704560456,123024704570457,123024704572347,123024704574567,123024704670467,123024704672347,123024705671245,123024705674567,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025602671235,123025602671245,123025602672345,123025602672346,123025602672356,123025602672357,123025603452345,123025603461245,123025603474567,123025603560367,123025603562345,123025603672356,123025603673456,123025604562346,123025604562467,123025604570567,123025604572567,123025604671245,123025605672357,123025612341245,123025612342346,123025612342347,123025612342367,123025612342467,123025612343467,123025612352345,123025612352347,123025612352357,123025612352456,123025612352467,123025612352567,123025612353456,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025702671235,123025702671256,123025702672357,123025703452345,123025703572345,123025704561235,123025704562345,123025704570567,123025704571235,123025704572345,123025704572347,123025704572567,123025704671235,123025704672345,123025705670567,123025705671235,123025705672345,123025705672357,123025712341245,123025712352345,123025712352347,123025712352357,123025712352456,123025712352467,123025712352567,123025712353457,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026702671235,123026702672346,123026702672347,123026702672356,123026702672357,123026702672456,123026702673467,123026702673567,123026702674567,123026703460346,123026703462346,123026704560456,123026704561234,123026704561235,123026704562456,123026704570567,123026704571235,123026704572345,123026704572346,123026704572356,123026704572456,123026704572567,123026704573456,123026704671235,123026705672345,123026705672346,123026705672356,123026705672456,123026705673456,123026712341256,123026712342456,123026712352456,123026712352457,123026712352467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid8 : Good values8 :=
  leaves values8 (.b (.b (.b (.b (.b (.b (.t 1230245345701245) (.b (.t 1230245356702345) (.t 1230245456701245))) (.b (.b (.t 1230245456702347) (.t 1230246024623467)) (.b (.t 1230246024702456) (.t 1230246024702467))))
  (.b (.b (.b (.t 1230246026702346) (.t 1230246026702456)) (.b (.t 1230246123402367) (.t 1230246123423467)))
  (.b (.b (.t 1230246234602456) (.t 1230246234702467)) (.b (.t 1230246236702346) (.t 1230246246702456)))))
  (.b (.b (.b (.t 1230246346701246) (.b (.t 1230247024702457) (.t 1230247024702467))) (.b (.b (.t 1230247024724567) (.t 1230247025602456)) (.b (.t 1230247025624567) (.t 1230247025702457))))
  (.b (.b (.b (.t 1230247026702467) (.t 1230247026724567)) (.b (.t 1230247045602456) (.t 1230247045702457)))
  (.b (.b (.t 1230247045724567) (.t 1230247046702467)) (.b (.t 1230247056724567) (.t 1230247124501257))))))
  (.b (.b (.b (.b (.t 1230247124501267) (.b (.t 1230247124502567) (.t 1230247124512567))) (.b (.b (.t 1230247125601267) (.t 1230247234702457)) (.b (.t 1230247234702467) (.t 1230247234724567))))
  (.b (.b (.b (.t 1230247236723456) (.t 1230247245601267)) (.b (.t 1230247245602456) (.t 1230247245602457)))
  (.b (.b (.t 1230247245602567) (.t 1230247245624567)) (.b (.t 1230247245702567) (.t 1230247246702457)))))
  (.b (.b (.b (.t 1230247246702467) (.b (.t 1230247246702567) (.t 1230247246724567))) (.b (.b (.t 1230247256702457) (.t 1230247256702567)) (.b (.t 1230247456702347) (.t 1230247456723456))))
  (.b (.b (.b (.t 1230247456723467) (.t 1230256025602367)) (.b (.t 1230256025602457) (.t 1230256025623456)))
  (.b (.b (.t 1230256025623567) (.t 1230256025624567)) (.b (.t 1230256025702567) (.t 1230256026702456)))))))
  (.b (.b (.b (.b (.b (.t 1230256026723456) (.b (.t 1230256036702356) (.t 1230256045702567))) (.b (.b (.t 1230256123401245) (.t 1230256123423467)) (.b (.t 1230256123523456) (.t 1230256123523467))))
  (.b (.b (.b (.t 1230256123523567) (.t 1230256124502346)) (.b (.t 1230256124502467) (.t 1230256124523467)))
  (.b (.b (.t 1230256234502346) (.t 1230256234502456)) (.b (.t 1230256234503456) (.t 1230256234523467)))))
  (.b (.b (.b (.t 1230256234602456) (.b (.t 1230256234724567) (.t 1230256235702567))) (.b (.b (.t 1230256236723456) (.t 1230256246702456)) (.b (.t 1230256345601256) (.t 1230256345602367))))
  (.b (.b (.b (.t 1230256356701256) (.t 1230256456701256)) (.b (.t 1230256456702347) (.t 1230257025702457)))
  (.b (.b (.t 1230257025702567) (.t 1230257025723457)) (.b (.t 1230257026702567) (.t 1230257045702567))))))
  (.b (.b (.b (.b (.t 1230257056702567) (.b (.t 1230257123401245) (.t 1230257123502456))) (.b (.b (.t 1230257123502457) (.t 1230257123502467)) (.b (.t 1230257123502567) (.t 1230257123523457))))
  (.b (.b (.b (.t 1230257125601267) (.t 1230257234502347)) (.b (.t 1230257234502456) (.t 1230257234502467)))
  (.b (.b (.t 1230257234502567) (.t 1230257234503457)) (.b (.t 1230257234702457) (.t 1230257235702567)))))
  (.b (.b (.b (.b (.t 1230257256702567) (.t 1230257345701257)) (.b (.t 1230267026702457) (.t 1230267026723467)))
  (.b (.b (.t 1230267026723567) (.t 1230267026724567)) (.b (.t 1230267034602346) (.t 1230267045602456))))
  (.b (.b (.b (.t 1230267045702567) (.t 1230267045723456)) (.b (.t 1230267056723456) (.t 1230267123401256)))
  (.b (.b (.t 1230267123402456) (.t 1230267123502456)) (.b (.t 1230267123502457) (.t 1230267123502467)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values9 : L :=
  [123012402371234,123012402450567,123012402453456,123012402453457,123012402454567,123012402463467,123012402561234,123012402571234,123012502372345,123012502450567,123012502453456,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012602371234,123012602372345,123012602372456,123012602451256,123012602463467,123012602471245,123012602471256,123012602472456,123012602563456,123012602563567,123012602564567,123012602571256,123012602671234,123012702372456,123012702451256,123012702471256,123012702472456,123012702571256,123012702573457,123014502371234,123014502450567,123014502453456,123014502453457,123014502454567,123014502561234,123014502571234,123014602463467,123015602371234,123015602371245,123015602372345,123015602563456,123015602563567,123015602564567,123015602671234,123015702371245,123015702471245,123015702573457,123016702371245,123016702372456,123016702451256,123016702471245,123016702471256,123016702472456,123016702571256,123023402370246,123023402370346,123023402372346,123023402373457,123023402373467,123023402373567,123023402374567,123023402450367,123023402450567,123023402453567,123023402454567,123023402460267,123023402462367,123023402474567,123023402561245,123023402562345,123023402564567,123023402572345,123023402670346,123023502450367,123023502450567,123023502453567,123023502560367,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456,123023702672346,123023702672356,123023702673456,123023702674567,123023703453567,123023703460346,123023703473457,123023703473467,123023703474567,123023703573567,123023703673456,123023704561234,123023704570457,123023704573456,123023704573567,123023704574567,123023704670467,123023705670567,123023705671245,123023705672345,123023705673456,123023705674567,123023712341245,123023712341256,123023712342456,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734563467,123023734573567,123023734674567,123024502671256,123024502672346,123024502672356,123024503450367,123024503453567,123024503470567,123024503474567,123024503560567,123024503670567,123024503672345,123024503673456,123024504560567,123024504562346,123024504562467,123024504572347,123024504670567,123024505670567,123024505671234,123024505671245,123024505673456,123024505673467,123024512342346,123024512342347,123024512342356,123024512342357,123024512342467,123024512343456,123024512343457,123024512344567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024602672346,123024602672347,123024602672456,123024603462367,123024603671234,123024604562346,123024604562467,123024604672347,123024612342346,123024612342347,123024612342467,123024612343467,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024702671256,123024702672347,123024702672456,123024702674567,123024703474567,123024704560456,123024704570457,123024704572347,123024704574567,123024704670467,123024704672347,123024705671245,123024705674567,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025602671235,123025602671245,123025602672345,123025602672346,123025602672356,123025602672357,123025603452345,123025603461245,123025603474567,123025603560367,123025603562345,123025603672356,123025603673456,123025604562346,123025604562467,123025604570567,123025604572567,123025604671245,123025605672357,123025612341245,123025612342346,123025612342347,123025612342367,123025612342467,123025612343467,123025612352345,123025612352347,123025612352357,123025612352456,123025612352467,123025612352567,123025612353456,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025702671235,123025702671256,123025702672357,123025703452345,123025703572345,123025704561235,123025704562345,123025704570567,123025704571235,123025704572345,123025704572347,123025704572567,123025704671235,123025704672345,123025705670567,123025705671235,123025705672345,123025705672357,123025712341245,123025712352345,123025712352347,123025712352357,123025712352456,123025712352467,123025712352567,123025712353457,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026702671235,123026702672346,123026702672347,123026702672356,123026702672357,123026702672456,123026702673467,123026702673567,123026702674567,123026703460346,123026703462346,123026704560456,123026704561234,123026704561235,123026704562456,123026704570567,123026704571235,123026704572345,123026704572346,123026704572356,123026704572456,123026704572567,123026704573456,123026704671235,123026705672345,123026705672346,123026705672356,123026705672456,123026705673456,123026712341256,123026712342456,123026712352456,123026712352457,123026712352467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid9 : Good values9 :=
  branches values7 values8 values9 valid7 valid8 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values10 : L :=
  [123012303450456,123012303450457,123012303450567,123012303460467,123012303463456,123012303473457,123012303473467,123012303474567,123012303560456,123012303560567,123012303570457,123012303573567,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012403450456,123012403450457,123012403460467,123012403470567,123012403474567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404564567,123012404570567,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012602671245,123012602672345,123012602673456,123012602673467,123012602673567,123012602674567,123012603461245,123012603463456,123012603562345,123012603671234,123012603672346,123012603672356,123012603673456,123012604561235,123012604561236,123012604562345,123012604571235,123012604571236,123012604571256,123012702673456,123012702673467,123012702673567,123012702674567,123012703473457,123012703473467,123012703572345,123012703573567,123012703672346,123012703672356,123012703673456,123012704561236,123012704571236,123012704571256,123012704572345,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013503450567,123013503560567,123013503670567,123013603463456,123013603673456,123013703473457,123013703473467,123013703474567,123013703573567,123013703673456,123014503470567,123014504560567,123014603671234,123014703474567,123015602671245,123015602672345,123015603461245,123015603562345,123015604561235,123015604562345,123015703572345,123015704571235,123015704572345,123016702673456,123016702673467,123016702673567,123016702674567,123016703672346,123016703672356,123016704561236,123016704571235,123016704571236,123016704571256,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023702672346,123023702672356,123023702673456,123023702674567,123023703460346,123023703473457,123023703473467,123023703573567,123023704561234,123023704570457,123024502671256,123024502672346,123024502672356,123024503450367,123024503453567,123024503470567,123024503474567,123024503560567,123024503670567,123024503672345,123024503673456,123024504560567,123024504562346,123024504562467,123024504572347,123024602672346,123024602672347,123024602672456,123024603462367,123024603671234,123024604562346,123024604562467,123024702671256,123024702672347,123024702672456,123024702674567,123024703474567,123024704560456,123024704570457,123024704572347,123025602671235,123025602671245,123025602672345,123025602672346,123025602672356,123025602672357,123025603461245,123025603474567,123025603560367,123025603562345,123025603672356,123025603673456,123025604562346,123025604562467,123025604570567,123025702671235,123025702671256,123025702672357,123025703572345,123025704561235,123025704562345,123025704570567,123025704571235,123025704572345,123025704572347,123026702671235,123026702672346,123026702672347,123026702672356,123026702672357,123026702672456,123026702673467,123026702673567,123026702674567,123026703452356,123026703460346,123026703562356,123026704560456,123026704561234,123026704561235,123026704562456,123026704570567,123026704571235,123026704572345,123026704572346,123026704572456,123026704671236,123026704672345,123026704672346,123026704672347,123026705671235,123026705671236,123026705672345,123026705672346,123026705672357,123026705672456,123026712352345,123026712352347,123026712352357,123026712352457,123026712352567,123026712353457,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034505671235,123034523453567,123034603460367,123034604560456,123034604671234,123034612363456,123034612451256,123034623462367,123034703564567,123034703674567,123034704570457,123034705671245,123034712373457,123034712373467,123034712374567,123034712474567,123034723454567,123034723564567,123034723674567,123035603560367,123035603673456,123035604561234,123035605671235,123035605672345,123035612562345,123035704571234,123035712373567,123035712572345,123036703673456,123036704671234,123036705671235,123036705672345,123036712341245,123036712341256,123036712341456,123036712342456,123036712363456,123036712373456,123036712672346,123036712672356,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123045604560467,123045604671234,123045605671235,123045605671245,123045605672345,123045612342345,123045612342346,123045612342356,123045612342367,123045612342456,123045612343456,123045612344567,123045612351256,123045612352567,123045612361267,123045612562345,123045623452567,123045623462456,123045624562467,123045705670567,123045705671234,123045705672567,123045712342345,123045712342347,123045712342356,123045712342367,123045712342456,123045712342467,123045712343457,123045712343567,123045712344567,123045712351256,123045712351567,123045712352567,123045712361267,123045712561267,123045712572345,123045723472457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid10 : Good values10 :=
  leaves values10 (.b (.b (.b (.b (.b (.b (.t 1230267123502567) (.b (.t 1230267123523457) (.t 1230267123602456))) (.b (.b (.t 1230267123602457) (.t 1230267123602467)) (.b (.t 1230267123602567) (.t 1230267123623456))))
  (.b (.b (.b (.t 1230267123623457) (.t 1230267123623467)) (.b (.t 1230267123623567) (.t 1230267124501256)))
  (.b (.b (.t 1230267125602457) (.t 1230267125623457)) (.b (.t 1230267234501256) (.t 1230267234502456)))))
  (.b (.b (.b (.t 1230267234502457) (.b (.t 1230267234502467) (.t 1230267234502567))) (.b (.b (.t 1230267234523456) (.t 1230267234523467)) (.b (.t 1230267234524567) (.t 1230267234602346))))
  (.b (.b (.b (.t 1230267234602347) (.t 1230267234602457)) (.b (.t 1230267234602567) (.t 1230267234603467)))
  (.b (.b (.t 1230267234623467) (.t 1230267234624567)) (.b (.t 1230267234702467) (.t 1230267234724567))))))
  (.b (.b (.b (.b (.t 1230267235602345) (.b (.t 1230267235602357) (.t 1230267235602567))) (.b (.b (.t 1230267235603567) (.t 1230267235623456)) (.b (.t 1230267235623457) (.t 1230267235623467))))
  (.b (.b (.b (.t 1230267235624567) (.t 1230267235702567)) (.b (.t 1230267245602456) (.t 1230267245602457)))
  (.b (.b (.t 1230267245602567) (.t 1230267245623467)) (.b (.t 1230267245624567) (.t 1230267345601267)))))
  (.b (.b (.b (.t 1230267345602367) (.b (.t 1230267346701267) (.t 1230267346723456))) (.b (.b (.t 1230267356701267) (.t 1230267456701267)) (.b (.t 1230267456702347) (.t 1230267456723456))))
  (.b (.b (.b (.t 1230345034503567) (.t 1230345036702345)) (.b (.t 1230345045601234) (.t 1230345045701234)))
  (.b (.b (.t 1230345056701235) (.t 1230345356702345)) (.b (.t 1230346034602367) (.t 1230346046701234)))))))
  (.b (.b (.b (.b (.b (.t 1230346124501256) (.b (.t 1230346236702346) (.t 1230346345601236))) (.b (.b (.t 1230347056701245) (.t 1230347345701237)) (.b (.t 1230347346701237) (.t 1230347456701237))))
  (.b (.b (.b (.t 1230347456701247) (.t 1230347456702345)) (.b (.t 1230347456702356) (.t 1230347456702367)))
  (.b (.b (.t 1230356036702356) (.t 1230356045601234)) (.b (.t 1230356056701235) (.t 1230356056702345)))))
  (.b (.b (.b (.t 1230356234501256) (.b (.t 1230357045701234) (.t 1230357234501257))) (.b (.b (.t 1230357356701237) (.t 1230367045601234)) (.b (.t 1230367046701234) (.t 1230367056701235))))
  (.b (.b (.b (.t 1230367056702345) (.t 1230367123401246)) (.b (.t 1230367123412456) (.t 1230367234502345)))
  (.b (.b (.t 1230367234601267) (.t 1230367235601267)) (.b (.t 1230367235602356) (.t 1230367345601236))))))
  (.b (.b (.b (.b (.t 1230367345601237) (.b (.t 1230367345602345) (.t 1230367345602356))) (.b (.b (.t 1230367345602367) (.t 1230456045602346)) (.b (.t 1230456045602467) (.t 1230456046701234))))
  (.b (.b (.b (.t 1230456056701245) (.t 1230456123402367)) (.b (.t 1230456123423456) (.t 1230456123501256)))
  (.b (.b (.t 1230456123502567) (.t 1230456123601267)) (.b (.t 1230456234501256) (.t 1230456234502567)))))
  (.b (.b (.b (.b (.t 1230456234602456) (.t 1230456246702456)) (.b (.t 1230456456701234) (.t 1230457045702347)))
  (.b (.b (.t 1230457056701234) (.t 1230457056702567)) (.b (.t 1230457123423457) (.t 1230457123423567))))
  (.b (.b (.b (.t 1230457123424567) (.t 1230457123501257)) (.b (.t 1230457123501267) (.t 1230457123512567)))
  (.b (.b (.t 1230457123601267) (.t 1230457125601267)) (.b (.t 1230457234501257) (.t 1230457234702457)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values11 : L :=
  [123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012404670567,123012404673456,123012404674567,123012405671245,123012405673456,123012405673467,123012412342356,123012412342357,123012412343456,123012412343457,123012412343567,123012412344567,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012605671235,123012605671236,123012605672356,123012612342367,123012612343467,123012612353456,123012612353457,123012704572356,123012704573567,123012704671236,123012704672346,123012705671236,123012705672356,123013404673456,123013404674567,123013405671234,123013412343567,123013505671235,123013704573567,123014504670567,123014505671234,123014505671245,123014505673456,123014505673467,123014512342356,123014512342357,123014512343456,123014512343457,123014512344567,123015604671235,123015604671245,123015604672345,123015605671235,123015612342367,123015612343467,123015612353456,123015712353457,123016704572356,123016704671236,123016704672346,123016705671236,123016705672356,123016712353457,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023505671235,123023505672345,123023604573456,123023605673456,123023612341245,123023612341256,123023612342456,123023704573456,123023704573567,123023704574567,123023704670467,123023705670567,123023705671245,123023705672345,123023705673456,123023705674567,123023712341245,123023712341256,123023712342456,123024504670567,123024505670567,123024505671234,123024505671245,123024505673456,123024505673467,123024512342346,123024512342347,123024512342356,123024512342357,123024512342467,123024512343456,123024512343457,123024512344567,123024604672347,123024612342346,123024612342347,123024612342467,123024704574567,123024704670467,123024704672347,123024705671245,123024705674567,123025604572567,123025604671245,123025605672357,123025612341245,123025612342346,123025612342347,123025612342367,123025612342467,123025612343467,123025612352345,123025612352347,123025612352357,123025612352456,123025612352467,123025612352567,123025612353456,123025704572567,123025704671235,123025704672345,123025705670567,123025705671235,123025705672345,123025705672357,123025712341245,123025712352345,123025712352347,123025712352357,123025712352456,123025712352467,123025712352567,123025712353457,123026704572356,123026704572567,123026704573456,123026704671235,123026704671236,123026704672345,123026704672346,123026704672347,123026705671235,123026705671236,123026705672356,123026705672357,123026705673456,123026712341256,123026712342456,123026712352345,123026712352347,123026712352357,123026712352456,123026712352467,123026712352567,123026712353457,123034505670567,123034704574567,123034704670467,123034705671245,123034705674567,123035605672345,123035705670567,123036704573456,123036705672345,123036705673456,123036712341245,123036712341256,123036712342456,123045612341234,123045612342345,123045612342346,123045612342356,123045612342367,123045612342456,123045612351256,123045612352567,123045705672567,123045712341234,123045712342345,123045712342347,123045712342356,123045712342367,123045712342456,123045712342467,123045712351256,123045712352567,123045712373567,123045712672356,123045723452367,123045723462367,123045723472456,123045723472457,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046705671235,123046705671245,123046705672345,123046712341234,123046712343467,123046712344567,123046712361267,123046712451256,123046712562345,123046712672346,123046723452567,123046723472467,123056705671235,123056712343467,123056712351235,123056712353467,123056712353567,123056712361267,123056712451245,123056712452347,123056712453467,123056712672356,123056713453456,123056723452345,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723453467,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412343456,123123412343457,123123412343467,123123412453467,123123412563467,123123424563467,123123434564567,123123434674567,123123512563467,123123512563567,123123515673457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid11 : Good values11 :=
  leaves values11 (.b (.b (.b (.b (.b (.b (.t 1230457234724567) (.b (.t 1230457235601267) (.t 1230457236723456))) (.b (.b (.t 1230457256702567) (.t 1230457345602367)) (.b (.t 1230457356701237) (.t 1230457456702347))))
  (.b (.b (.b (.t 1230467046702347) (.t 1230467056701245)) (.b (.t 1230467123423456) (.t 1230467123423467)))
  (.b (.b (.t 1230467123501256) (.t 1230467123502567)) (.b (.t 1230467123601267) (.t 1230467124501256)))))
  (.b (.b (.b (.t 1230467234501256) (.b (.t 1230467234502567) (.t 1230467234601267))) (.b (.b (.t 1230467234702467) (.t 1230467345601234)) (.b (.t 1230467456701234) (.t 1230567056702345))))
  (.b (.b (.b (.t 1230567056702357) (.t 1230567123401234)) (.b (.t 1230567123401245) (.t 1230567123423456)))
  (.b (.b (.t 1230567123423467) (.t 1230567123501235)) (.b (.t 1230567123501256) (.t 1230567123502567))))))
  (.b (.b (.b (.b (.t 1230567123523456) (.b (.t 1230567123523467) (.t 1230567123523567))) (.b (.b (.t 1230567123601267) (.t 1230567124501245)) (.b (.t 1230567124502347) (.t 1230567234502356))))
  (.b (.b (.b (.t 1230567234502367) (.t 1230567234502567)) (.b (.t 1230567234523456) (.t 1230567234523467)))
  (.b (.b (.t 1230567234724567) (.t 1230567235601267)) (.b (.t 1230567235702567) (.t 1230567236723456)))))
  (.b (.b (.b (.t 1230567345601245) (.b (.t 1230567345602367) (.t 1230567345612345))) (.b (.b (.t 1230567346701245) (.t 1230567456702347)) (.b (.t 1231234123404567) (.t 1231234123434567))))
  (.b (.b (.b (.t 1231234124502367) (.t 1231234124502567)) (.b (.t 1231234124523456) (.t 1231234124523457)))
  (.b (.b (.t 1231234124523467) (.t 1231234124524567)) (.b (.t 1231234125602367) (.t 1231234234502456)))))))
  (.b (.b (.b (.b (.b (.t 1231234234502457) (.b (.t 1231234234502467) (.t 1231234234502567))) (.b (.b (.t 1231234234524567) (.t 1231234234602456)) (.b (.t 1231234234702457) (.t 1231234234702467))))
  (.b (.b (.b (.t 1231234234702567) (.t 1231234234724567)) (.b (.t 1231234235601245) (.t 1231234235602456)))
  (.b (.b (.t 1231234235602457) (.t 1231234235602467)) (.b (.t 1231234235602567) (.t 1231234235624567)))))
  (.b (.b (.b (.t 1231234235701245) (.b (.t 1231234236701256) (.t 1231234236702456))) (.b (.b (.t 1231234236702457) (.t 1231234236702467)) (.b (.t 1231234236702567) (.t 1231234236724567))))
  (.b (.b (.b (.t 1231234245602367) (.t 1231234245602456)) (.b (.t 1231234245602457) (.t 1231234245602467)))
  (.b (.b (.t 1231234245602567) (.t 1231234245623467)) (.b (.t 1231234245624567) (.t 1231234246702457))))))
  (.b (.b (.b (.b (.t 1231234246702467) (.b (.t 1231234246702567) (.t 1231234246724567))) (.b (.b (.t 1231234345601245) (.t 1231234345701245)) (.b (.t 1231234346701256) (.t 1231234356701234))))
  (.b (.b (.b (.t 1231234456701245) (.t 1231234456723456)) (.b (.t 1231234456723467) (.t 1231235125602456)))
  (.b (.b (.t 1231235125602457) (.t 1231235125602467)) (.b (.t 1231235125602567) (.t 1231235125623456)))))
  (.b (.b (.b (.b (.t 1231235125623457) (.t 1231235125623467)) (.b (.t 1231235125623567) (.t 1231235234502567)))
  (.b (.b (.t 1231235234702567) (.t 1231235235702567)) (.b (.t 1231235245602567) (.t 1231235246702567))))
  (.b (.b (.b (.t 1231235256702456) (.t 1231235256702457)) (.b (.t 1231235256702467) (.t 1231235256723457)))
  (.b (.b (.t 1231235345601256) (.t 1231235345701257)) (.b (.t 1231235345701267) (.t 1231235345712567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values12 : L :=
  [123012303450456,123012303450457,123012303450567,123012303460467,123012303463456,123012303473457,123012303473467,123012303474567,123012303560456,123012303560567,123012303570457,123012303573567,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012403450456,123012403450457,123012403460467,123012403470567,123012403474567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404564567,123012404570567,123012404670567,123012404673456,123012404674567,123012405671245,123012405673456,123012405673467,123012412342356,123012412342357,123012412343456,123012412343457,123012412343567,123012412344567,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012602671245,123012602672345,123012602673456,123012602673467,123012602673567,123012602674567,123012603461245,123012603463456,123012603562345,123012603671234,123012603672346,123012603672356,123012603673456,123012604561235,123012604561236,123012604562345,123012604571235,123012604571236,123012604571256,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012605671235,123012605671236,123012605672356,123012612342367,123012612343467,123012612353456,123012612353457,123012702673456,123012702673467,123012702673567,123012702674567,123012703473457,123012703473467,123012703572345,123012703573567,123012703672346,123012703672356,123012703673456,123012704561236,123012704571236,123012704571256,123012704572345,123012704572356,123012704573567,123012704671236,123012704672346,123012705671236,123012705672356,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013404673456,123013404674567,123013405671234,123013412343567,123013503450567,123013503560567,123013503670567,123013505671235,123013603463456,123013603673456,123013703473457,123013703473467,123013703474567,123013703573567,123013703673456,123013704573567,123014503470567,123014504560567,123014504670567,123014505671234,123014505671245,123014505673456,123014505673467,123014512342356,123014512342357,123014512343456,123014512343457,123014512344567,123014603671234,123014703474567,123015602671245,123015602672345,123015603461245,123015603562345,123015604561235,123015604562345,123015604671235,123015604671245,123015604672345,123015605671235,123015612342367,123015612343467,123015612353456,123015703572345,123015704571235,123015704572345,123015712353457,123016702673456,123016702673467,123016702673567,123016702674567,123016703672346,123016703672356,123016704561236,123016704571235,123016704571236,123016704571256,123016704572356,123016704671236,123016704672346,123016705671236,123016705672356,123016712353457,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023505671235,123023505672345,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023604573456,123023605673456,123023612341245,123023612341256,123023612342456,123023702672346,123023702672356,123023702673456,123023702674567,123023703460346,123023703473457,123023703473467,123023703573567,123023704561234,123023704570457,123023704573456,123023704573567,123023704574567,123023704670467,123023705670567,123023705671245,123023705672345,123023705673456,123023705674567,123023712341245,123023712341256,123023712342456,123024502671256,123024502672346,123024502672356,123024503450367,123024503453567,123024503470567,123024503474567,123024503560567,123024503670567,123024503672345,123024503673456,123024504560567,123024504562346,123024504562467,123024504572347,123024504670567,123024505670567,123024505671234,123024505671245,123024505673456,123024505673467,123024512342346,123024512342347,123024512342356,123024512342357,123024512342467,123024512343456,123024512343457,123024512344567,123024602672346,123024602672347,123024602672456,123024603462367,123024603671234,123024604562346,123024604562467,123024604672347,123024612342346,123024612342347,123024612342467,123024702671256,123024702672347,123024702672456,123024702674567,123024703474567,123024704560456,123024704570457,123024704572347,123024704574567,123024704670467,123024704672347,123024705671245,123024705674567,123025602671235,123025602671245,123025602672345,123025602672346,123025602672356,123025602672357,123025603461245,123025603474567,123025603560367,123025603562345,123025603672356,123025603673456,123025604562346,123025604562467,123025604570567,123025604572567,123025604671245,123025605672357,123025612341245,123025612342346,123025612342347,123025612342367,123025612342467,123025612343467,123025612352345,123025612352347,123025612352357,123025612352456,123025612352467,123025612352567,123025612353456,123025702671235,123025702671256,123025702672357,123025703572345,123025704561235,123025704562345,123025704570567,123025704571235,123025704572345,123025704572347,123025704572567,123025704671235,123025704672345,123025705670567,123025705671235,123025705672345,123025705672357,123025712341245,123025712352345,123025712352347,123025712352357,123025712352456,123025712352467,123025712352567,123025712353457,123026702671235,123026702672346,123026702672347,123026702672356,123026702672357,123026702672456,123026702673467,123026702673567,123026702674567,123026703452356,123026703460346,123026703562356,123026704560456,123026704561234,123026704561235,123026704562456,123026704570567,123026704571235,123026704572345,123026704572346,123026704572356,123026704572456,123026704572567,123026704573456,123026704671235,123026705672345,123026705672346,123026705672356,123026705672456,123026705673456,123026712341256,123026712342456,123026712352456,123026712352457,123026712352467,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034505670567,123034505671235,123034523453567,123034603460367,123034604560456,123034604671234,123034612363456,123034612451256,123034623462367,123034703564567,123034703674567,123034704570457,123034704574567,123034704670467,123034705674567,123034712373457,123034712373467,123034712374567,123034712474567,123034723454567,123034723564567,123034723674567,123035603560367,123035603673456,123035604561234,123035605671235,123035612562345,123035704571234,123035705670567,123035712373567,123035712572345,123036703673456,123036704573456,123036704671234,123036705671235,123036705673456,123036712341456,123036712363456,123036712373456,123036712672346,123036712672356,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123045604560467,123045604671234,123045605671235,123045605671245,123045605672345,123045612341234,123045612343456,123045612344567,123045612361267,123045612562345,123045623452567,123045623462456,123045624562467,123045705670567,123045705671234,123045712341234,123045712343457,123045712343567,123045712344567,123045712351567,123045712361267,123045712373567,123045712561267,123045712572345,123045712672356,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046705671235,123046705671245,123046705672345,123046712341234,123046712343467,123046712344567,123046712361267,123046712451256,123046712562345,123046712672346,123046723452567,123046723472467,123056705671235,123056712343467,123056712351235,123056712353467,123056712353567,123056712361267,123056712451245,123056712452347,123056712453467,123056712672356,123056713453456,123056723452345,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723453467,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412343456,123123412343457,123123412343467,123123412453467,123123412563467,123123424563467,123123434564567,123123434674567,123123512563467,123123512563567,123123515673457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid12 : Good values12 :=
  branches values10 values11 values12 valid10 valid11 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values13 : L :=
  [123012303450456,123012303450457,123012303450567,123012303460467,123012303463456,123012303473457,123012303473467,123012303474567,123012303560456,123012303560567,123012303570457,123012303573567,123012303670456,123012303670467,123012303670567,123012304560467,123012304564567,123012304570567,123012304573567,123012304673456,123012304674567,123012305671234,123012305671235,123012312343567,123012402371234,123012402450567,123012402453456,123012402453457,123012402454567,123012402463467,123012402561234,123012402571234,123012403450456,123012403450457,123012403460467,123012403470567,123012403474567,123012403560456,123012403570457,123012403670456,123012403670467,123012403671234,123012404560467,123012404560567,123012404564567,123012404570567,123012404670567,123012404673456,123012404674567,123012405671245,123012405673456,123012405673467,123012412342356,123012412342357,123012412343456,123012412343457,123012412343567,123012412344567,123012502372345,123012502450567,123012502453456,123012502453457,123012502454567,123012502471245,123012502561234,123012502563456,123012502563567,123012502564567,123012502571234,123012502573457,123012502671234,123012502671245,123012502672345,123012503450567,123012503461245,123012503470567,123012503560567,123012503562345,123012503572345,123012503670567,123012504560567,123012504561235,123012504562345,123012504571235,123012504572345,123012504670567,123012504671235,123012504671245,123012504672345,123012505671234,123012505671245,123012505673456,123012505673467,123012512342356,123012512342357,123012512342367,123012512343456,123012512343457,123012512343467,123012512344567,123012512353456,123012512353457,123012602371234,123012602372345,123012602372456,123012602451256,123012602463467,123012602471245,123012602471256,123012602472456,123012602563456,123012602563567,123012602564567,123012602571256,123012602671234,123012602671245,123012602672345,123012602673456,123012602673467,123012602673567,123012602674567,123012603461245,123012603463456,123012603562345,123012603671234,123012603672346,123012603672356,123012603673456,123012604561235,123012604561236,123012604562345,123012604571235,123012604571236,123012604571256,123012604572356,123012604671235,123012604671236,123012604671245,123012604672345,123012604672346,123012605671235,123012605671236,123012605672356,123012612342367,123012612343467,123012612353456,123012612353457,123012702372456,123012702451256,123012702471256,123012702472456,123012702571256,123012702573457,123012702673456,123012702673467,123012702673567,123012702674567,123012703473457,123012703473467,123012703572345,123012703573567,123012703672346,123012703672356,123012703673456,123012704561236,123012704571236,123012704571256,123012704572345,123012704572356,123012704573567,123012704671236,123012704672346,123012705671236,123012705672356,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013404673456,123013404674567,123013405671234,123013412343567,123013503450567,123013503560567,123013503670567,123013505671235,123013603463456,123013603673456,123013703473457,123013703473467,123013703474567,123013703573567,123013703673456,123013704573567,123014502371234,123014502450567,123014502453456,123014502453457,123014502454567,123014502561234,123014502571234,123014503470567,123014504560567,123014504670567,123014505671234,123014505671245,123014505673456,123014505673467,123014512342356,123014512342357,123014512343456,123014512343457,123014512344567,123014602463467,123014603671234,123014703474567,123015602371234,123015602371245,123015602372345,123015602563456,123015602563567,123015602564567,123015602671234,123015602671245,123015602672345,123015603461245,123015603562345,123015604561235,123015604562345,123015604671235,123015604671245,123015604672345,123015605671235,123015612342367,123015612343467,123015612353456,123015702371245,123015702471245,123015702573457,123015703572345,123015704571235,123015704572345,123015712353457,123016702371245,123016702372456,123016702451256,123016702471245,123016702471256,123016702472456,123016702571256,123016702673456,123016702673467,123016702673567,123016702674567,123016703672346,123016703672356,123016704561236,123016704571235,123016704571236,123016704571256,123016704572356,123016704671236,123016704672346,123016705671236,123016705672356,123016712353457,123023402370246,123023402370346,123023402372346,123023402373457,123023402373467,123023402373567,123023402374567,123023402450367,123023402450567,123023402453567,123023402454567,123023402460267,123023402462367,123023402474567,123023402561245,123023402562345,123023402564567,123023402572345,123023402670346,123023402672356,123023402674567,123023403450367,123023403450456,123023403450457,123023403453567,123023403460467,123023403462367,123023403474567,123023403560456,123023403560567,123023403570457,123023403670456,123023403670467,123023403670567,123023403672345,123023403673456,123023404560456,123023404560467,123023404564567,123023404570457,123023404570567,123023404574567,123023404670467,123023404673456,123023404674567,123023405670567,123023405671234,123023405671245,123023405674567,123023412343567,123023502450367,123023502450567,123023502453567,123023502560367,123023503450367,123023503450567,123023503453567,123023503560367,123023503672345,123023503672356,123023505671235,123023505672345,123023602370246,123023602370346,123023602372346,123023602373456,123023602450245,123023602453456,123023602460267,123023602461234,123023602462367,123023602560256,123023602560367,123023602561245,123023602562345,123023602563456,123023602670346,123023602672346,123023602673456,123023603460346,123023603462367,123023603463456,123023603560367,123023603672356,123023603673456,123023604560456,123023604561234,123023604573456,123023605673456,123023612341245,123023612341256,123023612342456,123023702373456,123023702373457,123023702373467,123023702373567,123023702374567,123023702450245,123023702450247,123023702450257,123023702450457,123023702452345,123023702452346,123023702452356,123023702452456,123023702452457,123023702453456,123023703453567,123023703474567,123023703673456,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734563467,123023734573567,123023734674567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024612343467,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025603452345,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025703452345,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026703452356,123026703462346,123026703562356,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034505670567,123034505671235,123034523453567,123034603460367,123034604560456,123034604671234,123034612363456,123034612451256,123034623462367,123034703564567,123034703674567,123034704570457,123034704574567,123034704670467,123034705674567,123034712373457,123034712373467,123034712374567,123034712474567,123034723454567,123034723564567,123034723674567,123035603560367,123035603673456,123035604561234,123035605671235,123035612562345,123035704571234,123035705670567,123035712373567,123035712572345,123036703673456,123036704573456,123036704671234,123036705671235,123036705673456,123036712341456,123036712363456,123036712373456,123036712672346,123036712672356,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123045604560467,123045604671234,123045605671235,123045605671245,123045605672345,123045612341234,123045612343456,123045612344567,123045612361267,123045612562345,123045623452567,123045623462456,123045624562467,123045705670567,123045705671234,123045712341234,123045712343457,123045712343567,123045712344567,123045712351567,123045712361267,123045712373567,123045712561267,123045712572345,123045712672356,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046705671235,123046705671245,123046705672345,123046712341234,123046712343467,123046712344567,123046712361267,123046712451256,123046712562345,123046712672346,123046723452567,123046723472467,123056705671235,123056712343467,123056712351235,123056712353467,123056712353567,123056712361267,123056712451245,123056712452347,123056712453467,123056712672356,123056713453456,123056723452345,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723453467,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412343456,123123412343457,123123412343467,123123412453467,123123412563467,123123424563467,123123434564567,123123434674567,123123512563467,123123512563567,123123515673457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid13 : Good values13 :=
  branches values9 values12 values13 valid9 valid12 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values14 : L :=
  [123012301343456,123012301343457,123012301343467,123012301353567,123012303463456,123012303473457,123012303473467,123012303573567,123012312353567,123012334564567,123012334674567,123012401343456,123012401343457,123012401343467,123012404573567,123012412343467,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012501353567,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012603462456,123012603463456,123012603562345,123012604562345,123012604562356,123012604673456,123012612343467,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453467,123012623463467,123012623472456,123012623563456,123012623563457,123012623563567,123012634563467,123012703452567,123012703472457,123012703472467,123012703473457,123012703473467,123012703474567,123012703572345,123012703572567,123012703573567,123012703672346,123012703672356,123012703673456,123012704562367,123012704572345,123012704572357,123012704672346,123012704672367,123012705672356,123012705672367,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723472456,123012723563457,123012723573457,123012723673456,123012723673467,123012723673567,123012734573567,123013401340456,123013401340457,123013401340467,123013402343456,123013402343457,123013402343467,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013404673456,123013404674567,123013412343456,123013412343457,123013412343467,123013501350567,123013502353567,123013503450567,123013503560567,123013503670567,123013603463456,123013603673456,123013703473457,123013703473467,123013703474567,123013703573567,123013703673456,123013704573567,123014501450567,123014501453456,123014501453457,123014501454567,123014503470567,123014503561234,123014503571234,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014512453456,123014512453457,123014512454567,123014601463467,123014603671234,123014612463467,123014703474567,123015601563456,123015601563567,123015601564567,123015603461245,123015603562345,123015603671235,123015603671345,123015604561235,123015604562345,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612452367,123015612563456,123015612563567,123015612564567,123015623452367,123015701573457,123015703471245,123015703572345,123015704571235,123015704572345,123015712353457,123015712452347,123015712573457,123016701673456,123016701673467,123016701673567,123016701674567,123016703451256,123016703471246,123016703471456,123016703571256,123016703672346,123016703672356,123016704561236,123016704571356,123016704671236,123016704672346,123016705671236,123016705672356,123016712363457,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016713563457,123016723472456,123016723563457,123023404573567,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023512353567,123023523453567,123023604673456,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023703453567,123023703474567,123023703673456,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734563467,123023734573567,123023734674567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024612343467,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025603452345,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025703452345,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026703452356,123026703462346,123026703562356,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034505670567,123034505671235,123034523453567,123034603460367,123034604560456,123034604671234,123034612363456,123034612451256,123034623462367,123034703564567,123034703674567,123034704570457,123034704574567,123034704670467,123034705674567,123034712373457,123034712373467,123034712374567,123034712474567,123034723454567,123034723564567,123034723674567,123035603560367,123035603673456,123035604561234,123035605671235,123035612562345,123035704571234,123035705670567,123035712373567,123035712572345,123036703673456,123036704573456,123036704671234,123036705671235,123036705673456,123036712341456,123036712363456,123036712373456,123036712672346,123036712672356,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123045604560467,123045604671234,123045605671235,123045605671245,123045605672345,123045612341234,123045612343456,123045612344567,123045612361267,123045612562345,123045623452567,123045623462456,123045624562467,123045705670567,123045705671234,123045712341234,123045712343457,123045712343567,123045712344567,123045712351567,123045712361267,123045712373567,123045712561267,123045712572345,123045712672356,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046705671235,123046705671245,123046705672345,123046712341234,123046712343467,123046712344567,123046712361267,123046712451256,123046712562345,123046712672346,123046723452567,123046723472467,123056705671235,123056712343467,123056712351235,123056712353467,123056712353567,123056712361267,123056712451245,123056712452347,123056712453467,123056712672356,123056713453456,123056723452345,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723453467,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412343456,123123412343457,123123412343467,123123412453467,123123412563467,123123424563467,123123434564567,123123434674567,123123512563467,123123512563567,123123515673457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid14 : Good values14 :=
  branches values6 values13 values14 valid6 valid13 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values15 : L :=
  [123012312353567,123012412453456,123012412453457,123012412454567,123012412463467,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453456,123012623453467,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723453457,123013412363456,123013412373457,123013412373467,123013512353567,123013512373567,123013612363456,123013712373457,123013712373467,123013712373567,123014512363456,123014512373457,123014512453456,123014512453457,123014512454567,123014612373467,123014612463467,123015612353467,123015612353567,123015612363456,123015612373567,123015612452367,123015612453467,123015612563456,123015612563567,123015612564567,123015623452367,123015623453456,123015623453467,123015712373457,123015712452347,123015712573457,123015723453457,123016712363456,123016712363457,123016712363467,123016712363567,123016712373467,123016712373567,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023512353567,123023523453567,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024612463467,123024623462367,123024623462456,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123034523453567,123034612363456,123034612451256,123034623462367,123034712373457,123034712373467,123034712451567,123034712672456,123034723452567,123034723454567,123035712373567,123036712562345,123036723452345,123036723453456,123045612361267,123045612363456,123045623452567,123045623462456,123045712361267,123045712373457,123045712561267,123045723452367,123045723462367,123046712361267,123046712373467,123046712451256,123046723452567,123056712361267,123056712373567,123056712452347,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723462367,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412463467,123123512353567,123123512354567,123123512373567,123123512453456,123123512453457,123123512563467,123123523564567,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123623564567,123123623673456,123123623674567,123123624563456,123123712373456,123123712373457,123123712373467,123123712373567,123123712374567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123723673456,123123723674567,123123724573457,123123724673467,123123725673567,123124512454567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623453467,123125623563567,123125623564567,123125712573457,123125723453457,123126712673467,123126712673567,123126723472456,123126723673456,123126723674567,123135613564567,123135623564567,123136713673456,123136713674567,123136723673456,123136723674567,123234523453456,123234523453457,123234523454567,123234523463456,123234523464567,123234523472356,123234523472357,123234523472567,123234523473457,123234523474567,123234523562357,123234523562367,123234523562457,123234523563456,123234523563457,123234523564567,123234523572357,123234523572367,123234523572457,123234523572567,123234523672367,123234523672457,123234523673457,123234523673467,123234523674567,123234524562456,123234524563456,123234524564567,123234524572457,123234524572567,123234524573457,123234524672467,123234525673457,123234534563456,123234534564567,123234534573457,123234545674567,123234623463456,123234623463457,123234623463467,123234623463567,123234623464567,123234623472367,123234623672367,123234623672456,123234623673467,123234623674567,123234624562456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid15 : Good values15 :=
  leaves values15 (.b (.b (.b (.b (.b (.b (.t 1231235346701256) (.b (.t 1231235356701235) (.t 1231235356701256))) (.b (.b (.t 1231235456712356) (.t 1231236126702456)) (.b (.t 1231236126702457) (.t 1231236126702467))))
  (.b (.b (.b (.t 1231236126702567) (.t 1231236126723456)) (.b (.t 1231236126723457) (.t 1231236126723467)))
  (.b (.b (.t 1231236126723567) (.t 1231236345601267)) (.b (.t 1231236345601346) (.t 1231236345601456)))))
  (.b (.b (.b (.t 1231236345612346) (.b (.t 1231236345612367) (.t 1231236345612456))) (.b (.b (.t 1231236345701267) (.t 1231236346701267)) (.b (.t 1231236356701267) (.t 1231236456712356))))
  (.b (.b (.b (.t 1231236456712367) (.t 1231237345612367)) (.b (.t 1231237345701347) (.t 1231237345701457)))
  (.b (.b (.t 1231237345712347) (.t 1231237345712457)) (.b (.t 1231237346701347) (.t 1231237346701467))))))
  (.b (.b (.b (.b (.t 1231237346712347) (.b (.t 1231237346712467) (.t 1231237356701357))) (.b (.b (.t 1231237356701567) (.t 1231237356712357)) (.b (.t 1231237356712567) (.t 1231237456712367))))
  (.b (.b (.b (.t 1231245125602346) (.t 1231245125602467)) (.b (.t 1231245125623467) (.t 1231245156702347)))
  (.b (.b (.t 1231245234701257) (.t 1231245234701267)) (.b (.t 1231245234702567) (.t 1231245234712567)))))
  (.b (.b (.b (.t 1231245236701256) (.b (.t 1231245345601245) (.t 1231245345612345))) (.b (.b (.t 1231245345701245) (.t 1231245345712345)) (.b (.t 1231245346701256) (.t 1231245456701245))))
  (.b (.b (.b (.t 1231246346701246) (.t 1231246346712346)) (.b (.t 1231256126702457) (.t 1231256126723457)))
  (.b (.b (.t 1231256234501267) (.t 1231256234502367)) (.b (.t 1231256234701267) (.t 1231256235701267)))))))
  (.b (.b (.b (.b (.b (.t 1231256345601256) (.b (.t 1231256345701267) (.t 1231256356701256))) (.b (.b (.t 1231256356712356) (.t 1231256456701256)) (.b (.t 1231256456712356) (.t 1231257345701257))))
  (.b (.b (.b (.t 1231267245602347) (.t 1231267345601267)) (.b (.t 1231267345612367) (.t 1231267346701267)))
  (.b (.b (.t 1231267356701267) (.t 1231267456701267)) (.b (.t 1231267456712367) (.t 1231356456712356)))))
  (.b (.b (.b (.t 1231367345612367) (.b (.t 1231367456712367) (.t 1232345234502367))) (.b (.b (.t 1232345234523567) (.t 1232345234702567)) (.b (.t 1232345235623457) (.t 1232345235723457))))
  (.b (.b (.b (.t 1232345236701256) (.t 1232345236702457)) (.b (.t 1232345236702567) (.t 1232345236723456)))
  (.b (.b (.t 1232345236723457) (.t 1232345236723467)) (.b (.t 1232345236724567) (.t 1232345245602567))))))
  (.b (.b (.b (.b (.t 1232345245624567) (.b (.t 1232345245724567) (.t 1232345246702567))) (.b (.b (.t 1232345246724567) (.t 1232345256702347)) (.b (.t 1232345256702456) (.t 1232345256702467))))
  (.b (.b (.b (.t 1232345256702567) (.t 1232345256723457)) (.b (.t 1232345256724567) (.t 1232345345601256)))
  (.b (.b (.t 1232345345602367) (.t 1232345345623456)) (.b (.t 1232345345701257) (.t 1232345345723457)))))
  (.b (.b (.b (.b (.t 1232345346701256) (.t 1232345356702345)) (.b (.t 1232345456702347) (.t 1232345456723456)))
  (.b (.b (.t 1232345456724567) (.t 1232346234623456)) (.b (.t 1232346234623457) (.t 1232346234623467))))
  (.b (.b (.b (.t 1232346234623567) (.t 1232346234624567)) (.b (.t 1232346236702346) (.t 1232346236702457)))
  (.b (.b (.t 1232346236702567) (.t 1232346236723467)) (.b (.t 1232346236724567) (.t 1232346245602456)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values16 : L :=
  [123012334564567,123012334674567,123012434564567,123012434674567,123012623463467,123012623472456,123012623563457,123012623563567,123012634563467,123012723463467,123012723472456,123012723563457,123012723563567,123012734563467,123013734564567,123013734674567,123014734564567,123014734674567,123016723463467,123016723472456,123016723563457,123016723563567,123016734563467,123023423474567,123023423564567,123023423673456,123023423674567,123023623562356,123023623563456,123023623673456,123023634564567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734674567,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024623472467,123024624562467,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025723472457,123025723572567,123025725672567,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034723474567,123034723564567,123034723673456,123034723674567,123036723562356,123036723563456,123036723673456,123036734564567,123045624562467,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046723472467,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123434564567,123123434674567,123123523564567,123123623564567,123123623673456,123123623674567,123123723673456,123123723674567,123125623564567,123126723463467,123126723472456,123126723563457,123126723563567,123126723673456,123126723674567,123126734563467,123134734564567,123134734674567,123135623564567,123136723673456,123136723674567,123234523463456,123234523464567,123234523472356,123234523472357,123234523472567,123234523473457,123234523474567,123234523562357,123234523562367,123234523562457,123234523563457,123234523564567,123234523572357,123234523572367,123234523572457,123234523572567,123234523573457,123234523672367,123234523672457,123234523673457,123234523673467,123234523674567,123234524562456,123234524563456,123234524564567,123234524572457,123234524572567,123234524573457,123234524672467,123234525673457,123234534563456,123234534564567,123234534573457,123234623463456,123234623463457,123234623463567,123234623464567,123234623472367,123234623563456,123234623672367,123234623672456,123234623674567,123234624562456,123234723573457,123234723673467,123234745674567,123235623563567,123235623673567,123235624563456,123235634563456,123235645674567,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734563467,123236734673467,123236735673567,123236745674567,123245745674567,123256745674567,123345634563456,123345634564567,123345634673467,123345734573457,123345734573567,123346734673467,123346734674567,123356735673567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid16 : Good values16 :=
  leaves values16 (.b (.b (.b (.b (.b (.b (.t 1232346345623456) (.b (.t 1232346345723467) (.t 1232346346701267))) (.b (.b (.t 1232346356723467) (.t 1232346456723456)) (.b (.t 1232347234723567) (.t 1232347235623457))))
  (.b (.b (.b (.t 1232347235723457) (.t 1232347236723456)) (.b (.t 1232347236723457) (.t 1232347245601267)))
  (.b (.b (.t 1232347245602457) (.t 1232347245602567)) (.b (.t 1232347245702567) (.t 1232347245724567)))))
  (.b (.b (.b (.t 1232347246702457) (.b (.t 1232347246702467) (.t 1232347246702567))) (.b (.b (.t 1232347256702457) (.t 1232347256702567)) (.b (.t 1232347256723457) (.t 1232347256724567))))
  (.b (.b (.b (.t 1232347345723457) (.t 1232347345723467)) (.b (.t 1232347356723467) (.t 1232347456702347)))
  (.b (.b (.t 1232347456723456) (.t 1232347456723467)) (.b (.t 1232347456724567) (.t 1232356235602367))))))
  (.b (.b (.b (.b (.t 1232356235723457) (.b (.t 1232356236702457) (.t 1232356236702567))) (.b (.b (.t 1232356236723456) (.t 1232356236723467)) (.b (.t 1232356236724567) (.t 1232356245624567))))
  (.b (.b (.b (.t 1232356245723457) (.t 1232356245724567)) (.b (.t 1232356246724567) (.t 1232356256724567)))
  (.b (.b (.t 1232356345602367) (.t 1232356345701267)) (.b (.t 1232356345723457) (.t 1232356356701267)))))
  (.b (.b (.b (.t 1232356356723567) (.b (.t 1232356456702347) (.t 1232356456712356))) (.b (.b (.t 1232356456723456) (.t 1232356456724567)) (.b (.t 1232357235723457) (.t 1232357235723567))))
  (.b (.b (.b (.t 1232357236723457) (.t 1232357245723457)) (.b (.t 1232357256702567) (.t 1232357256723457)))
  (.b (.b (.t 1232357345723457) (.t 1232357356723567)) (.b (.t 1232367236723457) (.t 1232367236723467)))))))
  (.b (.b (.b (.b (.b (.t 1232367236723567) (.b (.t 1232367236724567) (.t 1232367245602457))) (.b (.b (.t 1232367245602567) (.t 1232367245623467)) (.b (.t 1232367245723457) (.t 1232367245724567))))
  (.b (.b (.b (.t 1232367246724567) (.t 1232367256724567)) (.b (.t 1232367345602347) (.t 1232367345602367)))
  (.b (.b (.t 1232367345612367) (.t 1232367345723457)) (.b (.t 1232367345723467) (.t 1232367346723456)))))
  (.b (.b (.b (.t 1232367346723467) (.b (.t 1232367356723467) (.t 1232367456702347))) (.b (.b (.t 1232367456712367) (.t 1232367456723456)) (.b (.t 1232367456724567) (.t 1232456245623456))))
  (.b (.b (.b (.t 1232456245624567) (.t 1232456245724567)) (.b (.t 1232456246702456) (.t 1232456256724567)))
  (.b (.b (.t 1232456345623456) (.t 1232456456723456)) (.b (.t 1232457245723457) (.t 1232457245724567))))))
  (.b (.b (.b (.b (.t 1232457246724567) (.b (.t 1232457256723457) (.t 1232457345723457))) (.b (.b (.t 1232457456724567) (.t 1232467246723457)) (.b (.t 1232467246723567) (.t 1232467256724567))))
  (.b (.b (.b (.t 1232467345723467) (.t 1232467356723467)) (.b (.t 1232567256702457) (.t 1232567256723567)))
  (.b (.b (.t 1232567256724567) (.t 1232567345723457)) (.b (.t 1232567356723567) (.t 1232567456724567)))))
  (.b (.b (.b (.b (.t 1233456345623456) (.t 1233456346701267)) (.b (.t 1233456456701237) (.t 1233456456701247)))
  (.b (.b (.t 1233456456702367) (.t 1233456456712347)) (.b (.t 1233456456723456) (.t 1233457345723457))))
  (.b (.b (.b (.t 1233457345723567) (.t 1233457346723467)) (.b (.t 1233467346734567) (.t 1233467356723467)))
  (.b (.b (.t 1233467456701237) (.t 1233467456701247)) (.b (.t 1233467456712347) (.t 1233567356723567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values17 : L :=
  [123012312353567,123012334564567,123012334674567,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453456,123012623453467,123012623463467,123012623472456,123012623563457,123012623563567,123012634563467,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723453457,123012723463467,123012723472456,123012723563457,123012723563567,123012734563467,123013412363456,123013412373457,123013412373467,123013512353567,123013512373567,123013612363456,123013712373457,123013712373467,123013712373567,123013734564567,123013734674567,123014512363456,123014512373457,123014512453456,123014512453457,123014512454567,123014612373467,123014612463467,123014734564567,123014734674567,123015612353467,123015612353567,123015612363456,123015612373567,123015612452367,123015612453467,123015612563456,123015612563567,123015612564567,123015623452367,123015623453456,123015623453467,123015712373457,123015712452347,123015712573457,123015723453457,123016712363456,123016712363457,123016712363467,123016712363567,123016712373467,123016712373567,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016723463467,123016723472456,123016723563457,123016723563567,123016734563467,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023512353567,123023523453567,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734674567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034523453567,123034612363456,123034612451256,123034623462367,123034712373457,123034712373467,123034712451567,123034712672456,123034723452567,123034723454567,123034723474567,123034723564567,123034723673456,123034723674567,123035712373567,123036712562345,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123036734564567,123045612361267,123045612363456,123045623452567,123045623462456,123045624562467,123045712361267,123045712373457,123045712561267,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046712361267,123046712373467,123046712451256,123046723452567,123046723472467,123056712361267,123056712373567,123056712452347,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412463467,123123434564567,123123434674567,123123512353567,123123512354567,123123512373567,123123512453456,123123512453457,123123512563467,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123624563456,123123712373456,123123712373457,123123712373467,123123712373567,123123712374567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123724573457,123123724673467,123123725673567,123124512454567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623453467,123125623563567,123125712573457,123125723453457,123126712673467,123126712673567,123126723463467,123126723563457,123126723563567,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523453456,123234523453457,123234523454567,123234523563456,123234523573457,123234545674567,123234623463467,123234623563456,123234623673467,123234723573457,123234723673467,123234745674567,123235623563567,123235623673567,123235624563456,123235634563456,123235645674567,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734563467,123236734673467,123236735673567,123236745674567,123245745674567,123256745674567,123345634563456,123345634564567,123345634673467,123345734573457,123345734573567,123346734673467,123346734674567,123356735673567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid17 : Good values17 :=
  branches values15 values16 values17 valid15 valid16 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values18 : L :=
  [123234545674567,123234745674567,123235645674567,123236745674567,123245745674567,123256745674567,123345645674567,123346745674567,123456745674567,124012401454567,124012402340456,124012402340457,124012402340467,124012404561234,124012404571234,124012404671234,124012405671234,124012412344567,124012501454567,124012502340567,124012502344567,124012502561234,124012502571234,124012504561235,124012504562345,124012504571235,124012504572345,124012504671235,124012504672345,124012505671235,124012505672345,124012512341256,124012512341257,124012512354567,124012523454567,124012602561234,124012602671234,124012604561235,124012604561236,124012604562356,124012604571235,124012604571236,124012604572356,124012604671235,124012604671236,124012604672345,124012604672346,124012604672456,124012604673456,124012605671235,124012605671236,124012605672345,124012605672346,124012605672456,124012605673456,124012612341256,124012612341267,124012612342345,124012612342346,124012612342356,124012612342456,124012612343456,124012612354567,124012612364567,124012623454567,124012623464567,124012624564567,124012634564567,124012702571234,124012702671234,124012704561236,124012704562367,124012704571236,124012704572356,124012704572357,124012704572567,124012704573567,124012704671236,124012704672367,124012705671236,124012705672346,124012705672347,124012705672467,124012705673467,124012712341257,124012712341267,124012712342345,124012712342346,124012712342357,124012712342367,124012712342456,124012712342567,124012712343457,124012712343467,124012712344567,124012712364567,124012723464567,124012723474567,124012724674567,124012734674567,124014501454567,124014502340567,124014502344567,124014502454567,124014512454567,124015601561234,124015602561234,124015612341256,124015701571234,124015702571234,124015712341257,124016701671234,124016702671234,124016704571235,124016704571236,124016704571256,124016704571356,124016704572356,124016712341267,124023402450567,124023402454567,124023404560456,124023404560567,124023404564567,124023404570457,124023404570567,124023404574567,124023404670467,124023404670567,124023404674567,124023405671245,124023412454567,124023604563456,124023604573456,124023604673456,124023605673456,124023634564567,124023704562346,124023704562347,124023704562367,124023704562467,124023704563467,124023704572345,124023704572346,124023704572356,124023704572456,124023704573456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid18 : Good values18 :=
  leaves values18 (.b (.b (.b (.b (.b (.b (.t 1234567456723457) (.b (.t 1234567456723567) (.t 1234567456734567))) (.b (.b (.t 1240124023404567) (.t 1240124123402456)) (.b (.t 1240124123402457) (.t 1240124123402467))))
  (.b (.b (.b (.t 1240124123402567) (.t 1240124123424567)) (.b (.t 1240125123401256) (.t 1240125123401257)))
  (.b (.b (.t 1240125123502456) (.t 1240125123502457)) (.b (.t 1240125123502467) (.t 1240125123502567)))))
  (.b (.b (.b (.t 1240125123524567) (.b (.t 1240125234502456) (.t 1240125234502457))) (.b (.b (.t 1240125234502467) (.t 1240125234502567)) (.b (.t 1240125234524567) (.t 1240126046723456))))
  (.b (.b (.b (.t 1240126056723456) (.t 1240126123401256)) (.b (.t 1240126123401267) (.t 1240126123423456)))
  (.b (.b (.t 1240126123502456) (.t 1240126123502457)) (.b (.t 1240126123502467) (.t 1240126123502567))))))
  (.b (.b (.b (.b (.t 1240126123524567) (.b (.t 1240126123602456) (.t 1240126123602457))) (.b (.b (.t 1240126123602467) (.t 1240126123602567)) (.b (.t 1240126123624567) (.t 1240126235602456))))
  (.b (.b (.b (.t 1240126235602457) (.t 1240126235602467)) (.b (.t 1240126235602567) (.t 1240126235624567)))
  (.b (.b (.t 1240126456723456) (.t 1240127045723567)) (.b (.t 1240127056723467) (.t 1240127123401257)))))
  (.b (.b (.b (.t 1240127123401267) (.b (.t 1240127123423457) (.t 1240127123423467))) (.b (.b (.t 1240127123424567) (.t 1240127123602456)) (.b (.t 1240127123602457) (.t 1240127123602467))))
  (.b (.b (.b (.t 1240127123602567) (.t 1240127123624567)) (.b (.t 1240127236702456) (.t 1240127236702457)))
  (.b (.b (.t 1240127236702467) (.t 1240127236702567)) (.b (.t 1240127236724567) (.t 1240127456723467)))))))
  (.b (.b (.b (.b (.b (.t 1240145456701245) (.b (.t 1240156123401256) (.t 1240157123401257))) (.b (.b (.t 1240167045712356) (.t 1240167123401267)) (.b (.t 1240234024502456) (.t 1240234024502457))))
  (.b (.b (.b (.t 1240234024602456) (.t 1240234024602467)) (.b (.t 1240234024702457) (.t 1240234024702467)))
  (.b (.b (.t 1240234025602457) (.t 1240234025602467)) (.b (.t 1240234025702456) (.t 1240234025702467)))))
  (.b (.b (.b (.t 1240234026702456) (.b (.t 1240234026702457) (.t 1240234045602456))) (.b (.b (.t 1240234045602567) (.t 1240234045624567)) (.b (.t 1240234045702457) (.t 1240234045702567))))
  (.b (.b (.b (.t 1240234045724567) (.t 1240234046702467)) (.b (.t 1240234046702567) (.t 1240234046724567)))
  (.b (.b (.t 1240234056701245) (.t 1240234245602457)) (.b (.t 1240234245602467) (.t 1240234245702456))))))
  (.b (.b (.b (.b (.t 1240234245702467) (.b (.t 1240234246702456) (.t 1240234246702457))) (.b (.b (.t 1240234456701245) (.t 1240236045623456)) (.b (.t 1240236045723456) (.t 1240236046723456))))
  (.b (.b (.b (.t 1240236056723456) (.t 1240236234502456)) (.b (.t 1240236234502457) (.t 1240236234502467)))
  (.b (.b (.t 1240236234502567) (.t 1240236234524567)) (.b (.t 1240236234602456) (.t 1240236234602457)))))
  (.b (.b (.b (.b (.t 1240236234602467) (.t 1240236234602567)) (.b (.t 1240236234624567) (.t 1240236235602456)))
  (.b (.b (.t 1240236235602457) (.t 1240236235602467)) (.b (.t 1240236235602567) (.t 1240236235624567))))
  (.b (.b (.b (.t 1240236245602456) (.t 1240236245602457)) (.b (.t 1240236245602467) (.t 1240236245602567)))
  (.b (.b (.t 1240236245624567) (.t 1240236456723456)) (.b (.t 1240237045623467) (.t 1240237045723456)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values19 : L :=
  [123012404573567,124012404561234,124012404571234,124012404574567,124012404671234,124012405671234,124012502561234,124012502571234,124012504561234,124012504561235,124012504562345,124012504571234,124012504571235,124012504572345,124012504671235,124012504672345,124012505671235,124012505672345,124012602561234,124012602671234,124012604561235,124012604561236,124012604562345,124012604571235,124012604571236,124012604572356,124012604671234,124012604671235,124012604671236,124012604672345,124012604672346,124012604672456,124012605671235,124012605671236,124012605672345,124012605672346,124012605672456,124012702571234,124012702671234,124012704561236,124012704571236,124012704572345,124012704572356,124012704573567,124012704574567,124012704671236,124012704672346,124012704672456,124012705671234,124012705671236,124012705672346,124012705672456,124013704573567,124014504561234,124014504571234,124014505671234,124014604671234,124014704574567,124015602561234,124015604561235,124015604562345,124015604671235,124015604672345,124015605671234,124015605671235,124015605672345,124015702571234,124015704571235,124015704572345,124016702671234,124016704561236,124016704571235,124016704571236,124016704572356,124016704671236,124016704672346,124016704672456,124016705671234,124016705671236,124016705672346,124016705672456,124023404574567,124023604573456,124023704562346,124023704562347,124023704562367,124023704562467,124023704572345,124023704572346,124023704572356,124023704572456,124023704573456,124023704573457,124023704673467,124023705673467,124023712343456,124023712343457,124023712343467,124023712343567,124023712344567,124023734674567,124024504561234,124024504571234,124024512342456,124024512342457,124024512342467,124024512344567,124024604671234,124024705671234,124024712342456,124024712342457,124024712342467,124024712344567,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026704562346,124026704562456,124026712341267,124026712342345,124026712342346,124026712342356,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034704574567,124036704573456,124045605671234,124045605671235,124045605672345,124045612341245,124045612342567,124045612351256,124045612352567,124045612361267,124045612562345,124045623452567,124045712341245,124045712342456,124045712342457,124045712342467,124045712342567,124045712344567,124045712351256,124045712351567,124045712352567,124045712361267,124045712373567,124045712474567,124045712572345,124045712672356,124045723474567,124045723673456,124046705671234,124046705671235,124046705672345,124046712341246,124046712342567,124046712351256,124046712352567,124046712361267,124046712562345,124046712672346,124046712672456,124046723452567,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342456,124056712342457,124056712342467,124056712344567,124056712351256,124056712352456,124056712352457,124056712352467,124056712354567,124056712361267,124056712562345,124056712672346,124056712672456,124056723452456,124056723452457,124056723452467,124056723454567,124123412451245,124123412451247,124123412451257,124123412451457,124123412452457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid19 : Good values19 :=
  leaves values19 (.b (.b (.b (.b (.b (.b (.t 1240237045723457) (.b (.t 1240237045723567) (.t 1240237045724567))) (.b (.b (.t 1240237046723467) (.t 1240237056723467)) (.b (.t 1240237123423456) (.t 1240237123423457))))
  (.b (.b (.b (.t 1240237123423467) (.t 1240237123423567)) (.b (.t 1240237123424567) (.t 1240237234602456)))
  (.b (.b (.t 1240237234602457) (.t 1240237234602467)) (.b (.t 1240237234602567) (.t 1240237234624567)))))
  (.b (.b (.b (.t 1240237234702456) (.b (.t 1240237234702457) (.t 1240237234702467))) (.b (.b (.t 1240237234702567) (.t 1240237234724567)) (.b (.t 1240237236702456) (.t 1240237236702457))))
  (.b (.b (.b (.t 1240237236702467) (.t 1240237236702567)) (.b (.t 1240237236724567) (.t 1240237246702456)))
  (.b (.b (.t 1240237246702457) (.t 1240237246702467)) (.b (.t 1240237246702567) (.t 1240237246724567))))))
  (.b (.b (.b (.b (.t 1240237456723467) (.b (.t 1240245123402567) (.t 1240245123424567))) (.b (.b (.t 1240247123402567) (.t 1240247123424567)) (.b (.t 1240256123401256) (.t 1240256123402456))))
  (.b (.b (.b (.t 1240256123402467) (.t 1240256123424567)) (.b (.t 1240256123524567) (.t 1240256234524567)))
  (.b (.b (.t 1240257123401257) (.t 1240257123402456)) (.b (.t 1240257123402467) (.t 1240257123402567)))))
  (.b (.b (.b (.t 1240257123502456) (.b (.t 1240257123502457) (.t 1240257123502467))) (.b (.b (.t 1240257123502567) (.t 1240257234502456)) (.b (.t 1240257234502457) (.t 1240257234502467))))
  (.b (.b (.b (.t 1240257234502567) (.t 1240267045723456)) (.b (.t 1240267123401267) (.t 1240267123402456)))
  (.b (.b (.t 1240267123402467) (.t 1240267123423456)) (.b (.t 1240267123424567) (.t 1240267123502456)))))))
  (.b (.b (.b (.b (.b (.t 1240267123502457) (.b (.t 1240267123502467) (.t 1240267123502567))) (.b (.b (.t 1240267123602456) (.t 1240267123602457)) (.b (.t 1240267123602467) (.t 1240267123602567))))
  (.b (.b (.b (.t 1240267123624567) (.t 1240267234502456)) (.b (.t 1240267234502457) (.t 1240267234502467)))
  (.b (.b (.t 1240267234502567) (.t 1240267234602456)) (.b (.t 1240267234602457) (.t 1240267234602467)))))
  (.b (.b (.b (.t 1240267234602567) (.b (.t 1240267234624567) (.t 1240267245604567))) (.b (.b (.t 1240456123401245) (.t 1240456123402567)) (.b (.t 1240456123501256) (.t 1240456123502567))))
  (.b (.b (.b (.t 1240456123601267) (.t 1240456234501256)) (.b (.t 1240456234502567) (.t 1240457123401245)))
  (.b (.b (.t 1240457123424567) (.t 1240457123501257)) (.b (.t 1240457123501267) (.t 1240457123512567))))))
  (.b (.b (.b (.b (.t 1240457123601267) (.b (.t 1240457234501257) (.t 1240457235601267))) (.b (.b (.t 1240457345602367) (.t 1240457356701237)) (.b (.t 1240457456701247) (.t 1240457456702347))))
  (.b (.b (.b (.t 1240467123401246) (.t 1240467123402567)) (.b (.t 1240467123501256) (.t 1240467123502567)))
  (.b (.b (.t 1240467123601267) (.t 1240467234501256)) (.b (.t 1240467234502567) (.t 1240467234601267)))))
  (.b (.b (.b (.b (.t 1240467245601267) (.t 1240567123401245)) (.b (.t 1240567123401256) (.t 1240567123401267)))
  (.b (.b (.t 1240567123402567) (.t 1240567123424567)) (.b (.t 1240567123501256) (.t 1240567123502567))))
  (.b (.b (.b (.t 1240567123524567) (.t 1240567123601267)) (.b (.t 1240567234501256) (.t 1240567234502567)))
  (.b (.b (.t 1240567234524567) (.t 1240567234601267)) (.b (.t 1240567245601267) (.t 1241234124512457)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values20 : L :=
  [123012404573567,123234545674567,123234745674567,123235645674567,123236745674567,123245745674567,123256745674567,123345645674567,123346745674567,123456745674567,124012401454567,124012402340456,124012402340457,124012402340467,124012404574567,124012412344567,124012501454567,124012502340567,124012502344567,124012504561234,124012504571234,124012512341256,124012512341257,124012512354567,124012523454567,124012604562345,124012604562356,124012604671234,124012604673456,124012605673456,124012612341256,124012612341267,124012612342345,124012612342346,124012612342356,124012612342456,124012612343456,124012612354567,124012612364567,124012623454567,124012623464567,124012624564567,124012634564567,124012704562367,124012704572345,124012704572357,124012704572567,124012704574567,124012704672346,124012704672367,124012704672456,124012705671234,124012705672347,124012705672456,124012705672467,124012705673467,124012712341257,124012712341267,124012712342345,124012712342346,124012712342357,124012712342367,124012712342456,124012712342567,124012712343457,124012712343467,124012712344567,124012712364567,124012723464567,124012723474567,124012724674567,124012734674567,124013704573567,124014501454567,124014502340567,124014502344567,124014502454567,124014504561234,124014504571234,124014505671234,124014512454567,124014604671234,124014704574567,124015601561234,124015604561235,124015604562345,124015604671235,124015604672345,124015605671234,124015605671235,124015605672345,124015612341256,124015701571234,124015704571235,124015704572345,124015712341257,124016701671234,124016704561236,124016704571256,124016704571356,124016704671236,124016704672346,124016704672456,124016705671234,124016705671236,124016705672346,124016705672456,124016712341267,124023402450567,124023402454567,124023404560456,124023404560567,124023404564567,124023404570457,124023404570567,124023404670467,124023404670567,124023404674567,124023405671245,124023412454567,124023604563456,124023604673456,124023605673456,124023634564567,124023704563467,124023704573457,124023704673467,124023705673467,124023712343456,124023712343457,124023712343467,124023712343567,124023712344567,124023734674567,124024504561234,124024504571234,124024512342456,124024512342457,124024512342467,124024512344567,124024604671234,124024705671234,124024712342456,124024712342457,124024712342467,124024712344567,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026704562346,124026704562456,124026712341267,124026712342345,124026712342346,124026712342356,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034704574567,124036704573456,124045605671234,124045605671235,124045605672345,124045612341245,124045612342567,124045612351256,124045612352567,124045612361267,124045612562345,124045623452567,124045712341245,124045712342456,124045712342457,124045712342467,124045712342567,124045712344567,124045712351256,124045712351567,124045712352567,124045712361267,124045712373567,124045712474567,124045712572345,124045712672356,124045723474567,124045723673456,124046705671234,124046705671235,124046705672345,124046712341246,124046712342567,124046712351256,124046712352567,124046712361267,124046712562345,124046712672346,124046712672456,124046723452567,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342456,124056712342457,124056712342467,124056712344567,124056712351256,124056712352456,124056712352457,124056712352467,124056712354567,124056712361267,124056712562345,124056712672346,124056712672456,124056723452456,124056723452457,124056723452467,124056723454567,124123412451245,124123412451247,124123412451257,124123412451457,124123412452457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid20 : Good values20 :=
  branches values18 values19 values20 valid18 valid19 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values21 : L :=
  [123012312353567,123012334564567,123012334674567,123012404573567,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453456,123012523453457,123012523453467,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453456,123012623453467,123012623463467,123012623472456,123012623563457,123012623563567,123012634563467,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723453457,123012723463467,123012723472456,123012723563457,123012723563567,123012734563467,123013412363456,123013412373457,123013412373467,123013512353567,123013512373567,123013612363456,123013712373457,123013712373467,123013712373567,123013734564567,123013734674567,123014512363456,123014512373457,123014512453456,123014512453457,123014512454567,123014612373467,123014612463467,123014734564567,123014734674567,123015612353467,123015612353567,123015612363456,123015612373567,123015612452367,123015612453467,123015612563456,123015612563567,123015612564567,123015623452367,123015623453456,123015623453467,123015712373457,123015712452347,123015712573457,123015723453457,123016712363456,123016712363457,123016712363467,123016712363567,123016712373467,123016712373567,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016723463467,123016723472456,123016723563457,123016723563567,123016734563467,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023512353567,123023523453567,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734674567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034523453567,123034612363456,123034612451256,123034623462367,123034712373457,123034712373467,123034712451567,123034712672456,123034723452567,123034723454567,123034723474567,123034723564567,123034723673456,123034723674567,123035712373567,123036712562345,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123036734564567,123045612361267,123045612363456,123045623452567,123045623462456,123045624562467,123045712361267,123045712373457,123045712561267,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046712361267,123046712373467,123046712451256,123046723452567,123046723472467,123056712361267,123056712373567,123056712452347,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412463467,123123434564567,123123434674567,123123512353567,123123512354567,123123512373567,123123512453456,123123512453457,123123512563467,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123624563456,123123712373456,123123712373457,123123712373467,123123712373567,123123712374567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123724573457,123123724673467,123123725673567,123124512454567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623453467,123125623563567,123125712573457,123125723453457,123126712673467,123126712673567,123126723463467,123126723563457,123126723563567,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523453456,123234523453457,123234523454567,123234523563456,123234523573457,123234623463467,123234623563456,123234623673467,123234723573457,123234723673467,123235623563567,123235623673567,123235624563456,123235634563456,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734563467,123236734673467,123236735673567,123345634563456,123345634564567,123345634673467,123345645674567,123345734573457,123345734573567,123346734673467,123346734674567,123346745674567,123356735673567,123456745674567,124012401454567,124012402340456,124012402340457,124012402340467,124012404574567,124012412344567,124012501454567,124012502340567,124012502344567,124012504561234,124012504571234,124012512341256,124012512341257,124012512354567,124012523454567,124012604562345,124012604562356,124012604671234,124012604673456,124012605673456,124012612341256,124012612341267,124012612342345,124012612342346,124012612342356,124012612342456,124012612343456,124012612354567,124012612364567,124012623454567,124012623464567,124012624564567,124012634564567,124012704562367,124012704572345,124012704572357,124012704572567,124012704574567,124012704672346,124012704672367,124012704672456,124012705671234,124012705672347,124012705672456,124012705672467,124012705673467,124012712341257,124012712341267,124012712342345,124012712342346,124012712342357,124012712342367,124012712342456,124012712342567,124012712343457,124012712343467,124012712344567,124012712364567,124012723464567,124012723474567,124012724674567,124012734674567,124013704573567,124014501454567,124014502340567,124014502344567,124014502454567,124014504561234,124014504571234,124014505671234,124014512454567,124014604671234,124014704574567,124015601561234,124015604561235,124015604562345,124015604671235,124015604672345,124015605671234,124015605671235,124015605672345,124015612341256,124015701571234,124015704571235,124015704572345,124015712341257,124016701671234,124016704561236,124016704571256,124016704571356,124016704671236,124016704672346,124016704672456,124016705671234,124016705671236,124016705672346,124016705672456,124016712341267,124023402450567,124023402454567,124023404560456,124023404560567,124023404564567,124023404570457,124023404570567,124023404670467,124023404670567,124023404674567,124023405671245,124023412454567,124023604563456,124023604673456,124023605673456,124023634564567,124023704563467,124023704573457,124023704673467,124023705673467,124023712343456,124023712343457,124023712343467,124023712343567,124023712344567,124023734674567,124024504561234,124024504571234,124024512342456,124024512342457,124024512342467,124024512344567,124024604671234,124024705671234,124024712342456,124024712342457,124024712342467,124024712344567,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026704562346,124026704562456,124026712341267,124026712342345,124026712342346,124026712342356,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034704574567,124036704573456,124045605671234,124045605671235,124045605672345,124045612341245,124045612342567,124045612351256,124045612352567,124045612361267,124045612562345,124045623452567,124045712341245,124045712342456,124045712342457,124045712342467,124045712342567,124045712344567,124045712351256,124045712351567,124045712352567,124045712361267,124045712373567,124045712474567,124045712572345,124045712672356,124045723474567,124045723673456,124046705671234,124046705671235,124046705672345,124046712341246,124046712342567,124046712351256,124046712352567,124046712361267,124046712562345,124046712672346,124046712672456,124046723452567,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342456,124056712342457,124056712342467,124056712344567,124056712351256,124056712352456,124056712352457,124056712352467,124056712354567,124056712361267,124056712562345,124056712672346,124056712672456,124056723452456,124056723452457,124056723452467,124056723454567,124123412451245,124123412451247,124123412451257,124123412451457,124123412452457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid21 : Good values21 :=
  branches values17 values20 values21 valid17 valid20 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values22 : L :=
  [123012412343467,124012412344567,124012512341256,124012512341257,124012512344567,124012512354567,124012523454567,124012612341256,124012612341267,124012612342345,124012612342346,124012612342456,124012612354567,124012612364567,124012623454567,124012623464567,124012624564567,124012712341257,124012712341267,124012712342345,124012712342346,124012712342456,124012712343467,124012712364567,124012723464567,124012724564567,124013712343467,124014512474567,124014712344567,124014712474567,124015612341256,124015612342345,124015612344567,124015612354567,124015612474567,124015623454567,124015712341257,124015712342345,124016712341267,124016712342346,124016712342456,124016712344567,124016712364567,124016712474567,124016723464567,124016724564567,124023412344567,124023612343456,124023712343456,124023712343467,124023712344567,124024512342456,124024512342457,124024512342467,124024712342456,124024712342457,124024712342467,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026712341267,124026712342345,124026712342346,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034712344567,124036712343456,124045612342567,124045612351256,124045612352567,124045612361267,124045623452567,124045712342456,124045712342457,124045712342467,124045712342567,124045712351256,124045712352567,124045712361267,124045712474567,124045723452567,124046712342567,124046712351256,124046712352567,124046712361267,124046723452567,124056712342345,124056712342457,124056712351256,124056712352456,124056712352457,124056712352467,124056712361267,124056712474567,124056723452456,124056723452457,124056723452467,124123412373467,124123412451247,124123412451257,124123412451457,124123412452457,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125623454567,124125624564567,124126712674567,124126723464567,124126724564567,124135613564567,124136713674567,124234523454567,124234723474567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124345634564567,124346734674567,125012502340567,125012502350567,125012502450567,125012502561234,125012502562345,125012502571234,125012502572345,125012503450567,125012505672345,125012512341256,125012512341257,125012512562345,125012512572345,125012602561234,125012602562345,125012602671234,125012602672345,125012605672345,125012605672346,125012605672356,125012605672456,125012605673456,125012612341256,125012612341267,125012612452345,125012612452346,125012612452356,125012612452456,125012612453456,125012612562345,125012612672345,125012702571234,125012702572345,125012702671234,125012702672345,125012705672346,125012705672347,125012705672367,125012705672467,125012705673467,125012712341257,125012712341267,125012712342356,125012712342357,125012712342367,125012712342567,125012712343456,125012712343457,125012712343467,125012712344567,125012712353456,125012712353457,125012712353467,125012712353567,125012712354567,125012712452345,125012712452347,125012712452356,125012712452367,125012712452456,125012712452467,125012712453456,125012712453467,125012712572345,125012712672345,125012723452356,125012723452357,125012723452367,125012723452567,125012723453456,125012723453457,125012723453467,125012723454567,125015601561234,125015601562345,125015602561234,125015602562345,125015612341256,125015612562345,125015701571234,125015701572345,125015702571234,125015702572345,125015712341257,125015712572345,125016701671234,125016701672345,125016702671234,125016702672345,125016712341267,125016712672345,125023402560456,125023402560457,125023402560467,125023402560567,125023402562456,125023402562457,125023402562467,125023402562567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid22 : Good values22 :=
  leaves values22 (.b (.b (.b (.b (.b (.b (.t 1241234124712457) (.b (.t 1241234125601256) (.t 1241234125701257))) (.b (.b (.t 1241234125712457) (.t 1241234126701267)) (.b (.t 1241234145712457) (.t 1241234234501256))))
  (.b (.b (.b (.t 1241234234501257) (.t 1241234234502567)) (.b (.t 1241234234601267) (.t 1241234245601267)))
  (.b (.b (.t 1241234245602457) (.t 1241234245624567)) (.b (.t 1241234245702457) (.t 1241234245702567)))))
  (.b (.b (.b (.t 1241234245712457) (.b (.t 1241234246702457) (.t 1241234246724567))) (.b (.b (.t 1241234256702456) (.t 1241234256702457)) (.b (.t 1241234256702467) (.t 1241234345602367))))
  (.b (.b (.b (.t 1241234346701237) (.t 1241234456701247)) (.b (.t 1241234456701256) (.t 1241234456701267)))
  (.b (.b (.t 1241234456702347) (.t 1241235125602456)) (.b (.t 1241235125602457) (.t 1241235125602467))))))
  (.b (.b (.b (.b (.t 1241235125602567) (.b (.t 1241235125624567) (.t 1241235245602567))) (.b (.b (.t 1241235245702567) (.t 1241235246702567)) (.b (.t 1241235256702456) (.t 1241235256702457))))
  (.b (.b (.b (.t 1241235256702467) (.t 1241235456701256)) (.b (.t 1241235456712356) (.t 1241236126702456)))
  (.b (.b (.t 1241236126702457) (.t 1241236126702467)) (.b (.t 1241236126702567) (.t 1241236126724567)))))
  (.b (.b (.b (.t 1241236456701267) (.b (.t 1241236456712356) (.t 1241236456712367))) (.b (.b (.t 1241237456712367) (.t 1241247456701457)) (.b (.t 1241247456701567) (.t 1241247456712457))))
  (.b (.b (.b (.t 1241247456712567) (.t 1241256456712356)) (.b (.t 1241256456712456) (.t 1241267456712367)))
  (.b (.b (.t 1241356456712356) (.t 1241367456712367)) (.b (.t 1242345245602567) (.t 1242345245702567)))))))
  (.b (.b (.b (.b (.b (.t 1242345246702567) (.b (.t 1242345256702456) (.t 1242345256702457))) (.b (.b (.t 1242345256702467) (.t 1242345456701256)) (.b (.t 1242345456723456) (.t 1242346456701267))))
  (.b (.b (.b (.t 1242346456723456) (.t 1242346456723467)) (.b (.t 1242347456723467) (.t 1242356456712356)))
  (.b (.b (.t 1242356456723456) (.t 1242367456712367)) (.b (.t 1242367456723467) (.t 1242456456701267)))))
  (.b (.b (.b (.t 1242456456723456) (.b (.t 1242467456723467) (.t 1242467456724567))) (.b (.b (.t 1243456456723456) (.t 1243467456723467)) (.b (.t 1250125056702345) (.t 1250125123401256))))
  (.b (.b (.b (.t 1250125123401257) (.t 1250125234501256)) (.b (.t 1250125234501257) (.t 1250126056723456)))
  (.b (.b (.t 1250126123401256) (.t 1250126123401267)) (.b (.t 1250126124523456) (.t 1250126234501256))))))
  (.b (.b (.b (.b (.t 1250126234501267) (.b (.t 1250127056723467) (.t 1250127123401257))) (.b (.b (.t 1250127123401267) (.t 1250127123423456)) (.b (.t 1250127123423457) (.t 1250127123423467))))
  (.b (.b (.b (.t 1250127123424567) (.t 1250127123523456)) (.b (.t 1250127123523457) (.t 1250127123523467)))
  (.b (.b (.t 1250127123523567) (.t 1250127123524567)) (.b (.t 1250127124523456) (.t 1250127124523467)))))
  (.b (.b (.b (.b (.t 1250127234501257) (.t 1250127234501267)) (.b (.t 1250127234523456) (.t 1250127234523457)))
  (.b (.b (.t 1250127234523467) (.t 1250127234524567)) (.b (.t 1250156123401256) (.t 1250156234501256))))
  (.b (.b (.b (.t 1250157123401257) (.t 1250157234501257)) (.b (.t 1250167123401267) (.t 1250167234501267)))
  (.b (.b (.t 1250234025602456) (.t 1250234025602457)) (.b (.t 1250234025602467) (.t 1250234025602567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values23 : L :=
  [123012503450567,123012504562345,123012504572345,124012502340567,124012502344567,124012504561234,124012504562345,124012504571234,124012504572345,125012502340567,125012502561234,125012502562345,125012502571234,125012502572345,125012503450567,125012512341256,125012512341257,125012602344567,125012602451234,125012602561234,125012602562345,125012602671234,125012602672345,125012604561234,125012605671234,125012605672346,125012605672356,125012605672456,125012612341245,125012612341256,125012612341267,125012612342356,125012702451234,125012702571234,125012702572345,125012702671234,125012702672345,125012704571234,125012705671234,125012705672346,125012705672356,125012705672456,125012712341245,125012712341257,125012712341267,125012712342356,125013404562345,125013404572345,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125015602344567,125015602451234,125015602561234,125015602562345,125015604561234,125015612341245,125015612341256,125015612342345,125015702451234,125015702571234,125015702572345,125015704571234,125015712341245,125015712341257,125015712342345,125016702671234,125016702672345,125016705671234,125016705672346,125016705672356,125016705672456,125016712341267,125016712342345,125016712342356,125023402450567,125023402454567,125023402560456,125023402560457,125023402560467,125023402560567,125023402562456,125023402562457,125023402562467,125023402562567,125023402564567,125023404560567,125023404561235,125023404570567,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412354567,125023412454567,125023412564567,125023423454567,125023503450567,125023505670567,125023505672345,125023605673456,125023705673457,125023705673467,125023705673567,125023712343456,125023712343457,125023712343467,125023712343567,125023712344567,125023712353456,125023712353457,125023712353467,125023712353567,125023712354567,125023723453456,125023723453457,125023723453467,125023723453567,125023723454567,125024502561234,125024502571234,125024504561234,125024504571234,125024505670567,125024505671234,125024505672345,125024512341256,125024512341257,125024512342567,125024705671234,125024705674567,125024712342567,125025604561234,125025605671234,125025605672345,125025612341245,125025612342456,125025612342467,125025612562345,125025623452567,125025704571234,125025705672345,125025712341245,125025712342456,125025712342467,125025712342567,125025712572345,125025723452567,125026712342356,125026712342456,125026712342467,125026712452345,125026712452346,125026712452356,125026712452456,125026712453456,125026712672345,125026723452567,125034505670567,125034505671235,125034505672345,125034705674567,125036705673456,125045605671234,125045612341235,125045612341256,125045612342567,125045712341235,125045712341257,125046705671234,125046712341235,125046712341245,125046712342345,125046712342567,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342567,125056712672346,125056712672356,125056712672456,125056723452345,125056723474567,125056723673456,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412454567,125123412561256,125123412571257,125123412671267,125123412672356,125123415672345,125123423454567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid23 : Good values23 :=
  leaves values23 (.b (.b (.b (.b (.b (.b (.t 1250234025702456) (.b (.t 1250234025702457) (.t 1250234025702467))) (.b (.b (.t 1250234025702567) (.t 1250234026702456)) (.b (.t 1250234026702457) (.t 1250234026702467))))
  (.b (.b (.b (.t 1250234026702567) (.t 1250234045602567)) (.b (.t 1250234045702567) (.t 1250234046702567)))
  (.b (.b (.t 1250234056701245) (.t 1250234056702567)) (.b (.t 1250234056724567) (.t 1250234123502456)))))
  (.b (.b (.b (.t 1250234123502457) (.b (.t 1250234123502467) (.t 1250234123502567))) (.b (.b (.t 1250234123524567) (.t 1250234234502456)) (.b (.t 1250234234502457) (.t 1250234234502467))))
  (.b (.b (.b (.t 1250234234502567) (.t 1250234234524567)) (.b (.t 1250234245602567) (.t 1250234245702567)))
  (.b (.b (.t 1250234246702567) (.t 1250234256702456)) (.b (.t 1250234256702457) (.t 1250234256702467))))))
  (.b (.b (.b (.b (.t 1250234456701245) (.b (.t 1250234456701256) (.t 1250237056723456))) (.b (.b (.t 1250237056723457) (.t 1250237056723467)) (.b (.t 1250237056723567) (.t 1250237056724567))))
  (.b (.b (.b (.t 1250237123423456) (.t 1250237123423457)) (.b (.t 1250237123423467) (.t 1250237123423567)))
  (.b (.b (.t 1250237123424567) (.t 1250237123523456)) (.b (.t 1250237123523457) (.t 1250237123523467)))))
  (.b (.b (.b (.t 1250237123523567) (.b (.t 1250237123524567) (.t 1250237234523456))) (.b (.b (.t 1250237234523457) (.t 1250237234523467)) (.b (.t 1250237234523567) (.t 1250237234524567))))
  (.b (.b (.b (.t 1250245123401256) (.t 1250245123401257)) (.b (.t 1250245123402567) (.t 1250247123402567)))
  (.b (.b (.t 1250256123401256) (.t 1250256123402456)) (.b (.t 1250256123402467) (.t 1250256234501256)))))))
  (.b (.b (.b (.b (.b (.t 1250256234502567) (.b (.t 1250257123401257) (.t 1250257123402456))) (.b (.b (.t 1250257123402467) (.t 1250257123402567)) (.b (.t 1250257234501257) (.t 1250257234502567))))
  (.b (.b (.b (.t 1250267056723456) (.t 1250267123401267)) (.b (.t 1250267123402456) (.t 1250267123402467)))
  (.b (.b (.t 1250267124523456) (.t 1250267234501267)) (.b (.t 1250267234502567) (.t 1250345056701235)))))
  (.b (.b (.b (.t 1250456123401245) (.b (.t 1250456123401256) (.t 1250456123402567))) (.b (.b (.t 1250456234501234) (.t 1250457123401245)) (.b (.t 1250457123401257) (.t 1250457234501234))))
  (.b (.b (.b (.t 1250467123402567) (.t 1250567056702345)) (.b (.t 1250567123401267) (.t 1250567123402567)))
  (.b (.b (.t 1250567234502345) (.t 1250567234601267)) (.b (.t 1250567235601267) (.t 1250567245601267))))))
  (.b (.b (.b (.b (.t 1250567345602367) (.b (.t 1250567456702347) (.t 1251234123502456))) (.b (.b (.t 1251234123502457) (.t 1251234123502467)) (.b (.t 1251234123502567) (.t 1251234123524567))))
  (.b (.b (.b (.t 1251234123723456) (.t 1251234123723457)) (.b (.t 1251234123723467) (.t 1251234123723567)))
  (.b (.b (.t 1251234123724567) (.t 1251234124501256)) (.b (.t 1251234124501257) (.t 1251234124502456)))))
  (.b (.b (.b (.b (.t 1251234124502457) (.t 1251234124502467)) (.b (.t 1251234124502567) (.t 1251234124524567)))
  (.b (.b (.t 1251234125601256) (.t 1251234125701257)) (.b (.t 1251234126701267) (.t 1251234234501256))))
  (.b (.b (.b (.t 1251234234501257) (.t 1251234234501267)) (.b (.t 1251234234502456) (.t 1251234234502457)))
  (.b (.b (.t 1251234234502467) (.t 1251234234512567)) (.b (.t 1251234234524567) (.t 1251234235601267)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values24 : L :=
  [123012412343467,123012503450567,123012504562345,123012504572345,124012412344567,124012502340567,124012502344567,124012504561234,124012504562345,124012504571234,124012504572345,124012512341256,124012512341257,124012512344567,124012512354567,124012523454567,124012612341256,124012612341267,124012612342345,124012612342346,124012612342456,124012612354567,124012612364567,124012623454567,124012623464567,124012624564567,124012712341257,124012712341267,124012712342345,124012712342346,124012712342456,124012712343467,124012712364567,124012723464567,124012724564567,124013712343467,124014512474567,124014712344567,124014712474567,124015612341256,124015612342345,124015612344567,124015612354567,124015612474567,124015623454567,124015712341257,124015712342345,124016712341267,124016712342346,124016712342456,124016712344567,124016712364567,124016712474567,124016723464567,124016724564567,124023412344567,124023612343456,124023712343456,124023712343467,124023712344567,124024512342456,124024512342457,124024512342467,124024712342456,124024712342457,124024712342467,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026712341267,124026712342345,124026712342346,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034712344567,124036712343456,124045612342567,124045612351256,124045612352567,124045612361267,124045623452567,124045712342456,124045712342457,124045712342467,124045712342567,124045712351256,124045712352567,124045712361267,124045712474567,124045723452567,124046712342567,124046712351256,124046712352567,124046712361267,124046723452567,124056712342345,124056712342457,124056712351256,124056712352456,124056712352457,124056712352467,124056712361267,124056712474567,124056723452456,124056723452457,124056723452467,124123412373467,124123412451247,124123412451257,124123412451457,124123412452457,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125623454567,124125624564567,124126712674567,124126723464567,124126724564567,124135613564567,124136713674567,124234523454567,124234723474567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124345634564567,124346734674567,125012502350567,125012502450567,125012505672345,125012512562345,125012512572345,125012602344567,125012602451234,125012604561234,125012605671234,125012605672345,125012605673456,125012612341245,125012612342356,125012612452345,125012612452346,125012612452356,125012612452456,125012612453456,125012612562345,125012612672345,125012702451234,125012704571234,125012705671234,125012705672347,125012705672356,125012705672367,125012705672456,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343456,125012712343457,125012712343467,125012712344567,125012712353456,125012712353457,125012712353467,125012712353567,125012712354567,125012712452345,125012712452347,125012712452356,125012712452367,125012712452456,125012712452467,125012712453456,125012712453467,125012712572345,125012712672345,125012723452356,125012723452357,125012723452367,125012723452567,125012723453456,125012723453457,125012723453467,125012723454567,125013404562345,125013404572345,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125015601561234,125015601562345,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612562345,125015701571234,125015701572345,125015702451234,125015704571234,125015712341245,125015712342345,125015712572345,125016701671234,125016701672345,125016705671234,125016705672346,125016705672356,125016705672456,125016712342345,125016712342356,125016712672345,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404570567,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412354567,125023412454567,125023412564567,125023423454567,125023503450567,125023505670567,125023505672345,125023605673456,125023705673457,125023705673467,125023705673567,125023712343456,125023712343457,125023712343467,125023712343567,125023712344567,125023712353456,125023712353457,125023712353467,125023712353567,125023712354567,125023723453456,125023723453457,125023723453467,125023723453567,125023723454567,125024502561234,125024502571234,125024504561234,125024504571234,125024505670567,125024505671234,125024505672345,125024512341256,125024512341257,125024512342567,125024705671234,125024705674567,125024712342567,125025604561234,125025605671234,125025605672345,125025612341245,125025612342456,125025612342467,125025612562345,125025623452567,125025704571234,125025705672345,125025712341245,125025712342456,125025712342467,125025712342567,125025712572345,125025723452567,125026712342356,125026712342456,125026712342467,125026712452345,125026712452346,125026712452356,125026712452456,125026712453456,125026712672345,125026723452567,125034505670567,125034505671235,125034505672345,125034705674567,125036705673456,125045605671234,125045612341235,125045612341256,125045612342567,125045712341235,125045712341257,125046705671234,125046712341235,125046712341245,125046712342345,125046712342567,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342567,125056712672346,125056712672356,125056712672456,125056723452345,125056723474567,125056723673456,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412454567,125123412561256,125123412571257,125123412671267,125123412672356,125123415672345,125123423454567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid24 : Good values24 :=
  branches values22 values23 values24 valid22 valid23 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values25 : L :=
  [123012523453456,123012523453457,123012604562356,123012604672346,124012512344567,124012604562356,124012604671234,124012604672346,125012512562345,125012512572345,125012602344567,125012602451234,125012604561234,125012612343456,125012612344567,125012612353456,125012612452345,125012612452356,125012612452456,125012612453456,125012612562345,125012612672345,125012623452356,125012712343456,125012712353456,125012712452345,125012712452356,125012712452456,125012712453456,125012712572345,125012712672345,125012723452356,125012723453456,125012723453457,125013623453456,125013723453457,125014512344567,125015612344567,125015612562345,125015712572345,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712672345,125016723452356,125016723453456,125023412344567,125023412354567,125023423454567,125023612343456,125023712343456,125023712344567,125023712354567,125023723453456,125023723453457,125023723454567,125024512342567,125024512344567,125024712342567,125024712344567,125024712354567,125024723454567,125025612342456,125025612342467,125025612344567,125025612562345,125025623452567,125025712342456,125025712342467,125025712342567,125025712572345,125025723452567,125026712342456,125026712342467,125026712353456,125026712452345,125026712452356,125026712452456,125026712453456,125026712672345,125026723452356,125026723452567,125034712344567,125034712354567,125034723454567,125036712343456,125036723453456,125045612342567,125046712342567,125056712342456,125056712342467,125056712342567,125056723452567,125123412454567,125123412564567,125123412673456,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123623453456,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125125612562345,125125712572345,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012602363456,126012602562345,126012612342345,126012612342346,126012612342356,126012612343456,126012612452345,126012612452346,126012612452356,126012612452456,126012612453456,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012712342345,126012712342346,126012712342356,126012712342456,126012712343456,126012712353456,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452345,126012712452347,126012712452356,126012712452367,126012712452456,126012712452467,126012712453456,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723462456,126012723463467,126012723464567,126012723472456,126012723562367,126012723563456,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,126012734563467,126012734564567,126013404562356,126013404672346,126014604671234,126015602344567,126015602451234,126015604561234,126016701672345,126016701672346,126016701672356,126016701672456,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023404672456,126023404673456,126023405671235,126023405671236,126023405672356,126023412354567,126023412364567,126023412564567,126023412674567,126023423564567,126023602673456,126023612673456,126023712353456,126023712353457,126023712353467,126023712353567,126023712354567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723463467,126023723563456,126023723563457,126023723563567,126023723564567,126023724563467,126023734563467,126024502561234,126024505672345,126024505672346,126024505672356,126024505672456,126024505673456,126024512341256,126024512342345,126024512342346,126024512342356,126024512342456,126024512343456,126024602671234,126024604671234,126024612341267,126024723454567,126024723464567,126024723564567,126024724564567,126024734564567,126025602671234,126025602672345,126025604561234,126025612341267,126025612342345,126025612342346,126025612342356,126025612342456,126025612343456,126025612452345,126025612452346,126025612452356,126025612452456,126025612453456,126025612672345,126026704671234,126026712342345,126026712342346,126026712342356,126026712342456,126026712343456,126026712452345,126026712452346,126026712452356,126026712452456,126026712453456,126045612341256,126045612342345,126045612342346,126045612342456,126045612343456,126046712341246,126046712341267,126046712342345,126046712342356,126046712342456,126046712343456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid25 : Good values25 :=
  leaves values25 (.b (.b (.b (.b (.b (.b (.t 1251234245602567) (.b (.t 1251234246702567) (.t 1251234256702456))) (.b (.b (.t 1251234256702467) (.t 1251234256702567)) (.b (.t 1251234345601267) (.t 1251234345602367))))
  (.b (.b (.b (.t 1251234456701245) (.t 1251234456701256)) (.b (.t 1251234456702347) (.t 1251235123723456)))
  (.b (.b (.t 1251235123723457) (.t 1251235123723467)) (.b (.t 1251235123723567) (.t 1251235123724567)))))
  (.b (.b (.b (.t 1251235345601267) (.b (.t 1251235456702347) (.t 1251237124523456))) (.b (.b (.t 1251237124523457) (.t 1251237124523467)) (.b (.t 1251237124523567) (.t 1251237124524567))))
  (.b (.b (.b (.t 1251237234523456) (.t 1251237234523457)) (.b (.t 1251237234523467) (.t 1251237234523567)))
  (.b (.b (.t 1251237234524567) (.t 1251245234501267)) (.b (.t 1251245235601267) (.t 1251245245601267))))))
  (.b (.b (.b (.b (.t 1251245345601267) (.b (.t 1251256234501256) (.t 1251257234501257))) (.b (.b (.t 1251267234501267) (.t 1252345235601267)) (.b (.t 1252345256702567) (.t 1252345345601236))))
  (.b (.b (.b (.t 1252345345601267) (.t 1252345345602367)) (.b (.t 1252345345701237) (.t 1252345456702347)))
  (.b (.b (.t 1260126123402456) (.t 1260126123423456)) (.b (.t 1260126124523456) (.t 1260127123423456)))))
  (.b (.b (.b (.t 1260127123523456) (.b (.t 1260127123523457) (.t 1260127123523467))) (.b (.b (.t 1260127123523567) (.t 1260127123524567)) (.b (.t 1260127123623456) (.t 1260127123623457))))
  (.b (.b (.b (.t 1260127123623467) (.t 1260127123623567)) (.b (.t 1260127123624567) (.t 1260127124523456)))
  (.b (.b (.t 1260127124523467) (.t 1260127125623457)) (.b (.t 1260127235623456) (.t 1260127235623457)))))))
  (.b (.b (.b (.b (.b (.t 1260127235623467) (.b (.t 1260127235623567) (.t 1260127235624567))) (.b (.b (.t 1260127236723456) (.t 1260127245623467)) (.b (.t 1260127346723456) (.t 1260127456723456))))
  (.b (.b (.b (.t 1260167016723456) (.t 1260234046723456)) (.b (.t 1260234123502456) (.t 1260234123502457)))
  (.b (.b (.t 1260234123502467) (.t 1260234123502567)) (.b (.t 1260234123524567) (.t 1260234123602456)))))
  (.b (.b (.b (.t 1260234123602457) (.b (.t 1260234123602467) (.t 1260234123602567))) (.b (.b (.t 1260234123624567) (.t 1260234235602456)) (.b (.t 1260234235602457) (.t 1260234235602467))))
  (.b (.b (.b (.t 1260234235602567) (.t 1260234235624567)) (.b (.t 1260234456701256) (.t 1260234456701267)))
  (.b (.b (.t 1260236345601267) (.t 1260237123523456)) (.b (.t 1260237123523457) (.t 1260237123523467))))))
  (.b (.b (.b (.b (.t 1260237123523567) (.b (.t 1260237123524567) (.t 1260237123623456))) (.b (.b (.t 1260237123623457) (.t 1260237123623467)) (.b (.t 1260237123623567) (.t 1260237123624567))))
  (.b (.b (.b (.t 1260237235623456) (.t 1260237235623457)) (.b (.t 1260237235623467) (.t 1260237235623567)))
  (.b (.b (.t 1260237235624567) (.t 1260237346723456)) (.b (.t 1260245056723456) (.t 1260245123401256)))))
  (.b (.b (.b (.b (.t 1260245123423456) (.t 1260246123401267)) (.b (.t 1260247456723456) (.t 1260256123401267)))
  (.b (.b (.t 1260256123423456) (.t 1260256124523456)) (.b (.t 1260256234501267) (.t 1260267123423456))))
  (.b (.b (.b (.t 1260267124523456) (.t 1260456123401256)) (.b (.t 1260456123423456) (.t 1260456235601234)))
  (.b (.b (.t 1260467123401246) (.t 1260467123401267)) (.b (.t 1260467123423456) (.t 1260467234601234)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values26 : L :=
  [123012604673456,123012605672356,123012612343467,123012623463467,123012623563456,123012623563567,124012604673456,124012605672456,124012605673456,124012612342356,124012612343456,124012624564567,124012634564567,125012605671234,125012605672345,125012605672356,125012605672456,125012605673456,125012612341245,125012612342356,125012612343456,125012612344567,125012612353456,125012612452346,125012623452356,125012623453456,126012612342345,126012612342346,126012612342356,126012612343456,126012612452345,126012612452346,126012612452356,126012612452456,126012612453456,126012623452356,126012623453456,126012623462456,126012705671234,126012705672345,126012712341245,126012712342345,126012712342346,126012712342356,126012712343456,126012712343467,126012712344567,126012712353456,126012712452345,126012712452356,126012712452456,126012712453456,126012723462456,126012723463467,126012723563456,126012723563567,126012724564567,126012734564567,126013404673456,126013505672356,126013623563456,126013712343467,126013723463467,126013723563567,126014505672456,126014505673456,126014512342356,126014512343456,126014724564567,126014734564567,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126015612452346,126015623452356,126015623453456,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723462456,126016723563456,126023404673456,126023405672356,126023412354567,126023423564567,126023712343467,126023712354567,126023723463467,126023723563456,126023723563567,126023723564567,126024505672356,126024505672456,126024505673456,126024512341245,126024512341256,126024512342346,126024512342356,126024512342456,126024512343456,126024612341246,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723564567,126024724564567,126024734564567,126025605671234,126025605672345,126025612341256,126025612342346,126025612342456,126025612344567,126025612353456,126025612452346,126025612562345,126025623452356,126025623453456,126025712562345,126026705671234,126026705672345,126026712341246,126026712341256,126026712342345,126026712342346,126026712342356,126026712342456,126026712343456,126026712344567,126026712353456,126026712452345,126026712452356,126026712452456,126026712453456,126026712562345,126026723462456,126034505672356,126034712354567,126034723564567,126036723563456,126045612341235,126045612341236,126045612341245,126045612342346,126045612342356,126045612342456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341246,126046712342356,126046712342456,126046712343456,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712352356,126056712353456,126056712452345,126056712452346,126056712452356,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723563456,126123723563457,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124734564567,126125623452346,126125623452456,126125623452567,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126712672346,126126712672356,126126712672456,126126723462456,126126723563456,126134734564567,126136713673456,126234723564567,126234734564567,126235623673456,126236723673456,127012702373456,127012702373457,127012702373467,127012702373567,127012702374567,127012702451234,127012702461234,127012702561234,127012702672345,127012702672346,127012702672356,127012702672456,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid26 : Good values26 :=
  leaves values26 (.b (.b (.b (.b (.b (.b (.t 1260467345601234) (.b (.t 1260567123401256) (.t 1260567123401267))) (.b (.b (.t 1260567124523456) (.t 1260567234501256)) (.b (.t 1260567234501267) (.t 1260567235601235))))
  (.b (.b (.b (.t 1260567235602345) (.t 1260567245601245)) (.b (.t 1260567345601245) (.t 1260567345612345)))
  (.b (.b (.t 1261234123502456) (.t 1261234123502457)) (.b (.t 1261234123502467) (.t 1261234123502567)))))
  (.b (.b (.b (.t 1261234123524567) (.b (.t 1261234123602456) (.t 1261234123602457))) (.b (.b (.t 1261234123602467) (.t 1261234123602567)) (.b (.t 1261234123624567) (.t 1261234124501256))))
  (.b (.b (.b (.t 1261234124501267) (.t 1261234124502456)) (.b (.t 1261234124502467) (.t 1261234124523456)))
  (.b (.b (.t 1261234124602467) (.t 1261234125602457)) (.b (.t 1261234125602567) (.t 1261234125623456))))))
  (.b (.b (.b (.b (.t 1261234125624567) (.b (.t 1261234126723456) (.t 1261234234501267))) (.b (.b (.t 1261234234523456) (.t 1261234234601267)) (.b (.t 1261234234602456) (.t 1261234234623456))))
  (.b (.b (.b (.t 1261234235601245) (.t 1261234235601267)) (.b (.t 1261234235602456) (.t 1261234235602457)))
  (.b (.b (.t 1261234235602467) (.t 1261234235602567)) (.b (.t 1261234235623456) (.t 1261234235624567)))))
  (.b (.b (.b (.t 1261234245602456) (.b (.t 1261234245602467) (.t 1261234245623456))) (.b (.b (.t 1261234345601245) (.t 1261234345601267)) (.b (.t 1261234345623456) (.t 1261234346701237))))
  (.b (.b (.b (.t 1261234456701256) (.t 1261234456701267)) (.b (.t 1261235123723456) (.t 1261235123723457)))
  (.b (.b (.t 1261235123723467) (.t 1261235123723567)) (.b (.t 1261235123724567) (.t 1261235345601256)))))))
  (.b (.b (.b (.b (.b (.t 1261235345601267) (.b (.t 1261235456702347) (.t 1261236123723456))) (.b (.b (.t 1261236123723457) (.t 1261236123723467)) (.b (.t 1261236123723567) (.t 1261236123724567))))
  (.b (.b (.b (.t 1261236345612367) (.t 1261236345623456)) (.b (.t 1261237125623456) (.t 1261237125623457)))
  (.b (.b (.t 1261237125623467) (.t 1261237125623567)) (.b (.t 1261237125624567) (.t 1261237235623456)))))
  (.b (.b (.b (.t 1261237235623457) (.b (.t 1261237235623467) (.t 1261237235623567))) (.b (.b (.t 1261237235624567) (.t 1261237345612367)) (.b (.t 1261237346723456) (.t 1261245125623456))))
  (.b (.b (.b (.t 1261245126723456) (.t 1261245234501267)) (.b (.t 1261245234523456) (.t 1261245234601256)))
  (.b (.b (.t 1261245234623456) (.t 1261245235601267)) (.b (.t 1261245235623456) (.t 1261245245601267))))))
  (.b (.b (.b (.b (.t 1261245245623456) (.b (.t 1261245345601267) (.t 1261245345623456))) (.b (.b (.t 1261247456723456) (.t 1261256234502567)) (.b (.t 1261256234623456) (.t 1261256235623456))))
  (.b (.b (.b (.t 1261256245623456) (.t 1261256345623456)) (.b (.t 1261267126723456) (.t 1261267345612367)))
  (.b (.b (.t 1261367345612367) (.t 1262345235601256)) (.b (.t 1262345345601256) (.t 1262346245601267)))))
  (.b (.b (.b (.b (.t 1262346346701237) (.t 1262356345601237)) (.b (.t 1262356345601367) (.t 1262356345612367)))
  (.b (.b (.t 1262356356701237) (.t 1262356456702347)) (.b (.t 1262367345612367) (.t 1262456456701247))))
  (.b (.b (.b (.t 1263456456701247) (.t 1263456456712347)) (.b (.t 1270127023734567) (.t 1270127026723456)))
  (.b (.b (.t 1270127123402457) (.t 1270127123402467)) (.b (.t 1270127123402567) (.t 1270127123424567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values27 : L :=
  [123012523453456,123012523453457,123012604562356,123012604672346,123012604673456,123012605672356,123012612343467,123012623463467,123012623563456,123012623563567,124012512344567,124012604562356,124012604671234,124012604672346,124012604673456,124012605672456,124012605673456,124012612342356,124012612343456,124012624564567,124012634564567,125012512562345,125012512572345,125012602344567,125012602451234,125012604561234,125012605671234,125012605672345,125012605672356,125012605672456,125012605673456,125012612341245,125012612342356,125012612452345,125012612452346,125012612452356,125012612452456,125012612453456,125012612562345,125012612672345,125012623453456,125012712343456,125012712353456,125012712452345,125012712452356,125012712452456,125012712453456,125012712572345,125012712672345,125012723452356,125012723453456,125012723453457,125013623453456,125013723453457,125014512344567,125015612344567,125015612562345,125015712572345,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712672345,125016723452356,125016723453456,125023412344567,125023412354567,125023423454567,125023612343456,125023712343456,125023712344567,125023712354567,125023723453456,125023723453457,125023723454567,125024512342567,125024512344567,125024712342567,125024712344567,125024712354567,125024723454567,125025612342456,125025612342467,125025612344567,125025612562345,125025623452567,125025712342456,125025712342467,125025712342567,125025712572345,125025723452567,125026712342456,125026712342467,125026712353456,125026712452345,125026712452356,125026712452456,125026712453456,125026712672345,125026723452356,125026723452567,125034712344567,125034712354567,125034723454567,125036712343456,125036723453456,125045612342567,125046712342567,125056712342456,125056712342467,125056712342567,125056723452567,125123412454567,125123412564567,125123412673456,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123623453456,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125125612562345,125125712572345,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012602363456,126012602562345,126012623452356,126012623453456,126012623462456,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723464567,126012723472456,126012723562367,126012723563457,126012723673456,126012724562467,126012734563467,126013404562356,126013404672346,126013404673456,126013505672356,126013623563456,126013712343467,126013723463467,126013723563567,126014505672456,126014505673456,126014512342356,126014512343456,126014604671234,126014724564567,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126015612452346,126015623452356,126015623453456,126016701672345,126016701672346,126016701672356,126016701672456,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723462456,126016723563456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023404672456,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023724563467,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126026723462456,126034505672356,126034712354567,126034723564567,126036723563456,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612342356,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712352356,126056712353456,126056712452345,126056712452346,126056712452356,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723563456,126123723563457,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124734564567,126125623452346,126125623452456,126125623452567,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126712672346,126126712672356,126126712672456,126126723462456,126126723563456,126134734564567,126136713673456,126234723564567,126234734564567,126235623673456,126236723673456,127012702373456,127012702373457,127012702373467,127012702373567,127012702374567,127012702451234,127012702461234,127012702561234,127012702672345,127012702672346,127012702672356,127012702672456,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid27 : Good values27 :=
  branches values25 values26 values27 valid25 valid26 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values28 : L :=
  [123012412343467,123012503450567,123012504562345,123012504572345,123012523453456,123012523453457,123012604562356,123012604672346,123012604673456,123012605672356,123012612343467,123012623463467,123012623563456,123012623563567,124012412344567,124012502340567,124012502344567,124012504561234,124012504562345,124012504571234,124012504572345,124012512341256,124012512341257,124012512354567,124012523454567,124012604562356,124012604671234,124012604672346,124012604673456,124012605672456,124012605673456,124012612341256,124012612341267,124012612342345,124012612342346,124012612342356,124012612342456,124012612343456,124012612354567,124012612364567,124012623454567,124012623464567,124012634564567,124012712341257,124012712341267,124012712342345,124012712342346,124012712342456,124012712343467,124012712364567,124012723464567,124012724564567,124013712343467,124014512474567,124014712344567,124014712474567,124015612341256,124015612342345,124015612344567,124015612354567,124015612474567,124015623454567,124015712341257,124015712342345,124016712341267,124016712342346,124016712342456,124016712344567,124016712364567,124016712474567,124016723464567,124016724564567,124023412344567,124023612343456,124023712343456,124023712343467,124023712344567,124024512342456,124024512342457,124024512342467,124024712342456,124024712342457,124024712342467,124025612341256,124025612342457,124025612342567,124025612344567,124025612352456,124025612352457,124025612352467,124025612352567,124025612354567,124025623452456,124025623452457,124025623452467,124025623452567,124025623454567,124025712341257,124025712342456,124025712342467,124025712342567,124025712352456,124025712352457,124025712352467,124025712352567,124025723452456,124025723452457,124025723452467,124025723452567,124026712341267,124026712342345,124026712342346,124026712342456,124026712342457,124026712342567,124026712343456,124026712344567,124026712352456,124026712352457,124026712352467,124026712352567,124026712364567,124026723452456,124026723452457,124026723452467,124026723452567,124026723464567,124026724564567,124034712344567,124036712343456,124045612342567,124045612351256,124045612352567,124045612361267,124045623452567,124045712342456,124045712342457,124045712342467,124045712342567,124045712351256,124045712352567,124045712361267,124045712474567,124045723452567,124046712342567,124046712351256,124046712352567,124046712361267,124046723452567,124056712342345,124056712342457,124056712351256,124056712352456,124056712352457,124056712352467,124056712361267,124056712474567,124056723452456,124056723452457,124056723452467,124123412373467,124123412451247,124123412451257,124123412451457,124123412452457,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125623454567,124125624564567,124126712674567,124126723464567,124126724564567,124135613564567,124136713674567,124234523454567,124234723474567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124345634564567,124346734674567,125012502350567,125012502450567,125012505672345,125012605672356,125012605672456,125012623453456,125012702451234,125012704571234,125012705671234,125012705672347,125012705672356,125012705672367,125012705672456,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723452567,125012723453467,125012723454567,125013404562345,125013404572345,125013503450567,125013623453456,125013723453457,125014502340567,125014502344567,125014504561234,125014504571234,125014512344567,125015601561234,125015601562345,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015701572345,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016705672356,125016705672456,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404570567,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023505670567,125023505672345,125023605673456,125023612343456,125023705673457,125023705673467,125023705673567,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125023723453567,125024502561234,125024502571234,125024504561234,125024504571234,125024505670567,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,125024705674567,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025705672345,125025712341245,125026712342356,125026712353456,125026712452346,125026723452356,125034505670567,125034505671235,125034505672345,125034705674567,125034712344567,125034712354567,125034723454567,125036705673456,125036712343456,125036723453456,125045605671234,125045612341235,125045612341256,125045712341235,125045712341257,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056712672356,125056712672456,125056723452345,125056723452567,125056723474567,125056723673456,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123623453456,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125125612562345,125125712572345,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012602363456,126012602562345,126012623452356,126012623453456,126012623462456,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723464567,126012723472456,126012723562367,126012723563457,126012723673456,126012724562467,126012734563467,126013404562356,126013404672346,126013404673456,126013505672356,126013623563456,126013712343467,126013723463467,126013723563567,126014505672456,126014505673456,126014512342356,126014512343456,126014604671234,126014724564567,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126015612452346,126015623452356,126015623453456,126016701672345,126016701672346,126016701672356,126016701672456,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723462456,126016723563456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023404672456,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023724563467,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126026723462456,126034505672356,126034712354567,126034723564567,126036723563456,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612342356,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712352356,126056712353456,126056712452345,126056712452346,126056712452356,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723563456,126123723563457,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124734564567,126125623452346,126125623452456,126125623452567,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126712672346,126126712672356,126126712672456,126126723462456,126126723563456,126134734564567,126136713673456,126234723564567,126234734564567,126235623673456,126236723673456,127012702373456,127012702373457,127012702373467,127012702373567,127012702374567,127012702451234,127012702461234,127012702561234,127012702672345,127012702672346,127012702672356,127012702672456,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid28 : Good values28 :=
  branches values24 values27 values28 valid24 valid27 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values29 : L :=
  [123012312353567,123012334564567,123012334674567,123012404573567,123012412343467,123012412453456,123012412453457,123012412454567,123012412463467,123012434564567,123012434674567,123012503450567,123012504562345,123012504572345,123012512353467,123012512452347,123012512452367,123012512453456,123012512453457,123012512453467,123012512454567,123012512563456,123012512563567,123012512564567,123012512573457,123012523452367,123012523453467,123012604562356,123012604672346,123012604673456,123012605672356,123012612343467,123012612353467,123012612353567,123012612363456,123012612363457,123012612363467,123012612363567,123012612452347,123012612452367,123012612453467,123012612463467,123012612562345,123012612562347,123012612562357,123012612563456,123012612563457,123012612563567,123012612564567,123012612673456,123012612673467,123012612673567,123012612674567,123012623452367,123012623453456,123012623453467,123012623472456,123012623563456,123012623563457,123012634563467,123012712363456,123012712363457,123012712363467,123012712363567,123012712562345,123012712562347,123012712562357,123012712563457,123012712573457,123012712673456,123012712673467,123012712673567,123012712674567,123012723453457,123012723463467,123012723472456,123012723563457,123012723563567,123012734563467,123013412363456,123013412373457,123013412373467,123013512353567,123013512373567,123013612363456,123013712373457,123013712373467,123013712373567,123013734564567,123013734674567,123014512363456,123014512373457,123014512453456,123014512453457,123014512454567,123014612373467,123014612463467,123014734564567,123014734674567,123015612353467,123015612353567,123015612363456,123015612373567,123015612452367,123015612453467,123015612563456,123015612563567,123015612564567,123015623452367,123015623453456,123015623453467,123015712373457,123015712452347,123015712573457,123015723453457,123016712363456,123016712363457,123016712363467,123016712363567,123016712373467,123016712373567,123016712452347,123016712562345,123016712562347,123016712562357,123016712563457,123016712673456,123016712673467,123016712673567,123016712674567,123016723463467,123016723472456,123016723563457,123016723563567,123016734563467,123023412451256,123023412451567,123023412672456,123023423452567,123023423453567,123023423454567,123023423462367,123023423474567,123023423564567,123023423673456,123023423674567,123023512353567,123023523453567,123023612451256,123023612562345,123023623452345,123023623453456,123023623462367,123023623562356,123023623563456,123023623673456,123023634564567,123023712451567,123023712562345,123023712672456,123023723452345,123023723452567,123023723453456,123023723454567,123023723474567,123023723562356,123023723563456,123023723564567,123023723674567,123023734674567,123024512453456,123024512453457,123024512454567,123024512561267,123024523452367,123024523452567,123024523453567,123024523462367,123024523462456,123024523472456,123024523472467,123024523472567,123024523562367,123024523672456,123024524562467,123024525672567,123024612463467,123024623462367,123024623462456,123024623472467,123024624562467,123024712451256,123024712451567,123024712561267,123024712672456,123024723452367,123024723454567,123024723462367,123024723472456,123024723472567,123024723474567,123024723562367,123024723564567,123024723672456,123024723673456,123024723674567,123024725672567,123024734564567,123024734674567,123025612353467,123025612353567,123025612452347,123025612452367,123025612453467,123025612563456,123025612563567,123025612564567,123025623452347,123025623452456,123025623452467,123025623453456,123025623453467,123025623462367,123025623462456,123025623472456,123025623472457,123025623472467,123025623472567,123025623562367,123025623572567,123025623672456,123025624562467,123025712561267,123025712573457,123025723452347,123025723452456,123025723452467,123025723452567,123025723453457,123025723472457,123025723572567,123025725672567,123026712363456,123026712363457,123026712363467,123026712363567,123026712451256,123026712562347,123026712562357,123026712563457,123026712673456,123026712673467,123026712673567,123026712674567,123026723452345,123026723452347,123026723452367,123026723452456,123026723452467,123026723453456,123026723462367,123026723463467,123026723472457,123026723472567,123026723562356,123026723562367,123026723563456,123026723563457,123026723563567,123026723572567,123026723672456,123026723673456,123026734563467,123026734564567,123034523453567,123034612363456,123034612451256,123034623462367,123034712373457,123034712373467,123034712451567,123034712672456,123034723452567,123034723454567,123034723474567,123034723564567,123034723673456,123034723674567,123035712373567,123036712562345,123036723452345,123036723453456,123036723562356,123036723563456,123036723673456,123036734564567,123045612361267,123045612363456,123045623452567,123045623462456,123045624562467,123045712361267,123045712373457,123045712561267,123045723452367,123045723462367,123045723472456,123045723472467,123045723472567,123045723562367,123045723672456,123045725672567,123046712361267,123046712373467,123046712451256,123046723452567,123046723472467,123056712361267,123056712373567,123056712452347,123056723452347,123056723452367,123056723452456,123056723452467,123056723452567,123056723462367,123056723472456,123056723472457,123056723472467,123056723472567,123056723562367,123056723572567,123056723672456,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412463467,123123434564567,123123434674567,123123512353567,123123512354567,123123512373567,123123512453456,123123512453457,123123512563467,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123624563456,123123712373456,123123712373457,123123712373467,123123712373567,123123712374567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123724573457,123123724673467,123123725673567,123124512454567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623453467,123125623563567,123125712573457,123125723453457,123126712673467,123126712673567,123126723463467,123126723563457,123126723563567,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523453456,123234523453457,123234523454567,123234523563456,123234523573457,123234623463467,123234623563456,123234623673467,123234723573457,123234723673467,123235623563567,123235623673567,123235624563456,123235634563456,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734563467,123236734673467,123236735673567,123345634563456,123345634564567,123345634673467,123345645674567,123345734573457,123345734573567,123346734673467,123346734674567,123346745674567,123356735673567,123456745674567,124012401454567,124012402340456,124012402340457,124012402340467,124012404574567,124012501454567,124012504562345,124012504572345,124012604562345,124012604672346,124012605672456,124012624564567,124012704562367,124012704572345,124012704572357,124012704572567,124012704574567,124012704672346,124012704672367,124012704672456,124012705671234,124012705672347,124012705672456,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,124012723474567,124012724564567,124012724674567,124012734674567,124013704573567,124013712343467,124014501454567,124014502340567,124014502344567,124014502454567,124014504561234,124014504571234,124014505671234,124014512454567,124014512474567,124014604671234,124014704574567,124014712344567,124014712474567,124015601561234,124015604561235,124015604562345,124015604671235,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015612474567,124015623454567,124015701571234,124015704571235,124015704572345,124015712342345,124016701671234,124016704561236,124016704571256,124016704571356,124016704671236,124016704672346,124016704672456,124016705671234,124016705671236,124016705672346,124016705672456,124016712342346,124016712342456,124016712344567,124016712364567,124016712474567,124016723464567,124016724564567,124023402450567,124023402454567,124023404560456,124023404560567,124023404564567,124023404570457,124023404570567,124023404670467,124023404670567,124023404674567,124023405671245,124023412344567,124023412454567,124023604563456,124023604673456,124023605673456,124023612343456,124023634564567,124023704563467,124023704573457,124023704673467,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,124024712344567,124026704562346,124026704562456,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045605671234,124045605671235,124045605672345,124045612341245,124045612562345,124045712341245,124045712344567,124045712351567,124045712373567,124045712572345,124045712672356,124045723452567,124045723474567,124045723673456,124046705671234,124046705671235,124046705672345,124046712341246,124046712562345,124046712672346,124046712672456,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712474567,124056712562345,124056712672346,124056712672456,124056723454567,124123412373467,124123412451245,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125623454567,124125624564567,124126712674567,124126723464567,124126724564567,124135613564567,124136713674567,124234523454567,124234723474567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124345634564567,124346734674567,125012502350567,125012502450567,125012505672345,125012605672356,125012605672456,125012623453456,125012702451234,125012704571234,125012705671234,125012705672347,125012705672356,125012705672367,125012705672456,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723452567,125012723453467,125012723454567,125013404562345,125013404572345,125013503450567,125013623453456,125013723453457,125014502340567,125014502344567,125014504561234,125014504571234,125014512344567,125015601561234,125015601562345,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015701572345,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016705672356,125016705672456,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404570567,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023505670567,125023505672345,125023605673456,125023612343456,125023705673457,125023705673467,125023705673567,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125023723453567,125024502561234,125024502571234,125024504561234,125024504571234,125024505670567,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,125024705674567,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025705672345,125025712341245,125026712342356,125026712353456,125026712452346,125026723452356,125034505670567,125034505671235,125034505672345,125034705674567,125034712344567,125034712354567,125034723454567,125036705673456,125036712343456,125036723453456,125045605671234,125045612341235,125045612341256,125045712341235,125045712341257,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056712672356,125056712672456,125056723452345,125056723452567,125056723474567,125056723673456,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123623453456,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125125612562345,125125712572345,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012602363456,126012602562345,126012623452356,126012623453456,126012623462456,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723464567,126012723472456,126012723562367,126012723563457,126012723673456,126012724562467,126012734563467,126013404562356,126013404672346,126013404673456,126013505672356,126013623563456,126013712343467,126013723463467,126013723563567,126014505672456,126014505673456,126014512342356,126014512343456,126014604671234,126014724564567,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126015612452346,126015623452356,126015623453456,126016701672345,126016701672346,126016701672356,126016701672456,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723462456,126016723563456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023404672456,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023724563467,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126026723462456,126034505672356,126034712354567,126034723564567,126036723563456,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612342356,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712352356,126056712353456,126056712452345,126056712452346,126056712452356,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723563456,126123723563457,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124734564567,126125623452346,126125623452456,126125623452567,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126712672346,126126712672356,126126712672456,126126723462456,126126723563456,126134734564567,126136713673456,126234723564567,126234734564567,126235623673456,126236723673456,127012702373456,127012702373457,127012702373467,127012702373567,127012702374567,127012702451234,127012702461234,127012702561234,127012702672345,127012702672346,127012702672356,127012702672456,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid29 : Good values29 :=
  branches values21 values28 values29 valid21 valid28 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values30 : L :=
  [123012301343456,123012301343457,123012301343467,123012301353567,123012303463456,123012303473457,123012303473467,123012303573567,123012401343456,123012401343457,123012401343467,123012501353567,123012503450567,123012504562345,123012504572345,123012523453456,123012523453457,123012603462456,123012603463456,123012603562345,123012604562345,123012604672346,123012605672356,123012623453456,123012623463467,123012623563567,123012703452567,123012703472457,123012703472467,123012703473457,123012703473467,123012703474567,123012703572345,123012703572567,123012703573567,123012703672346,123012703672356,123012703673456,123012704562367,123012704572345,123012704572357,123012704672346,123012704672367,123012705672356,123012705672367,123012723453457,123012723463467,123012723563567,123012723573457,123012723673456,123012723673467,123012723673567,123012734563467,123012734573567,123013401340456,123013401340457,123013401340467,123013402343456,123013402343457,123013402343467,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013404673456,123013404674567,123013412343456,123013412343457,123013412343467,123013412363456,123013412373457,123013412373467,123013501350567,123013502353567,123013503450567,123013503560567,123013503670567,123013512353567,123013512373567,123013603463456,123013603673456,123013612363456,123013703473457,123013703473467,123013703474567,123013703573567,123013703673456,123013704573567,123013712373457,123013712373467,123013712373567,123013734564567,123013734674567,123014501450567,123014501453456,123014501453457,123014501454567,123014503470567,123014503561234,123014503571234,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014512363456,123014512373457,123014601463467,123014603671234,123014612373467,123014703474567,123014734564567,123014734674567,123015601563456,123015601563567,123015601564567,123015603461245,123015603562345,123015603671235,123015603671345,123015604561235,123015604562345,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612363456,123015612373567,123015612453467,123015623453456,123015623453467,123015701573457,123015703471245,123015703572345,123015704571235,123015704572345,123015712353457,123015712373457,123015723453457,123016701673456,123016701673467,123016701673567,123016701674567,123016703451256,123016703471246,123016703471456,123016703571256,123016703672346,123016703672356,123016704561236,123016704571356,123016704671236,123016704672346,123016705671236,123016705672356,123016712363456,123016712363467,123016712363567,123016712373467,123016712373567,123016713563457,123016723463467,123016723563567,123016734563467,123023404573567,123023604673456,123023703453567,123023703474567,123023703673456,123023734563467,123023734573567,123024612343467,123025603452345,123025703452345,123026703452356,123026703462346,123026703562356,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034505670567,123034505671235,123034603460367,123034604560456,123034604671234,123034703564567,123034703674567,123034704570457,123034704574567,123034704670467,123034705674567,123034712374567,123034712451567,123034712474567,123034712672456,123034723452567,123034723474567,123034723673456,123035603560367,123035603673456,123035604561234,123035605671235,123035612562345,123035704571234,123035705670567,123035712572345,123036703673456,123036704573456,123036704671234,123036705671235,123036705673456,123036712341456,123036712363456,123036712373456,123036712562345,123036712672346,123036712672356,123036734564567,123045604560467,123045604671234,123045605671235,123045605671245,123045605672345,123045612341234,123045612343456,123045612344567,123045612363456,123045612562345,123045705670567,123045705671234,123045712341234,123045712343457,123045712343567,123045712344567,123045712351567,123045712373457,123045712373567,123045712572345,123045712672356,123046705671235,123046705671245,123046705672345,123046712341234,123046712343467,123046712344567,123046712373467,123046712562345,123046712672346,123056705671235,123056712343467,123056712351235,123056712353467,123056712353567,123056712373567,123056712451245,123056712453467,123056712672356,123056713453456,123056723452345,123056723453467,123123412343456,123123412343457,123123412343467,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412453467,123123412463467,123123412563467,123123424563467,123123512353567,123123512354567,123123512373567,123123512453456,123123512453457,123123512563567,123123515673457,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123624563456,123123712373456,123123712373457,123123712373467,123123712373567,123123712374567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123724573457,123123724673467,123123725673567,123124512454567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623453467,123125623563567,123125712573457,123125723453457,123126712673467,123126712673567,123126723463467,123126723563457,123126723563567,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523453456,123234523453457,123234523454567,123234523563456,123234523573457,123234623463467,123234623563456,123234623673467,123234723573457,123234723673467,123235623563567,123235623673567,123235624563456,123235634563456,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734563467,123236734673467,123236735673567,123345634563456,123345634564567,123345634673467,123345645674567,123345734573457,123345734573567,123346734673467,123346734674567,123346745674567,123356735673567,123456745674567,124012401454567,124012402340456,124012402340457,124012402340467,124012404574567,124012501454567,124012504562345,124012504572345,124012604562345,124012604672346,124012605672456,124012624564567,124012704562367,124012704572345,124012704572357,124012704572567,124012704574567,124012704672346,124012704672367,124012704672456,124012705671234,124012705672347,124012705672456,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,124012723474567,124012724564567,124012724674567,124012734674567,124013704573567,124013712343467,124014501454567,124014502340567,124014502344567,124014502454567,124014504561234,124014504571234,124014505671234,124014512454567,124014512474567,124014604671234,124014704574567,124014712344567,124014712474567,124015601561234,124015604561235,124015604562345,124015604671235,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015612474567,124015623454567,124015701571234,124015704571235,124015704572345,124015712342345,124016701671234,124016704561236,124016704571256,124016704571356,124016704671236,124016704672346,124016704672456,124016705671234,124016705671236,124016705672346,124016705672456,124016712342346,124016712342456,124016712344567,124016712364567,124016712474567,124016723464567,124016724564567,124023402450567,124023402454567,124023404560456,124023404560567,124023404564567,124023404570457,124023404570567,124023404670467,124023404670567,124023404674567,124023405671245,124023412344567,124023412454567,124023604563456,124023604673456,124023605673456,124023612343456,124023634564567,124023704563467,124023704573457,124023704673467,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,124024712344567,124026704562346,124026704562456,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045605671234,124045605671235,124045605672345,124045612341245,124045612562345,124045712341245,124045712344567,124045712351567,124045712373567,124045712572345,124045712672356,124045723452567,124045723474567,124045723673456,124046705671234,124046705671235,124046705672345,124046712341246,124046712562345,124046712672346,124046712672456,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712474567,124056712562345,124056712672346,124056712672456,124056723454567,124123412373467,124123412451245,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125623454567,124125624564567,124126712674567,124126723464567,124126724564567,124135613564567,124136713674567,124234523454567,124234723474567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124345634564567,124346734674567,125012502350567,125012502450567,125012505672345,125012605672356,125012605672456,125012623453456,125012702451234,125012704571234,125012705671234,125012705672347,125012705672356,125012705672367,125012705672456,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723452567,125012723453467,125012723454567,125013404562345,125013404572345,125013503450567,125013623453456,125013723453457,125014502340567,125014502344567,125014504561234,125014504571234,125014512344567,125015601561234,125015601562345,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015701572345,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016705672356,125016705672456,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404570567,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023505670567,125023505672345,125023605673456,125023612343456,125023705673457,125023705673467,125023705673567,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125023723453567,125024502561234,125024502571234,125024504561234,125024504571234,125024505670567,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,125024705674567,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025705672345,125025712341245,125026712342356,125026712353456,125026712452346,125026723452356,125034505670567,125034505671235,125034505672345,125034705674567,125034712344567,125034712354567,125034723454567,125036705673456,125036712343456,125036723453456,125045605671234,125045612341235,125045612341256,125045712341235,125045712341257,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056712672356,125056712672456,125056723452345,125056723452567,125056723474567,125056723673456,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123623453456,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125125612562345,125125712572345,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012602363456,126012602562345,126012623452356,126012623453456,126012623462456,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723464567,126012723472456,126012723562367,126012723563457,126012723673456,126012724562467,126012734563467,126013404562356,126013404672346,126013404673456,126013505672356,126013623563456,126013712343467,126013723463467,126013723563567,126014505672456,126014505673456,126014512342356,126014512343456,126014604671234,126014724564567,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126015612452346,126015623452356,126015623453456,126016701672345,126016701672346,126016701672356,126016701672456,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723462456,126016723563456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023404672456,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023724563467,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126026723462456,126034505672356,126034712354567,126034723564567,126036723563456,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612342356,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712352356,126056712353456,126056712452345,126056712452346,126056712452356,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723563456,126123723563457,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124734564567,126125623452346,126125623452456,126125623452567,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126712672346,126126712672356,126126712672456,126126723462456,126126723563456,126134734564567,126136713673456,126234723564567,126234734564567,126235623673456,126236723673456,127012702373456,127012702373457,127012702373467,127012702373567,127012702374567,127012702451234,127012702461234,127012702561234,127012702672345,127012702672346,127012702672356,127012702672456,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid30 : Good values30 :=
  branches values14 values29 values30 valid14 valid29 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values31 : L :=
  [123012703474567,123012703673456,123012704562367,123012704572357,123012704672367,123012705672367,124012704562367,124012704572357,124012704672367,124012705671234,124012705672347,124012705672467,124012705673467,125012702451234,125012704571234,125012705671234,125012705672347,125012705672367,125012705672467,125012705673467,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,127012702373456,127012702374567,127012702451234,127012702461234,127012702474567,127012702561234,127012702572345,127012702672345,127012702673456,127012704571234,127012704671234,127012705671234,127012712363456,127012712363457,127012712363467,127012712363567,127012712364567,127012712562345,127012712562347,127012712562357,127012712562457,127012712563457,127012723464567,127012723472456,127012723472457,127012723472467,127012723474567,127012723563457,127012723572567,127012723573457,127012723673467,127012723673567,127012724572567,127012724674567,127012734573567,127012734674567,127013404562367,127013404572357,127013404672367,127013505672367,127013703474567,127013703673456,127014505671234,127014505672347,127014505672467,127014505673467,127015612342367,127015612352367,127015612452367,127015613452367,127015623452367,127015702451234,127015704571234,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712353457,127016712363457,127016712452347,127016712462347,127016712562347,127016712563457,127016713563457,127016714562347,127016723472456,127016723563457,127023402674567,127023404561236,127023404571236,127023404572356,127023404572567,127023404573567,127023404671236,127023405671236,127023412364567,127023412674567,127023423674567,127023602673456,127023612673456,127023703474567,127023703673456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023723573457,127023723673456,127023723673467,127023723673567,127023723674567,127023725673457,127023734573567,127024502571234,127024505671234,127024505672346,127024512341257,127024512342345,127024512342347,127024512342357,127024512342457,127024512343457,127024602671234,127024612341267,127024612342346,127024612342347,127024612342367,127024612342467,127024612343467,127024712342456,127024712342457,127024712342467,127024712342567,127024712344567,127024723464567,127024723474567,127024723674567,127024724674567,127024734674567,127025602671234,127025602672345,127025612341236,127025612341267,127025612342345,127025612342347,127025612342356,127025612342367,127025612342457,127025612342567,127025612343456,127025612343467,127025612344567,127025612352345,127025612352347,127025612352357,127025612352457,127025612353456,127025612353467,127025612353567,127025612354567,127025612452345,127025612452347,127025612452356,127025612452367,127025612452456,127025612452467,127025612453456,127025612453467,127025612672345,127025623452345,127025623452347,127025623452356,127025623452367,127025623452457,127025623452567,127025623453456,127025623453467,127025623454567,127025704571234,127025712341236,127025712352345,127025712352347,127025712352357,127025712352457,127025712353457,127025723452345,127025723452347,127025723452357,127025723452457,127025723453457,127026704671234,127026705671234,127026705672345,127026712341236,127026712342456,127026712342457,127026712342467,127026712342567,127026712344567,127026712352345,127026712352347,127026712352357,127026712352457,127026712353457,127026712363456,127026712363457,127026712363467,127026712363567,127026712364567,127026712562345,127026712562347,127026712562357,127026712562457,127026712563457,127026723452345,127026723452347,127026723452356,127026723452457,127026723452567,127026723453456,127026723462367,127026723462456,127026723463467,127026723464567,127026723472456,127026723562367,127026723563456,127026723563457,127026723563567,127026723673456,127026724562467,127026724564567,127026734563467,127026734564567,127034505672367,127034712374567,127036712373456,127045612341236,127045612342367,127045712341236,127045712341257,127045712342345,127045712342347,127045712342356,127045712342357,127045712342367,127045712342457,127045712342567,127045712343457,127045712343567,127046712341236,127046712341267,127046712342346,127046712342347,127046712342467,127046712343467,127056712341245,127056712341267,127056712342345,127056712342347,127056712342356,127056712342367,127056712342457,127056712342567,127056712343456,127056712343467,127056712344567,127056712352345,127056712352347,127056712352357,127056712352367,127056712352457,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452347,127056712452356,127056712452456,127056712452467,127056712453456,127056712453467,127056712672345,127056723452345,127056723452347,127056723452356,127056723452457,127056723452567,127056723453456,127056723453467,127056723454567,127123412362456,127123412362457,127123412362467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid31 : Good values31 :=
  leaves values31 (.b (.b (.b (.b (.b (.b (.t 1270127123623456) (.b (.t 1270127123623457) (.t 1270127123623467))) (.b (.b (.t 1270127123623567) (.t 1270127123624567)) (.b (.t 1270127125623457) (.t 1270127234502567))))
  (.b (.b (.b (.t 1270127234724567) (.t 1270127236723456)) (.b (.t 1270127236723457) (.t 1270127236723467)))
  (.b (.b (.t 1270127236723567) (.t 1270127236724567)) (.b (.t 1270127256723457) (.t 1270127345602367)))))
  (.b (.b (.b (.t 1270127345723567) (.b (.t 1270127456702347) (.t 1270127456723467))) (.b (.b (.t 1270156236712345) (.t 1270167234712456)) (.b (.t 1270167345712356) (.t 1270234045723567))))
  (.b (.b (.b (.t 1270234123602456) (.t 1270234123602457)) (.b (.t 1270234123602467) (.t 1270234123602567)))
  (.b (.b (.t 1270234123624567) (.t 1270234236702456)) (.b (.t 1270234236702457) (.t 1270234236702467))))))
  (.b (.b (.b (.b (.t 1270234236702567) (.b (.t 1270234236724567) (.t 1270234456701267))) (.b (.b (.t 1270236345601267) (.t 1270237123623456)) (.b (.t 1270237123623457) (.t 1270237123623467))))
  (.b (.b (.b (.t 1270237123623567) (.t 1270237123624567)) (.b (.t 1270237236723456) (.t 1270237236723457)))
  (.b (.b (.t 1270237236723467) (.t 1270237236723567)) (.b (.t 1270237236724567) (.t 1270237345723567)))))
  (.b (.b (.b (.t 1270245056723467) (.b (.t 1270245123401257) (.t 1270245123423457))) (.b (.b (.t 1270246123401267) (.t 1270246123423467)) (.b (.t 1270247123424567) (.t 1270247456723467))))
  (.b (.b (.b (.t 1270256123401267) (.t 1270256123423456)) (.b (.t 1270256123423467) (.t 1270256123424567)))
  (.b (.b (.t 1270256123523456) (.t 1270256123523467)) (.b (.t 1270256123523567) (.t 1270256123524567)))))))
  (.b (.b (.b (.b (.b (.t 1270256124523456) (.b (.t 1270256124523467) (.t 1270256234501267))) (.b (.b (.t 1270256234523456) (.t 1270256234523467)) (.b (.t 1270256234524567) (.t 1270257123523457))))
  (.b (.b (.b (.t 1270257234523457) (.t 1270267123424567)) (.b (.t 1270267123523457) (.t 1270267123623456)))
  (.b (.b (.t 1270267123623457) (.t 1270267123623467)) (.b (.t 1270267123623567) (.t 1270267123624567)))))
  (.b (.b (.b (.t 1270267125623457) (.b (.t 1270267234523456) (.t 1270267234523467))) (.b (.b (.t 1270267234524567) (.t 1270267235623456)) (.b (.t 1270267235623457) (.t 1270267235623467))))
  (.b (.b (.b (.t 1270267235623567) (.t 1270267235624567)) (.b (.t 1270267236723456) (.t 1270267245623467)))
  (.b (.b (.t 1270267346723456) (.t 1270267456723456)) (.b (.t 1270347456701237) (.t 1270367345601237))))))
  (.b (.b (.b (.b (.t 1270456236701234) (.b (.t 1270457123401257) (.t 1270457123423457))) (.b (.b (.t 1270457123423567) (.t 1270457235701234)) (.b (.t 1270467123401267) (.t 1270467123423467))))
  (.b (.b (.b (.t 1270467236701234) (.t 1270567123401245)) (.b (.t 1270567123401267) (.t 1270567123423456)))
  (.b (.b (.t 1270567123423467) (.t 1270567123424567)) (.b (.t 1270567123523456) (.t 1270567123523467)))))
  (.b (.b (.b (.t 1270567123523567) (.b (.t 1270567123524567) (.t 1270567124523456))) (.b (.b (.t 1270567234501267) (.t 1270567234523456)) (.b (.t 1270567234523467) (.t 1270567234524567))))
  (.b (.b (.b (.t 1270567234701245) (.t 1270567236701235)) (.b (.t 1270567236702345) (.t 1270567246701245)))
  (.b (.b (.t 1270567346701245) (.t 1271234123602456)) (.b (.t 1271234123602457) (.t 1271234123602467)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values32 : L :=
  [124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,127012712342456,127012712344567,127012712363456,127012712363457,127012712363467,127012712363567,127012712364567,127014512342357,127014512342567,127014512343457,127014612342367,127014712344567,127015612342367,127015612343467,127015612344567,127015612353467,127015612353567,127015612354567,127015612452367,127015712341245,127015712353457,127015712452347,127016712341245,127016712342456,127016712353457,127016712363456,127016712363457,127016712363467,127016712363567,127016712364567,127016712452347,127024512341245,127024512341256,127024512342347,127024512342357,127024512342457,127024512343457,127024612341246,127024612342347,127024612342367,127024612342467,127024712341245,127024712341246,127024712341256,127024712342457,127024712342467,127024712342567,127024712344567,127025612341236,127025612341245,127025612341256,127025612342347,127025612342367,127025612342457,127025612342567,127025612343467,127025612344567,127025612352345,127025612352347,127025612352357,127025612352457,127025612353467,127025612353567,127025612354567,127025612452347,127025612452367,127025712341236,127025712341245,127025712352345,127025712352347,127025712352357,127025712352457,127025712353457,127026712341236,127026712341246,127026712341256,127026712342456,127026712342457,127026712342467,127026712342567,127026712352345,127026712352347,127026712352357,127026712352457,127026712353457,127026712363456,127026712363457,127026712363467,127026712363567,127026712364567,127045612342367,127045712341245,127045712341256,127045712342347,127045712342367,127045712342457,127045712342567,127046712341246,127046712342347,127046712342367,127046712342467,127056712341236,127056712341245,127056712341256,127056712342347,127056712342367,127056712342457,127056712342567,127056712352345,127056712352347,127056712352357,127056712352457,127056712452347,127123412362456,127123412362457,127123412362467,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414562367,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123434674567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734563467,127124512562345,127124512562356,127124512562456,127124512562467,127124512563456,127124512563467,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124515672347,127124523452345,127124523452456,127124523453456,127124523462346,127124523462456,127124523463456,127124523562356,127124523562456,127124523563456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid32 : Good values32 :=
  leaves values32 (.b (.b (.b (.b (.b (.b (.t 1271234123602567) (.b (.t 1271234123624567) (.t 1271234123723456))) (.b (.b (.t 1271234123723457) (.t 1271234123723467)) (.b (.t 1271234123723567) (.t 1271234123724567))))
  (.b (.b (.b (.t 1271234124501257) (.t 1271234124501267)) (.b (.t 1271234124502457) (.t 1271234124502567)))
  (.b (.b (.t 1271234124512457) (.t 1271234124523457)) (.b (.t 1271234124523467) (.t 1271234124602467)))))
  (.b (.b (.b (.t 1271234124712457) (.b (.t 1271234125602457) (.t 1271234125602567))) (.b (.b (.t 1271234125623456) (.t 1271234125624567)) (.b (.t 1271234125712457) (.t 1271234126723456))))
  (.b (.b (.b (.t 1271234145712457) (.t 1271234234512567)) (.b (.t 1271234234523456) (.t 1271234234623456)))
  (.b (.b (.t 1271234234702457) (.t 1271234234702467)) (.b (.t 1271234234702567) (.t 1271234234724567))))))
  (.b (.b (.b (.b (.t 1271234235623456) (.b (.t 1271234235701245) (.t 1271234236701246))) (.b (.b (.t 1271234236701256) (.t 1271234236702456)) (.b (.t 1271234236702457) (.t 1271234236702467))))
  (.b (.b (.b (.t 1271234236702567) (.t 1271234236712456)) (.b (.t 1271234236724567) (.t 1271234245601267)))
  (.b (.b (.t 1271234245623456) (.t 1271234245623467)) (.b (.t 1271234245702457) (.t 1271234245702567)))))
  (.b (.b (.b (.t 1271234245712457) (.b (.t 1271234246702467) (.t 1271234256701245))) (.b (.b (.t 1271234256702457) (.t 1271234256702567)) (.b (.t 1271234345623456) (.t 1271234345701245))))
  (.b (.b (.b (.t 1271234346701256) (.t 1271234456701247)) (.b (.t 1271234456701256) (.t 1271234456723456)))
  (.b (.b (.t 1271234456723467) (.t 1271235125623456)) (.b (.t 1271235125623457) (.t 1271235125623467)))))))
  (.b (.b (.b (.b (.b (.t 1271235125623567) (.b (.t 1271235125624567) (.t 1271235234502567))) (.b (.b (.t 1271235234702567) (.t 1271235235702567)) (.b (.t 1271235245702567) (.t 1271235256723457))))
  (.b (.b (.b (.t 1271235345701257) (.t 1271235345701267)) (.b (.t 1271235345712567) (.t 1271235346701256)))
  (.b (.b (.t 1271235356701256) (.t 1271235456701256)) (.b (.t 1271236123723456) (.t 1271236123723457)))))
  (.b (.b (.b (.t 1271236123723467) (.b (.t 1271236123723567) (.t 1271236123724567))) (.b (.b (.t 1271236126723456) (.t 1271236126723457)) (.b (.t 1271236126723467) (.t 1271236126723567))))
  (.b (.b (.b (.t 1271236126724567) (.t 1271236345601267)) (.b (.t 1271236345623456) (.t 1271236345701267)))
  (.b (.b (.t 1271236346701267) (.t 1271236356701267)) (.b (.t 1271236456701267) (.t 1271237124523456))))))
  (.b (.b (.b (.b (.t 1271237124523457) (.b (.t 1271237124523467) (.t 1271237124523567))) (.b (.b (.t 1271237124524567) (.t 1271237125623456)) (.b (.t 1271237125623457) (.t 1271237125623467))))
  (.b (.b (.b (.t 1271237125623567) (.t 1271237125624567)) (.b (.t 1271237234523456) (.t 1271237234523457)))
  (.b (.b (.t 1271237234523467) (.t 1271237234523567)) (.b (.t 1271237234524567) (.t 1271237235623456)))))
  (.b (.b (.b (.b (.t 1271237235623457) (.t 1271237235623467)) (.b (.t 1271237235623567) (.t 1271237235624567)))
  (.b (.b (.t 1271237346723456) (.t 1271245125623456)) (.b (.t 1271245125623467) (.t 1271245126723456))))
  (.b (.b (.b (.t 1271245234523456) (.t 1271245234623456)) (.b (.t 1271245234701257) (.t 1271245234701267)))
  (.b (.b (.t 1271245234702567) (.t 1271245234712567)) (.b (.t 1271245235623456) (.t 1271245236701256)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values33 : L :=
  [123012703474567,123012703673456,123012704562367,123012704572357,123012704672367,123012705672367,124012704562367,124012704572357,124012704672367,124012705671234,124012705672347,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,125012702451234,125012704571234,125012705671234,125012705672347,125012705672367,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,127012702373456,127012702374567,127012702451234,127012702461234,127012702474567,127012702561234,127012702572345,127012702672345,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567,127012712562345,127012712562347,127012712562357,127012712562457,127012712563457,127012723464567,127012723472456,127012723472457,127012723472467,127012723474567,127012723563457,127012723572567,127012723573457,127012723673467,127012723673567,127012724572567,127012724674567,127012734573567,127012734674567,127013404562367,127013404572357,127013404672367,127013505672367,127013703474567,127013703673456,127014505671234,127014505672347,127014505672467,127014505673467,127014512342357,127014512342567,127014512343457,127014612342367,127014712344567,127015612343467,127015612344567,127015612352367,127015612353467,127015612353567,127015612354567,127015613452367,127015623452367,127015702451234,127015704571234,127015712341245,127015712353457,127015712452347,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712341245,127016712342456,127016712363456,127016712363467,127016712363567,127016712364567,127016712462347,127016712562347,127016712563457,127016713563457,127016714562347,127016723472456,127016723563457,127023402674567,127023404561236,127023404571236,127023404572356,127023404572567,127023404573567,127023404671236,127023405671236,127023412364567,127023412674567,127023423674567,127023602673456,127023612673456,127023703474567,127023703673456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023723573457,127023723673456,127023723673467,127023723673567,127023723674567,127023725673457,127023734573567,127024502571234,127024505671234,127024505672346,127024512341245,127024512341256,127024512341257,127024512342345,127024602671234,127024612341246,127024612341267,127024612342346,127024612343467,127024712341245,127024712341246,127024712341256,127024712342456,127024723464567,127024723474567,127024723674567,127024724674567,127024734674567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612452467,127025612453456,127025612453467,127025612672345,127025623452345,127025623452347,127025623452356,127025623452367,127025623452457,127025623452567,127025623453456,127025623453467,127025623454567,127025704571234,127025712341245,127025723452345,127025723452347,127025723452357,127025723452457,127025723453457,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127026712562347,127026712562357,127026712562457,127026712563457,127026723452345,127026723452347,127026723452356,127026723452457,127026723452567,127026723453456,127026723462367,127026723462456,127026723463467,127026723464567,127026723472456,127026723562367,127026723563456,127026723563457,127026723563567,127026723673456,127026724562467,127026724564567,127026734563467,127026734564567,127034505672367,127034712374567,127036712373456,127045612341236,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712342357,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712342367,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712352367,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712452467,127056712453456,127056712453467,127056712672345,127056723452345,127056723452347,127056723452356,127056723452457,127056723452567,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414562367,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123434674567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734563467,127124512562345,127124512562356,127124512562456,127124512562467,127124512563456,127124512563467,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124515672347,127124523452345,127124523452456,127124523453456,127124523462346,127124523462456,127124523463456,127124523562356,127124523562456,127124523563456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid33 : Good values33 :=
  branches values31 values32 values33 valid31 valid32 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values34 : L :=
  [123012723573457,123012723673456,123012723673467,123012723673567,124012723474567,124012724674567,125012712452467,125012712453467,125012723452357,125012723452367,125012723453457,125012723453467,125012723454567,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723463467,126012723464567,126012723472456,126012723562367,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,127012712562345,127012712562347,127012712562357,127012712562457,127012712563457,127012723452357,127012723453457,127012723462367,127012723463467,127012723464567,127012723472456,127012723474567,127012723562367,127012723563457,127012723563567,127012723573457,127012723673467,127012723673567,127012724562467,127012724564567,127012724674567,127013623673456,127013723573457,127013723673467,127013723673567,127014723474567,127014724674567,127015612452467,127015612453467,127015623452367,127015623453467,127015623454567,127015723452357,127015723453457,127016712562345,127016712562347,127016712562357,127016712562457,127016712563457,127016723462367,127016723463467,127016723464567,127016723472456,127016723562367,127016723563457,127016723563567,127016724562467,127016724564567,127023423674567,127023723573457,127023723673456,127023723673467,127023723673567,127023723674567,127024723474567,127024723674567,127024724674567,127025612452467,127025612453467,127025612562345,127025623452345,127025623452347,127025623452367,127025623452457,127025623452567,127025623453467,127025623454567,127025712562345,127025723452345,127025723452347,127025723452357,127025723452457,127025723452567,127025723453457,127026712562347,127026712562357,127026712562457,127026712563457,127026723452345,127026723452347,127026723452457,127026723452567,127026723462367,127026723463467,127026723464567,127026723472456,127026723562367,127026723563457,127026723563567,127026723673456,127026724562467,127026724564567,127034723674567,127036723673456,127056712562345,127056723452345,127056723452347,127056723452457,127056723452567,127123623673456,127123723573457,127123723673467,127123723673567,127124512562467,127124512563467,127124523452456,127124523453456,127124523462456,127124523463456,127124523562456,127124523563456,127124524562456,127124534563456,127124723454567,127124723464567,127124723474567,127124723564567,127124724564567,127124724674567,127124734564567,127125623452346,127125623452356,127125623452367,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127125723452357,127125723453457,127126723462367,127126723463467,127126723464567,127126723472456,127126723562367,127126723563457,127126723563567,127126724562467,127126724564567,127234523472567,127234523474567,127234523562356,127234523572357,127234523673456,127234524572567,127234525673457,127234534563456,127234534573457,127234534673467,127234545674567,127234623462456,127234623672367,127234723472457,127234723472467,127234723564567,127234723673456,127234724574567,127234725673457,127234725674567,127234734564567,127234734674567,127234745674567,127235623672367,127235623673456,127235634563456,127235634573457,127235634673467,127235635673567,127235645674567,127235723572567,127235725673457,127236723673456,127236724573456,127236725673456,127236734563467,127236734564567,127236734573457,127236734673467,127236735673567,127236745674567,127245624672467,127245634673467,127245724572567,127245725673457]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid34 : Good values34 :=
  leaves values34 (.b (.b (.b (.b (.b (.b (.t 1271245245623456) (.b (.t 1271245246701256) (.t 1271245345623456))) (.b (.b (.t 1271245346701256) (.t 1271247456723456)) (.b (.t 1271256126723457) (.t 1271256234501267))))
  (.b (.b (.b (.t 1271256234502567) (.t 1271256234623456)) (.b (.t 1271256234701267) (.t 1271256235623456)))
  (.b (.b (.t 1271256235701267) (.t 1271256245623456)) (.b (.t 1271256245701267) (.t 1271256345623456)))))
  (.b (.b (.b (.t 1271256345701267) (.b (.t 1272345234502567) (.t 1272345234523456))) (.b (.b (.t 1272345234523457) (.t 1272345234623456)) (.b (.t 1272345234623467) (.t 1272345234702567))))
  (.b (.b (.b (.t 1272345234723457) (.t 1272345234723467)) (.b (.t 1272345235623457) (.t 1272345235701257)))
  (.b (.b (.t 1272345235723457) (.t 1272345236701256)) (.b (.t 1272345236723456) (.t 1272345236723457))))))
  (.b (.b (.b (.b (.t 1272345236724567) (.b (.t 1272345245623456) (.t 1272345245624567))) (.b (.b (.t 1272345245702567) (.t 1272345245723457)) (.b (.t 1272345245724567) (.t 1272345246723467))))
  (.b (.b (.b (.t 1272345246724567) (.t 1272345256702567)) (.b (.t 1272345256723457) (.t 1272345256724567)))
  (.b (.b (.t 1272345345623456) (.t 1272345345701257)) (.b (.t 1272345345723457) (.t 1272345346701256)))))
  (.b (.b (.b (.t 1272345346723467) (.b (.t 1272345456701256) (.t 1272345456724567))) (.b (.b (.t 1272346235623456) (.t 1272346235623467)) (.b (.t 1272346236701267) (.t 1272346236724567))))
  (.b (.b (.b (.t 1272346245623467) (.t 1272346346701267)) (.b (.t 1272346456701267) (.t 1272347234724567)))
  (.b (.b (.t 1272347235623457) (.t 1272347235623467)) (.b (.t 1272347236723456) (.t 1272347236723457)))))))
  (.b (.b (.b (.b (.b (.t 1272347236723467) (.b (.t 1272347245601267) (.t 1272347245623467))) (.b (.b (.t 1272347256723457) (.t 1272347456701247)) (.b (.t 1272347456723456) (.t 1272347456723467))))
  (.b (.b (.b (.t 1272347456724567) (.t 1272356235623456)) (.b (.t 1272356235623567) (.t 1272356235723457)))
  (.b (.b (.t 1272356235723567) (.t 1272356236701267)) (.b (.t 1272356236723456) (.t 1272356236724567)))))
  (.b (.b (.b (.t 1272356245623456) (.b (.t 1272356245624567) (.t 1272356245723457))) (.b (.b (.t 1272356245724567) (.t 1272356246723467)) (.b (.t 1272356246724567) (.t 1272356256723567))))
  (.b (.b (.b (.t 1272356256724567) (.t 1272356345623456)) (.b (.t 1272356345701267) (.t 1272356345723457)))
  (.b (.b (.t 1272356346723467) (.t 1272356356701267)) (.b (.t 1272356356723567) (.t 1272356456724567))))))
  (.b (.b (.b (.b (.t 1272357236723457) (.b (.t 1272357236723567) (.t 1272357256723457))) (.b (.b (.t 1272357345701237) (.t 1272367236723467)) (.b (.t 1272367236723567) (.t 1272367245723456))))
  (.b (.b (.b (.t 1272367245723457) (.t 1272367245724567)) (.b (.t 1272367246723467) (.t 1272367246724567)))
  (.b (.b (.t 1272367256723456) (.t 1272367256723567)) (.b (.t 1272367256724567) (.t 1272367345601236)))))
  (.b (.b (.b (.b (.t 1272367345602367) (.t 1272367345723457)) (.b (.t 1272367346701237) (.t 1272367346723456)))
  (.b (.b (.t 1272367346723467) (.t 1272367356701237)) (.b (.t 1272367356723567) (.t 1272367456702347))))
  (.b (.b (.b (.t 1272367456723456) (.t 1272367456724567)) (.b (.t 1272456246701267) (.t 1272456246723467)))
  (.b (.b (.t 1272456346723467) (.t 1272456456701267)) (.b (.t 1272457256723457) (.t 1272467456701247)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values35 : L :=
  [123012734563467,123012734573567,123013404673456,123013503450567,123013703474567,123013703673456,123013704573567,123013734563467,123013734573567,123014501450567,123014501454567,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014734564567,123014734674567,123015601564567,124012734674567,124013704573567,124013712343467,124014501450567,124014501454567,124014502340567,124014502344567,124014504560567,124014504561234,124014504571234,124014504670567,124014505671234,124014604671234,124014712344567,124015601561234,124015601564567,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125014505671234,125014512344567,125015601561234,125015602344567,125015602451234,126012734563467,126013404673456,126013712343467,126014505673456,126014512343456,126014604671234,126014734564567,126015602344567,126015602451234,127012734573567,127012734674567,127013703474567,127013703673456,127014505671234,127014505673467,127014512343457,127014712344567,127016734563467,127023634564567,127023734563467,127023734564567,127023734573567,127024734674567,127026734563467,127026734564567,127036734564567,127123434674567,127123734563467,127123734573567,127123734674567,127126734563467,127134734674567,127234525673457,127234534673467,127234545674567,127234634673467,127234725673457,127234734674567,127234745674567,127235634573457,127235634673467,127235645674567,127235725673457,127235734573457,127236734564567,127236734573457,127236745674567,127245634673467,127245645674567,127245725673457,127246745674567,127345634673467,127345645674567,127345734573567,127346745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604671235,134015604671245,134015604671345,134015604672345,134015613474567,134016704673456,134016705673456,134016713474567,134016734564567,134023604673456,134034704574567,134036704563456,134036704573456,134045604561234,134045604671234,134045605671235,134045605671245,134045605671345,134045605672345,134045612341234,134045612344567,134045704571234,134045705671234,134045712341234,134045712344567,134046704671234,134046705671235,134046705671245,134046705671345,134046705672345,134046712341234,134046712341456,134046712344567,134046712363456,134046713673456,134056712351235,134056712451245,134056713451345,134056713474567,134056713673456,134056723452345,134123512354567,134124512454567,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135613564567,134135614564567,134135634564567,134136734564567,134234523454567,134345634674567,134345734674567,134346734674567,134346735674567,134346745674567,135013503450567,135013605673456,135013705673456,135016705673456,135023503450567,135034505671235,135036705673456,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612343467,137015612353467,137015612453467,137015613453467,137015623453467,137016734564567,137023404573567,137023703474567,137023703673456,137023734563467,137023734573567,137024612343467,137034712374567,137036712373456,137036734564567,137045712343567,137056712343467,137056712353467,137056712453467,137056713453467,137056723453467,137123412453467,137123412563467,137123414563467,137123424563467,137123634563467,137123712373456,137123712373457,137123712373467,137123712373567,137123712374567,137123734573567,137126734563467,137136734563467,137136734564567,137236734563467,145014504561234,145014504571234,145014705671234,145015601561234,145015605671234,145015605671235,145015605671245,145015605671345,145015605672345,145015612341245,145015712341245,145016705671234,145016705671236,145016705671246,145016705671346,145016705672346,145016712341245,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,145023412454567,145023505671234,145023605673456,145023612343456,145023705673467,145023712343457,145024504561234,145024504571234,145024512344567,145024705671234,145034505671234,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705671245,145056705671345,145056705672345,145056712341245,145056712341256,145056712341267,145056712341456,145056712341467,145056712342345,145056712342456,145056712342467,145056712351235,145056712363456,145056712373467,145056712451245,145056713451345,145056723452345,145123412344567,145123412363456,145123412373457,145123412451567,145123412454567,146014604671234,146024604671234,146046712341246,147014712344567,147015612344567,147015612354567,147015612454567,147015613454567,147015623454567,147016712341245,147016712341246,147016712341256,147016712341456,147016712342456,147016712344567,147016712364567,147016712464567,147016713464567,147016723464567,147023634564567,147023734674567,147024712344567,147056712344567,147056712354567,147056712454567,147056713454567,147056723454567,147123412344567,147123412451245,147123412454567,147123412471247,147123412561256,147123412564567,147123412671267,147123412674567,147123414561456,147123414564567,147123414671467,147123414674567,147123424562456,147123424564567,147123424672467,147123424674567,147123634564567,147123712374567,147123734674567,147124712474567,147134713474567,147234723474567,156015605671234,156015605671235,156015605671245,156015605671345,156015605672345,156015612341245,156015612344567,156016701671234,156016701671235,156016701671245,156016701671345,156016701672345,156016712341256,156016712342356,156016712343456,156016712351256,156016712351345,156016712352356,156016712353456,156016712361345,156016712451256,156016712452356,156016712453456,156016712562345,156016713451356,156016713453456,156016723452356,156016723453456,156023402564567,156023412564567,156024502561234,156024512341256]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid35 : Good values35 :=
  leaves values35 (.b (.b (.b (.b (.b (.b (.t 1272567345723457) (.b (.t 1273456346701237) (.t 1273456346701267))) (.b (.b (.t 1273456456702367) (.t 1273457345723567)) (.b (.t 1273457356701237) (.t 1273467346723456))))
  (.b (.b (.b (.t 1273467456701247) (.t 1273467456712347)) (.b (.t 1274567456723456) (.t 1274567456723467)))
  (.b (.b (.t 1340145123404567) (.t 1340145456701345)) (.b (.t 1340156046712345) (.t 1340367345604567)))))
  (.b (.b (.b (.t 1340456056712345) (.b (.t 1340456123404567) (.t 1340457123404567))) (.b (.b (.t 1340457456701347) (.t 1340467056712345)) (.b (.t 1340467123401456) (.t 1340467123404567))))
  (.b (.b (.b (.t 1340467345601236) (.t 1340467345601367)) (.b (.t 1340567123412345) (.t 1340567123512345)))
  (.b (.b (.t 1340567124512345) (.t 1340567134512345)) (.b (.t 1340567234512345) (.t 1340567345601367))))))
  (.b (.b (.b (.b (.t 1341234123404567) (.b (.t 1341234456712345) (.t 1341235456712345))) (.b (.b (.t 1341245456712345) (.t 1341345456712345)) (.b (.t 1341347456701457) (.t 1341347456701567))))
  (.b (.b (.b (.t 1341347456713457) (.t 1341347456713567)) (.b (.t 1341356456713456) (.t 1342345456712345)))
  (.b (.b (.t 1343456456701367) (.t 1343467456734567)) (.b (.t 1350345056701235) (.t 1350567345601367)))))
  (.b (.b (.b (.t 1370156346712345) (.b (.t 1370347456701237) (.t 1370367345601237))) (.b (.b (.t 1370457356701234) (.t 1370567346712345)) (.b (.t 1371234346701246) (.t 1371234346712456))))
  (.b (.b (.b (.t 1371237123734567) (.t 1373456346701237)) (.b (.t 1373456346712367) (.t 1373456456701367)))
  (.b (.b (.t 1373457356701237) (.t 1450145056701234)) (.b (.t 1450145456701234) (.t 1450156056712345)))))))
  (.b (.b (.b (.b (.b (.t 1450167056712346) (.b (.t 1450234056701245) (.t 1450234456701245))) (.b (.b (.t 1450456056701234) (.t 1450456123401245)) (.b (.t 1450457123401245) (.t 1450467056701234))))
  (.b (.b (.b (.t 1450567056712345) (.t 1450567123401234)) (.b (.t 1450567123401245) (.t 1450567123401247)))
  (.b (.b (.t 1450567123402345) (.t 1450567123412345)) (.b (.t 1450567123412456) (.t 1450567123412467)))))
  (.b (.b (.b (.t 1450567123512345) (.b (.t 1450567124512345) (.t 1450567134512345))) (.b (.b (.t 1450567234512345) (.t 1450567345601236)) (.b (.t 1450567346701237) (.t 1451234124501567))))
  (.b (.b (.b (.t 1451234345601236) (.t 1451234345701237)) (.b (.t 1451234456701234) (.t 1451234456701245)))
  (.b (.b (.t 1460467123401246) (.t 1470156456712345)) (.b (.t 1470167123412456) (.t 1470167456712346))))))
  (.b (.b (.b (.b (.t 1470567456712345) (.b (.t 1471234124512456) (.t 1471234124612456))) (.b (.b (.t 1471234124612467) (.t 1471234124712467)) (.b (.t 1471234125612456) (.t 1471234126712467))))
  (.b (.b (.b (.t 1471234145612456) (.t 1471234146712467)) (.b (.t 1471234245612456) (.t 1471234246712467)))
  (.b (.b (.t 1471234456701247) (.t 1471234456712347)) (.b (.t 1471234456712456) (.t 1471234456712467)))))
  (.b (.b (.b (.b (.t 1471237456712347) (.t 1471247456712347)) (.b (.t 1471347456712347) (.t 1472347456712347)))
  (.b (.b (.t 1473456456701236) (.t 1473467456701237)) (.b (.t 1560156056712345) (.t 1560156123401245))))
  (.b (.b (.b (.t 1560156456701234) (.t 1560167016712345)) (.b (.t 1560167125612345) (.t 1560167134512356)))
  (.b (.b (.t 1560167235612345) (.t 1560167345612345)) (.b (.t 1560234456701256) (.t 1560245123401256)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values36 : L :=
  [123012723573457,123012723673456,123012723673467,123012723673567,123012734563467,123012734573567,123013404673456,123013503450567,123013703474567,123013703673456,123013704573567,123013734563467,123013734573567,123014501450567,123014501454567,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014734564567,123014734674567,123015601564567,124012723474567,124012724674567,124012734674567,124013704573567,124013712343467,124014501450567,124014501454567,124014502340567,124014502344567,124014504560567,124014504561234,124014504571234,124014504670567,124014505671234,124014604671234,124014712344567,124015601561234,124015601564567,125012712452467,125012712453467,125012723452357,125012723452367,125012723453457,125012723453467,125012723454567,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125014505671234,125014512344567,125015601561234,125015602344567,125015602451234,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723463467,126012723464567,126012723472456,126012723562367,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,126012734563467,126013404673456,126013712343467,126014505673456,126014512343456,126014604671234,126014734564567,126015602344567,126015602451234,127012712562345,127012712562347,127012712562357,127012712562457,127012712563457,127012723452357,127012723453457,127012723462367,127012723463467,127012723464567,127012723472456,127012723474567,127012723562367,127012723563457,127012723563567,127012723573457,127012723673467,127012723673567,127012724562467,127012724564567,127012724674567,127012734573567,127012734674567,127013623673456,127013703474567,127013703673456,127013723573457,127013723673467,127013723673567,127014505671234,127014505673467,127014512343457,127014712344567,127014723474567,127014724674567,127015612452467,127015612453467,127015623452367,127015623453467,127015623454567,127015723452357,127015723453457,127016712562345,127016712562347,127016712562357,127016712562457,127016712563457,127016723462367,127016723463467,127016723464567,127016723472456,127016723562367,127016723563457,127016723563567,127016724562467,127016724564567,127016734563467,127023423674567,127023634564567,127023723573457,127023723673456,127023723673467,127023723673567,127023723674567,127023734563467,127023734564567,127023734573567,127024723474567,127024723674567,127024724674567,127024734674567,127025612452467,127025612453467,127025612562345,127025623452345,127025623452347,127025623452367,127025623452457,127025623452567,127025623453467,127025623454567,127025712562345,127025723452345,127025723452347,127025723452357,127025723452457,127025723452567,127025723453457,127026712562347,127026712562357,127026712562457,127026712563457,127026723452345,127026723452347,127026723452457,127026723452567,127026723462367,127026723463467,127026723464567,127026723472456,127026723562367,127026723563457,127026723563567,127026723673456,127026724562467,127026724564567,127026734563467,127026734564567,127034723674567,127036723673456,127036734564567,127056712562345,127056723452345,127056723452347,127056723452457,127056723452567,127123434674567,127123623673456,127123723573457,127123723673467,127123723673567,127123734563467,127123734573567,127123734674567,127124512562467,127124512563467,127124523452456,127124523453456,127124523462456,127124523463456,127124523562456,127124523563456,127124524562456,127124534563456,127124723454567,127124723464567,127124723474567,127124723564567,127124724564567,127124724674567,127124734564567,127125623452346,127125623452356,127125623452367,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127125723452357,127125723453457,127126723462367,127126723463467,127126723464567,127126723472456,127126723562367,127126723563457,127126723563567,127126724562467,127126724564567,127126734563467,127134734674567,127234523472567,127234523474567,127234523562356,127234523572357,127234523673456,127234524572567,127234534563456,127234534573457,127234623462456,127234623672367,127234634673467,127234723472457,127234723472467,127234723564567,127234723673456,127234724574567,127234725674567,127234734564567,127235623672367,127235623673456,127235634563456,127235635673567,127235723572567,127235734573457,127236723673456,127236724573456,127236725673456,127236734563467,127236734673467,127236735673567,127245624672467,127245645674567,127245724572567,127246745674567,127345634673467,127345645674567,127345734573567,127346745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604671235,134015604671245,134015604671345,134015604672345,134015613474567,134016704673456,134016705673456,134016713474567,134016734564567,134023604673456,134034704574567,134036704563456,134036704573456,134045604561234,134045604671234,134045605671235,134045605671245,134045605671345,134045605672345,134045612341234,134045612344567,134045704571234,134045705671234,134045712341234,134045712344567,134046704671234,134046705671235,134046705671245,134046705671345,134046705672345,134046712341234,134046712341456,134046712344567,134046712363456,134046713673456,134056712351235,134056712451245,134056713451345,134056713474567,134056713673456,134056723452345,134123512354567,134124512454567,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135613564567,134135614564567,134135634564567,134136734564567,134234523454567,134345634674567,134345734674567,134346734674567,134346735674567,134346745674567,135013503450567,135013605673456,135013705673456,135016705673456,135023503450567,135034505671235,135036705673456,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612343467,137015612353467,137015612453467,137015613453467,137015623453467,137016734564567,137023404573567,137023703474567,137023703673456,137023734563467,137023734573567,137024612343467,137034712374567,137036712373456,137036734564567,137045712343567,137056712343467,137056712353467,137056712453467,137056713453467,137056723453467,137123412453467,137123412563467,137123414563467,137123424563467,137123634563467,137123712373456,137123712373457,137123712373467,137123712373567,137123712374567,137123734573567,137126734563467,137136734563467,137136734564567,137236734563467,145014504561234,145014504571234,145014705671234,145015601561234,145015605671234,145015605671235,145015605671245,145015605671345,145015605672345,145015612341245,145015712341245,145016705671234,145016705671236,145016705671246,145016705671346,145016705672346,145016712341245,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,145023412454567,145023505671234,145023605673456,145023612343456,145023705673467,145023712343457,145024504561234,145024504571234,145024512344567,145024705671234,145034505671234,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705671245,145056705671345,145056705672345,145056712341245,145056712341256,145056712341267,145056712341456,145056712341467,145056712342345,145056712342456,145056712342467,145056712351235,145056712363456,145056712373467,145056712451245,145056713451345,145056723452345,145123412344567,145123412363456,145123412373457,145123412451567,145123412454567,146014604671234,146024604671234,146046712341246,147014712344567,147015612344567,147015612354567,147015612454567,147015613454567,147015623454567,147016712341245,147016712341246,147016712341256,147016712341456,147016712342456,147016712344567,147016712364567,147016712464567,147016713464567,147016723464567,147023634564567,147023734674567,147024712344567,147056712344567,147056712354567,147056712454567,147056713454567,147056723454567,147123412344567,147123412451245,147123412454567,147123412471247,147123412561256,147123412564567,147123412671267,147123412674567,147123414561456,147123414564567,147123414671467,147123414674567,147123424562456,147123424564567,147123424672467,147123424674567,147123634564567,147123712374567,147123734674567,147124712474567,147134713474567,147234723474567,156015605671234,156015605671235,156015605671245,156015605671345,156015605672345,156015612341245,156015612344567,156016701671234,156016701671235,156016701671245,156016701671345,156016701672345,156016712341256,156016712342356,156016712343456,156016712351256,156016712351345,156016712352356,156016712353456,156016712361345,156016712451256,156016712452356,156016712453456,156016712562345,156016713451356,156016713453456,156016723452356,156016723453456,156023402564567,156023412564567,156024502561234,156024512341256]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid36 : Good values36 :=
  branches values34 values35 values36 valid34 valid35 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values37 : L :=
  [123012703474567,123012703673456,123012704562367,123012704572357,123012704672367,123012705672367,123012723573457,123012723673456,123012723673467,123012723673567,123012734563467,123012734573567,123013404673456,123013503450567,123013703474567,123013703673456,123013704573567,123013734563467,123013734573567,123014501450567,123014501454567,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014734564567,123014734674567,123015601564567,124012704562367,124012704572357,124012704672367,124012705671234,124012705672347,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,124012723474567,124012724674567,124012734674567,124013704573567,124013712343467,124014501450567,124014501454567,124014502340567,124014502344567,124014504560567,124014504561234,124014504571234,124014504670567,124014505671234,124014604671234,124014712344567,124015601561234,124015601564567,125012702451234,125012704571234,125012705671234,125012705672347,125012705672367,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723453457,125012723453467,125012723454567,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125014505671234,125014512344567,125015601561234,125015602344567,125015602451234,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723463467,126012723464567,126012723472456,126012723562367,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,126012734563467,126013404673456,126013712343467,126014505673456,126014512343456,126014604671234,126014734564567,126015602344567,126015602451234,127012702373456,127012702374567,127012702451234,127012702461234,127012702474567,127012702561234,127012702572345,127012702672345,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567,127012723452357,127012723453457,127012723462367,127012723463467,127012723472457,127012723472467,127012723562367,127012723563567,127012723572567,127012724562467,127012724564567,127012724572567,127013404562367,127013404572357,127013404672367,127013505672367,127013623673456,127013723573457,127013723673467,127013723673567,127014505672347,127014505672467,127014512342357,127014512342567,127014612342367,127014723474567,127014724674567,127015612343467,127015612344567,127015612352367,127015612353467,127015612353567,127015612354567,127015612452467,127015612453467,127015613452367,127015623453467,127015623454567,127015702451234,127015704571234,127015712341245,127015712353457,127015712452347,127015723452357,127015723453457,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712341245,127016712342456,127016712363456,127016712363467,127016712363567,127016712364567,127016712462347,127016712562345,127016712562357,127016712562457,127016713563457,127016714562347,127016723462367,127016723463467,127016723464567,127016723562367,127016723563567,127016724562467,127016724564567,127016734563467,127023402674567,127023404561236,127023404571236,127023404572356,127023404572567,127023404573567,127023404671236,127023405671236,127023412364567,127023412674567,127023602673456,127023612673456,127023634564567,127023703474567,127023703673456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023725673457,127023734563467,127023734564567,127024502571234,127024505671234,127024505672346,127024512341245,127024512341256,127024512341257,127024512342345,127024602671234,127024612341246,127024612341267,127024612342346,127024612343467,127024712341245,127024712341246,127024712341256,127024712342456,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,127025723452567,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127026723452356,127026723453456,127026723462456,127026723563456,127034505672367,127034712374567,127034723674567,127036712373456,127036723673456,127036734564567,127045612341236,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712342357,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712342367,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712352367,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712452467,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414562367,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123623673456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123723573457,127123723673467,127123723673567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124515672347,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723474567,127124723564567,127124724564567,127124724674567,127124734564567,127125623452346,127125623452356,127125623452367,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127125723452357,127125723453457,127126723462367,127126723463467,127126723464567,127126723472456,127126723562367,127126723563457,127126723563567,127126724562467,127126724564567,127126734563467,127134734674567,127234523472567,127234523474567,127234523562356,127234523572357,127234523673456,127234524572567,127234534563456,127234534573457,127234623462456,127234623672367,127234634673467,127234723472457,127234723472467,127234723564567,127234723673456,127234724574567,127234725674567,127234734564567,127235623672367,127235623673456,127235634563456,127235635673567,127235723572567,127235734573457,127236723673456,127236724573456,127236725673456,127236734563467,127236734673467,127236735673567,127245624672467,127245645674567,127245724572567,127246745674567,127345634673467,127345645674567,127345734573567,127346745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604671235,134015604671245,134015604671345,134015604672345,134015613474567,134016704673456,134016705673456,134016713474567,134016734564567,134023604673456,134034704574567,134036704563456,134036704573456,134045604561234,134045604671234,134045605671235,134045605671245,134045605671345,134045605672345,134045612341234,134045612344567,134045704571234,134045705671234,134045712341234,134045712344567,134046704671234,134046705671235,134046705671245,134046705671345,134046705672345,134046712341234,134046712341456,134046712344567,134046712363456,134046713673456,134056712351235,134056712451245,134056713451345,134056713474567,134056713673456,134056723452345,134123512354567,134124512454567,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135613564567,134135614564567,134135634564567,134136734564567,134234523454567,134345634674567,134345734674567,134346734674567,134346735674567,134346745674567,135013503450567,135013605673456,135013705673456,135016705673456,135023503450567,135034505671235,135036705673456,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612343467,137015612353467,137015612453467,137015613453467,137015623453467,137016734564567,137023404573567,137023703474567,137023703673456,137023734563467,137023734573567,137024612343467,137034712374567,137036712373456,137036734564567,137045712343567,137056712343467,137056712353467,137056712453467,137056713453467,137056723453467,137123412453467,137123412563467,137123414563467,137123424563467,137123634563467,137123712373456,137123712373457,137123712373467,137123712373567,137123712374567,137123734573567,137126734563467,137136734563467,137136734564567,137236734563467,145014504561234,145014504571234,145014705671234,145015601561234,145015605671234,145015605671235,145015605671245,145015605671345,145015605672345,145015612341245,145015712341245,145016705671234,145016705671236,145016705671246,145016705671346,145016705672346,145016712341245,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,145023412454567,145023505671234,145023605673456,145023612343456,145023705673467,145023712343457,145024504561234,145024504571234,145024512344567,145024705671234,145034505671234,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705671245,145056705671345,145056705672345,145056712341245,145056712341256,145056712341267,145056712341456,145056712341467,145056712342345,145056712342456,145056712342467,145056712351235,145056712363456,145056712373467,145056712451245,145056713451345,145056723452345,145123412344567,145123412363456,145123412373457,145123412451567,145123412454567,146014604671234,146024604671234,146046712341246,147014712344567,147015612344567,147015612354567,147015612454567,147015613454567,147015623454567,147016712341245,147016712341246,147016712341256,147016712341456,147016712342456,147016712344567,147016712364567,147016712464567,147016713464567,147016723464567,147023634564567,147023734674567,147024712344567,147056712344567,147056712354567,147056712454567,147056713454567,147056723454567,147123412344567,147123412451245,147123412454567,147123412471247,147123412561256,147123412564567,147123412671267,147123412674567,147123414561456,147123414564567,147123414671467,147123414674567,147123424562456,147123424564567,147123424672467,147123424674567,147123634564567,147123712374567,147123734674567,147124712474567,147134713474567,147234723474567,156015605671234,156015605671235,156015605671245,156015605671345,156015605672345,156015612341245,156015612344567,156016701671234,156016701671235,156016701671245,156016701671345,156016701672345,156016712341256,156016712342356,156016712343456,156016712351256,156016712351345,156016712352356,156016712353456,156016712361345,156016712451256,156016712452356,156016712453456,156016712562345,156016713451356,156016713453456,156016723452356,156016723453456,156023402564567,156023412564567,156024502561234,156024512341256]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid37 : Good values37 :=
  branches values33 values36 values37 valid33 valid36 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values38 : L :=
  [123015604561235,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612453467,123015623453467,123015704571235,123015712353457,123016701673456,123016701674567,123016704561236,123016704571356,123016704671236,123016705671236,124015604561235,124015604671235,124015604671245,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015623454567,124015701571234,124015704571235,124015712342345,124016701671234,124016701674567,124016704561236,124016704571356,124016704671236,124016705671234,124016705671236,124016705672346,124016712342346,124016712342456,124016712344567,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016712342345,125016712342356,125016712343456,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126016701672345,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,127015612343467,127015612344567,127015612353467,127015612353567,127015612354567,127015612453467,127015623453467,127015623454567,127015702451234,127015704571234,127015712341245,127015712353457,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712341245,127016712342456,134015604561235,134015604671235,134015604671245,134015604672345,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,135015605671235,135016705671236,136015612353456,136016701673456,137015612343467,137015612353467,137015612353567,137015612453467,137015623453467,137015712353457,145015605671234,145015605671235,145015605672345,145015612342345,145015701571234,145015712342345,145016705671234,145016705671236,145016705672346,145016712341245,145016712341256,146016701671234,146016712341246,146016712342346,147015612344567,147015612354567,147015623454567,147016712341245,147016712341246,147016712341256,147016712342456,147016712344567,156015604561234,156015605671234,156015605672345,156015612341245,156015612344567,156016701671234,156016701672345,156016712341245,156016712341256,156016712342345,156016712342356,156016712343456,156023404561235,156023404671235,156023404671245,156023404672345,156023405671235,156023712343467,156023712353456,156023712353467,156023712353567,156023712453467,156023723453467,156024505671234,156024505672345,156024512342345,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156034505671235,156036712353456,156045612341235,156045612341256,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451256,156123412452345,156123412474567,156123412564567,156123512363456,156123512373467,156123512373567,156123512474567,156123523673456,156123712453467,156123723453467,156124723454567,157015704571234,157023404571235,157023712353457,157024502571234,157024512341257,157024512342345,157025704571234,157025712341245,157045712341235,157045712341257,157056712341235,157056712351235,157056712351245,157056712351345,157056712352345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423454567,157123423474567,157123423673456,157123425672567,157123512363456,157123512373456,157123512373457,157123512373567,157123512374567,157123512474567,157123512672356,157123512673456,157123515671567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453567,157123712454567,157123713453567,157123723453456,157123723453567,157123723454567,157124512474567,157124512562345,157124512572345,157124512672345,157124512672356,157124512673456,157124515671567,157124515672345,157124523452567,157124523474567,157124523673456,157124723454567,157125612562345,157125712572345,157126712672345,157126713452356,157126723452356,157126723453456,157134513474567,157134513673456,157134515671567,157234523474567,157234523673456,157234525672567,167016704671234,167016705671235,167016705671245,167016705671345,167016712363456,167016712562345,167023402674567,167023404561236,167023404571235,167023404571236,167023404571256,167023404572356,167023404671236,167023405671236,167023412674567,167023602673456,167023612673456,167023712353457,167023712363457,167023712563457,167023713563457,167023723563457,167024505671234,167024505672346,167024512341245,167024512341256,167024602671234,167024612341246,167024612341267,167024612342346,167024712341245,167024712341246,167024712341256,167024712342456,167024712344567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612672345,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167034505671236,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341267,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712351256,167056712352345,167056712352356,167056712353456,167056712451256,167056712452346,167056712452356,167056712453456,167056712562345,167056712672345,167056713451356,167056713453456,167056723452356,167056723453456,167123412354567,167123412361236,167123412364567,167123412451245,167123412451267,167123412452346,167123412452467,167123412461246,167123412461456,167123412462467,167123412474567,167123412562345,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123413561356,167123413564567,167123414561467,167123414562346,167123423462456,167123423562356,167123423564567,167123424562467,167123512351245,167123512351256,167123512351345,167123512351356,167123512352345,167123512352356,167123512361236,167123512361256,167123512361356,167123512362356]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid38 : Good values38 :=
  leaves values38 (.b (.b (.b (.b (.b (.b (.t 1560456123401256) (.b (.t 1560456123501234) (.t 1560467123501234))) (.b (.b (.t 1560467124501234) (.t 1560467234501234)) (.b (.t 1560567123401245) (.t 1560567123401256))))
  (.b (.b (.b (.t 1560567123501235) (.t 1560567123501245)) (.b (.t 1560567123502345) (.t 1560567234501245)))
  (.b (.b (.t 1560567234501256) (.t 1561234124501256)) (.b (.t 1561234234501245) (.t 1561234346701237)))))
  (.b (.b (.b (.t 1561234456701247) (.b (.t 1561234456701256) (.t 1561235345601236))) (.b (.b (.t 1561235345602367) (.t 1561235346701237)) (.b (.t 1561235356701237) (.t 1561235456701247))))
  (.b (.b (.b (.t 1561245346701237) (.t 1562345346701237)) (.b (.t 1562345456701247) (.t 1570157123401245)))
  (.b (.b (.t 1570245123401257) (.t 1570457123401257)) (.b (.t 1570457123501234) (.t 1570567123512345))))))
  (.b (.b (.b (.b (.t 1571234124501257) (.b (.t 1571234125612567) (.t 1571234125712567))) (.b (.b (.t 1571234126712567) (.t 1571234156712567)) (.b (.t 1571234234501245) (.t 1571234256712567))))
  (.b (.b (.b (.t 1571234345612367) (.t 1571234456712347)) (.b (.t 1571235345612367) (.t 1571235345701237)))
  (.b (.b (.t 1571235456712347) (.t 1571237356712345)) (.b (.t 1571245234512567) (.t 1571245345612367)))))
  (.b (.b (.b (.t 1571245456712347) (.b (.t 1571256234512567) (.t 1571257234512567))) (.b (.b (.t 1571267234512567) (.t 1571267235612345)) (.b (.t 1571347456712345) (.t 1571367345612345))))
  (.b (.b (.b (.t 1571567156712345) (.t 1571567234512567)) (.b (.t 1572345256712567) (.t 1572345345612367)))
  (.b (.b (.t 1572345456712347) (.t 1670167056712345)) (.b (.t 1670167123401246) (.t 1670167123401256)))))))
  (.b (.b (.b (.b (.b (.t 1670167234501256) (.b (.t 1670167345601236) (.t 1670167456701234))) (.b (.b (.t 1670234045712356) (.t 1670234456701267)) (.b (.t 1670236345601267) (.t 1670237345712356))))
  (.b (.b (.b (.t 1670246123401267) (.t 1670256123401267)) (.b (.t 1670256234501267) (.t 1670456123601234)))
  (.b (.b (.t 1670457123412356) (.t 1670457135601234)) (.b (.t 1670467123401267) (.t 1670467123601234)))))
  (.b (.b (.b (.t 1670567123401245) (.b (.t 1670567123401267) (.t 1670567123412356))) (.b (.b (.t 1670567123512356) (.t 1670567123601235)) (.b (.t 1670567123601245) (.t 1670567123602345))))
  (.b (.b (.b (.t 1670567124512356) (.t 1670567135612345)) (.b (.t 1670567234501267) (.t 1670567234512356)))
  (.b (.b (.t 1670567234601245) (.t 1670567345612345)) (.b (.t 1671234123512356) (.t 1671234123612356))))))
  (.b (.b (.b (.b (.t 1671234124501245) (.b (.t 1671234124501247) (.t 1671234124501256))) (.b (.b (.t 1671234124512467) (.t 1671234124601246)) (.b (.t 1671234124601247) (.t 1671234124601267))))
  (.b (.b (.b (.t 1671234124612456) (.t 1671234124612467)) (.b (.t 1671234125601245) (.t 1671234125601247)))
  (.b (.b (.t 1671234125601256) (.t 1671234125601267)) (.b (.t 1671234125612356) (.t 1671234125612467)))))
  (.b (.b (.b (.b (.t 1671234135612356) (.t 1671234146712456)) (.b (.t 1671234234501256) (.t 1671234234601246)))
  (.b (.b (.t 1671234234612456) (.t 1671234235601256)) (.b (.t 1671234235612356) (.t 1671234245601247))))
  (.b (.b (.b (.t 1671234245612467) (.t 1671234345601256)) (.b (.t 1671234456701247) (.t 1671234456701267)))
  (.b (.b (.t 1671234456712356) (.t 1671235123512345)) (.b (.t 1671235123512356) (.t 1671235123612356)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values39 : L :=
  [123016712363456,123016712363467,123016712363567,123016713563457,123016734563467,123023404573567,124016712364567,124016723464567,124023402450567,124023402454567,124023404560567,124023404670567,124023405671245,124023412344567,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712562345,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723452356,126016723453456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023405671235,126023405671236,127016712363456,127016712363467,127016712363567,127016712364567,127016712562345,127016713563457,127016723464567,127016734563467,127023402674567,127023404561236,127023404571236,127023404572356,127023404573567,127023404671236,127023405671236,136016712363456,137016712363467,137016712363567,137016713563457,137016734563467,137023404573567,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,147016712364567,147016723464567,156016712353456,156016712452345,156016712452356,156016712452456,156016712453456,156016712562345,156016723452356,156016723453456,156023402564567,156023404561235,156023404671235,156023404672345,156023405671235,157023404571235,167016712363456,167016712562345,167023402674567,167023404561236,167023404571235,167023404571236,167023404572356,167023404671236,167023405671236,167023412364567,167023712363456,167023712363467,167023712363567,167023712364567,167023713563457,167023734563467,167024723464567,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025623452356,167025623453456,167026712562345,167034712364567,167036712363456,167123412361236,167123412361456,167123412363456,167123412461456,167123412562345,167123413461456,167123413561356,167123413564567,167123414562346,167123434563456,167123434564567,167123512351245,167123512351256,167123512351356,167123512352345,167123512352356,167123512361236,167123512361256,167123512361356,167123512362356,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512561256,167123512563456,167123512673456,167123523474567,167123523562356,167123523673456,167123612361346,167123612361356,167123612363456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123612562345,167123613463456,167123614563456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712463467,167123712563456,167123712563457,167123712563467,167123712564567,167123714563467,167123723563456,167123723563457,167123723564567,167123724563467,167123734563467,167123734564567,167124512561256,167124512562356,167124512562456,167124512563456,167124512672346,167124523462346,167124523562356,167124534563456,167124612461456,167124612672346,167124623462346,167124712564567,167124723464567,167124723564567,167124734564567,167125612562345,167125612672356,167125612672456,167125613462345,167125614562345,167125623452346,167125623452356,167125623452456,167125623453456,167125623462346,167125623474567,167125623673456,167125634563456,167126712672345,167126712672346,167126712672356,167126712672456,167126714562346,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234023402454567,234023404574567,234023502454567,234023604673456,234023605673456,234023704573567,234023704574567,234023704673456,234023705673456,234024502450567,234024503454567,234024504560567,234024504670567,234024512344567,234024512454567,234024523454567,234024704574567,234025602564567,234025604672345,234025612354567,234025612564567,234026702674567,234026704572356,234026704673456,234026705673456,234026712364567,234026712674567,234034704574567,234036704563456,234036704573456,234036734564567,234045605671235,234045605671245,234045612361267,234045712351567,234045712361267,234045712373567,234045712672356,234045723474567,234046705671235,234046705671245,234046712361267,234046712562345,234046723673456,234056705671235,234056712354567,234056712361267,234056712451245,234056723673456,234123412454567,234123512564567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid39 : Good values39 :=
  leaves values39 (.b (.b (.b (.b (.b (.b (.t 1671235124512356) (.b (.t 1671235125612356) (.t 1671235135612356))) (.b (.b (.t 1671235234512356) (.t 1671235235612356)) (.b (.t 1671235345601256) (.t 1671236123612345))))
  (.b (.b (.b (.t 1671236123613456) (.t 1671236124512356)) (.b (.t 1671236145612346) (.t 1671236234512356)))
  (.b (.b (.t 1671236345601236) (.t 1671236345601267)) (.b (.t 1671236345602367) (.t 1671236345612346)))))
  (.b (.b (.b (.t 1671236345612356) (.b (.t 1671236345612367) (.t 1671236345612456))) (.b (.b (.t 1671236346701237) (.t 1671236356701237)) (.b (.t 1671236456701247) (.t 1671236456702347))))
  (.b (.b (.b (.t 1671237345612356) (.t 1671237345612367)) (.b (.t 1671237345712356) (.t 1671237346712456)))
  (.b (.b (.t 1671237456712356) (.t 1671245125612356)) (.b (.t 1671245135612356) (.t 1671245234501256))))))
  (.b (.b (.b (.b (.t 1671245235601256) (.b (.t 1671245235612356) (.t 1671245245601256))) (.b (.b (.t 1671245345601256) (.t 1671246145612346)) (.b (.t 1671247456712356) (.t 1671256126723456))))
  (.b (.b (.b (.t 1671256234501256) (.t 1671256234501267)) (.b (.t 1671256234512346) (.t 1671256234512356)))
  (.b (.b (.t 1671256234512456) (.t 1671267126723456)) (.b (.t 1671267234612456) (.t 1671267345612356)))))
  (.b (.b (.b (.t 1671267345612367) (.b (.t 1671346145612346) (.t 1671356135612345))) (.b (.b (.t 1671356234512356) (.t 1671356345612367)) (.b (.t 1671356345701237) (.t 1671356456712347))))
  (.b (.b (.b (.t 1671367345612367) (.t 1671456234612346)) (.b (.t 1672345235601256) (.t 1672345235612356)))
  (.b (.b (.t 1672345345601256) (.t 1672346234612456)) (.b (.t 1672346456701247) (.t 1672347456712356)))))))
  (.b (.b (.b (.b (.b (.t 1672367345612356) (.b (.t 1672367345612367) (.t 1673456345612345))) (.b (.b (.t 1673456345612356) (.t 1673456346701237)) (.b (.t 1673456456712347) (.t 2340245056701245))))
  (.b (.b (.b (.t 2340245456701245) (.t 2340245456702345)) (.b (.t 2340256123524567) (.t 2340256456701256)))
  (.b (.b (.t 2340257123502456) (.t 2340257123502457)) (.b (.t 2340257123502467) (.t 2340257123502567)))))
  (.b (.b (.b (.t 2340267123502456) (.b (.t 2340267123502457) (.t 2340267123502467))) (.b (.b (.t 2340267123502567) (.t 2340267123602456)) (.b (.t 2340267123602457) (.t 2340267123602467))))
  (.b (.b (.b (.t 2340267123602567) (.t 2340267123624567)) (.b (.t 2340267456701267) (.t 2340367345604567)))
  (.b (.b (.t 2340456056701245) (.t 2340456123501256)) (.b (.t 2340456123502567) (.t 2340456123601267))))))
  (.b (.b (.b (.b (.t 2340457123501257) (.b (.t 2340457123501267) (.t 2340457123512567))) (.b (.b (.t 2340457123601267) (.t 2340457235601267)) (.b (.t 2340457356701237) (.t 2340457456702347))))
  (.b (.b (.b (.t 2340467056701245) (.t 2340467123501256)) (.b (.t 2340467123502567) (.t 2340467123601267)))
  (.b (.b (.t 2340467234501256) (.t 2340467345602367)) (.b (.t 2340567123501256) (.t 2340567123502567)))))
  (.b (.b (.b (.b (.t 2340567123524567) (.t 2340567123601267)) (.b (.t 2340567124501245) (.t 2340567345602367)))
  (.b (.b (.t 2341234456701245) (.t 2341235125602456)) (.b (.t 2341235125602457) (.t 2341235125602467))))
  (.b (.b (.b (.t 2341235125602567) (.t 2341235125624567)) (.b (.t 2341235245602567) (.t 2341235245702567)))
  (.b (.b (.t 2341235246702567) (.t 2341235256702456)) (.b (.t 2341235256702457) (.t 2341235256702467)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values40 : L :=
  [123015604561235,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612453467,123015623453467,123015704571235,123015712353457,123016701673456,123016701674567,123016704561236,123016704571356,123016704671236,123016705671236,123016712363456,123016712363467,123016712363567,123016713563457,123016734563467,123023404573567,124015604561235,124015604671235,124015604671245,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015623454567,124015701571234,124015704571235,124015712342345,124016701671234,124016701674567,124016704561236,124016704571356,124016704671236,124016705671234,124016705671236,124016705672346,124016712342346,124016712342456,124016712344567,124016712364567,124016723464567,124023402450567,124023402454567,124023404560567,124023404670567,124023405671245,124023412344567,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712562345,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126016701672345,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723452356,126016723453456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023405671235,126023405671236,127015612343467,127015612344567,127015612353467,127015612353567,127015612354567,127015612453467,127015623453467,127015623454567,127015702451234,127015704571234,127015712341245,127015712353457,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712341245,127016712342456,127016712363456,127016712363467,127016712363567,127016712364567,127016712562345,127016713563457,127016723464567,127016734563467,127023402674567,127023404561236,127023404571236,127023404572356,127023404573567,127023404671236,127023405671236,134015604561235,134015604671235,134015604671245,134015604672345,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,135015605671235,135016705671236,136015612353456,136016701673456,136016712363456,137015612343467,137015612353467,137015612353567,137015612453467,137015623453467,137015712353457,137016712363467,137016712363567,137016713563457,137016734563467,137023404573567,145015605671234,145015605671235,145015605672345,145015612342345,145015701571234,145015712342345,145016705671234,145016705671236,145016705672346,145016712341245,145016712341256,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,146016701671234,146016712341246,146016712342346,147015612344567,147015612354567,147015623454567,147016712341245,147016712341246,147016712341256,147016712342456,147016712344567,147016712364567,147016723464567,156015604561234,156015605671234,156015605672345,156015612341245,156015612344567,156016701671234,156016701672345,156016712341245,156016712341256,156016712342345,156016712342356,156016712343456,156016712353456,156016712452345,156016712452356,156016712452456,156016712453456,156016712562345,156016723452356,156016723453456,156023402564567,156023404671245,156023712343467,156023712353456,156023712353467,156023712353567,156023712453467,156023723453467,156024505671234,156024505672345,156024512342345,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156034505671235,156036712353456,156045612341235,156045612341256,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451256,156123412452345,156123412474567,156123412564567,156123512363456,156123512373467,156123512373567,156123512474567,156123523673456,156123712453467,156123723453467,156124723454567,157015704571234,157023712353457,157024502571234,157024512341257,157024512342345,157025704571234,157025712341245,157045712341235,157045712341257,157056712341235,157056712351235,157056712351245,157056712351345,157056712352345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423454567,157123423474567,157123423673456,157123425672567,157123512363456,157123512373456,157123512373457,157123512373567,157123512374567,157123512474567,157123512672356,157123512673456,157123515671567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453567,157123712454567,157123713453567,157123723453456,157123723453567,157123723454567,157124512474567,157124512562345,157124512572345,157124512672345,157124512672356,157124512673456,157124515671567,157124515672345,157124523452567,157124523474567,157124523673456,157124723454567,157125612562345,157125712572345,157126712672345,157126713452356,157126723452356,157126723453456,157134513474567,157134513673456,157134515671567,157234523474567,157234523673456,157234525672567,167016704671234,167016705671235,167016705671245,167016705671345,167023404571256,167023412364567,167023412674567,167023602673456,167023612673456,167023712353457,167023712363456,167023712363457,167023712363467,167023712363567,167023712364567,167023712563457,167023723563457,167023734563467,167024505671234,167024505672346,167024512341245,167024512341256,167024602671234,167024612341246,167024612341267,167024612342346,167024712341245,167024712341246,167024712341256,167024712342456,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167034505671236,167034712364567,167036712363456,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341267,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712351256,167056712352345,167056712352356,167056712353456,167056712451256,167056712452346,167056712452356,167056712453456,167056712562345,167056712672345,167056713451356,167056713453456,167056723452356,167056723453456,167123412354567,167123412361456,167123412363456,167123412364567,167123412451245,167123412451267,167123412452346,167123412452467,167123412461246,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123413461456,167123414561467,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512561256,167123512563456,167123512673456,167123523474567,167123523562356,167123523673456,167123612361346,167123612361356,167123612363456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123612562345,167123613463456,167123614563456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712463467,167123712563456,167123712563457,167123712563467,167123712564567,167123714563467,167123723563456,167123723563457,167123723564567,167123724563467,167123734563467,167123734564567,167124512561256,167124512562356,167124512562456,167124512563456,167124512672346,167124523462346,167124523562356,167124534563456,167124612461456,167124612672346,167124623462346,167124712564567,167124723464567,167124723564567,167124734564567,167125612562345,167125612672356,167125612672456,167125613462345,167125614562345,167125623452346,167125623452356,167125623452456,167125623453456,167125623462346,167125623474567,167125623673456,167125634563456,167126712672345,167126712672346,167126712672356,167126712672456,167126714562346,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234023402454567,234023404574567,234023502454567,234023604673456,234023605673456,234023704573567,234023704574567,234023704673456,234023705673456,234024502450567,234024503454567,234024504560567,234024504670567,234024512344567,234024512454567,234024523454567,234024704574567,234025602564567,234025604672345,234025612354567,234025612564567,234026702674567,234026704572356,234026704673456,234026705673456,234026712364567,234026712674567,234034704574567,234036704563456,234036704573456,234036734564567,234045605671235,234045605671245,234045612361267,234045712351567,234045712361267,234045712373567,234045712672356,234045723474567,234046705671235,234046705671245,234046712361267,234046712562345,234046723673456,234056705671235,234056712354567,234056712361267,234056712451245,234056723673456,234123412454567,234123512564567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid40 : Good values40 :=
  branches values38 values39 values40 valid38 valid39 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values41 : L :=
  [123023503450567,123023604673456,123023703474567,123023703673456,124023412454567,124023604673456,124023605673456,124023612343456,124023634564567,124023705673467,124023712343457,124023712343567,125023412454567,125023412564567,125023503450567,125023605673456,125023612343456,125023705673467,125023712343457,125023712343467,125023712343567,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,127023412364567,127023412674567,127023602673456,127023612673456,127023634564567,127023703474567,127023703673456,134023604673456,135023503450567,137023703474567,137023703673456,145023412454567,145023605673456,145023612343456,145023705673467,145023712343457,145023712343567,147023634564567,156023412564567,156023712343467,167023412364567,167023412674567,167023602673456,167023612673456,234023604673456,234023634564567,234023734564567,234024512454567,234024523474567,234024723474567,234025612564567,234025623474567,234026712364567,234026712674567,234026723474567,234026734564567,234036734564567,234045612361267,234045712361267,234045723474567,234046712361267,234056712361267,234056723474567,234123512354567,234123712374567,234124512454567,234135613564567,234136713674567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634674567,234345734674567,234346734674567,234346735674567,234346745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505671235,235036705673456,235056723673456,236024505673456,236024512343456,236024734564567,236026702673456,236045612343456,236045712343456,236056712353456,236056713453456,236056723453456,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,236234734564567,236236723673456,237023703474567,237023703673456,237024505673467,237024512343456,237024512344567,237024612343467,237025612352345,237025612352347,237025612352357,237025612352457,237025612353456,237025612353467,237025612353567,237025612354567,237025712352345,237025712352347,237025712352357,237025712352457,237025712353457,237026712352345,237026712352347,237026712352357,237026712352457,237026712353457,237026712363456,237026712363457,237026712363467,237026712363567,237026712364567,237034712374567,237036712373456,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712352345,237056712352347,237056712352357,237056712352457,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237123412453456,237123412453467,237123412454567,237123412563467,237123423464567,237123423474567,237123423674567,237123424563467,237123424674567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid41 : Good values41 :=
  leaves values41 (.b (.b (.b (.b (.b (.b (.t 2341235456712356) (.b (.t 2341236126702456) (.t 2341236126702457))) (.b (.b (.t 2341236126702467) (.t 2341236126702567)) (.b (.t 2341236126724567) (.t 2341236456701267))))
  (.b (.b (.b (.t 2341236456712356) (.t 2341236456712367)) (.b (.t 2341237456712367) (.t 2341245456701245)))
  (.b (.b (.t 2341256456701256) (.t 2341256456712356)) (.b (.t 2341267456701267) (.t 2341267456712367)))))
  (.b (.b (.b (.t 2341356456712356) (.b (.t 2341367456712367) (.t 2342347456702457))) (.b (.b (.t 2342347456702567) (.t 2342347456723457)) (.b (.t 2342347456723567) (.t 2342356456712356))))
  (.b (.b (.b (.t 2342356456723456) (.t 2342367456712367)) (.b (.t 2343456456702367) (.t 2343467456734567)))
  (.b (.b (.t 2350345056701235) (.t 2350567345602367)) (.b (.t 2360267345601267) (.t 2360456123423456))))))
  (.b (.b (.b (.b (.t 2360457123423456) (.b (.t 2360467123423456) (.t 2360467345601234))) (.b (.b (.t 2360567123423456) (.t 2360567345601245)) (.b (.t 2360567345612345) (.t 2361234234502456))))
  (.b (.b (.b (.t 2361234234502457) (.t 2361234234502467)) (.b (.t 2361234234502567) (.t 2361234234524567)))
  (.b (.b (.t 2361234234602456) (.t 2361234234602457)) (.b (.t 2361234234602467) (.t 2361234234602567)))))
  (.b (.b (.b (.t 2361234234624567) (.b (.t 2361234235602456) (.t 2361234235602457))) (.b (.b (.t 2361234235602467) (.t 2361234235602567)) (.b (.t 2361234235624567) (.t 2361234245602456))))
  (.b (.b (.b (.t 2361234245602457) (.t 2361234245602467)) (.b (.t 2361234245602567) (.t 2361234245624567)))
  (.b (.b (.t 2361234345601245) (.t 2361234456723456)) (.b (.t 2361236345612367) (.t 2361237345612367)))))))
  (.b (.b (.b (.b (.b (.t 2361267345601267) (.b (.t 2361267345612367) (.t 2361367345612367))) (.b (.b (.t 2362367345612367) (.t 2363456456701247)) (.b (.t 2363456456712347) (.t 2370245123423456))))
  (.b (.b (.b (.t 2370245123423457) (.t 2370245123423567)) (.b (.t 2370245123424567) (.t 2370246123423467)))
  (.b (.b (.t 2370256123423467) (.t 2370256123523456)) (.b (.t 2370256123523467) (.t 2370256123523567)))))
  (.b (.b (.b (.t 2370256123524567) (.b (.t 2370257123523457) (.t 2370267123523457))) (.b (.b (.t 2370267123623456) (.t 2370267123623457)) (.b (.t 2370267123623467) (.t 2370267123623567))))
  (.b (.b (.b (.t 2370267123624567) (.t 2370347456701237)) (.b (.t 2370367345601237) (.t 2370457123423456)))
  (.b (.b (.t 2370457123423457) (.t 2370457123423567)) (.b (.t 2370457123424567) (.t 2370467123423467))))))
  (.b (.b (.b (.b (.t 2370567123423467) (.b (.t 2370567123523456) (.t 2370567123523467))) (.b (.b (.t 2370567123523567) (.t 2370567123524567)) (.b (.t 2370567346701245) (.t 2371234124523456))))
  (.b (.b (.b (.t 2371234124523457) (.t 2371234124523467)) (.b (.t 2371234124523567) (.t 2371234124524567)))
  (.b (.b (.t 2371234234602457) (.t 2371234234602467)) (.b (.t 2371234234602567) (.t 2371234234624567)))))
  (.b (.b (.b (.b (.t 2371234234702457) (.t 2371234234702467)) (.b (.t 2371234234702567) (.t 2371234234724567)))
  (.b (.b (.t 2371234236702457) (.t 2371234236702467)) (.b (.t 2371234236702567) (.t 2371234236724567))))
  (.b (.b (.b (.t 2371234245623467) (.t 2371234246702457)) (.b (.t 2371234246702467) (.t 2371234246702567)))
  (.b (.b (.t 2371234246724567) (.t 2371234345701245)) (.b (.t 2371234346701256) (.t 2371234356701245)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values42 : L :=
  [123023734563467,123023734573567,123024612343467,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125024502561234,125024502571234,125024504561234,125024504571234,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023734573567,127023734674567,127024502571234,127024505671234,127024505672346,127024512341245,127024512341256,127024512341257,127024512342345,127024602671234,127024612341246,127024612341267,127024612342346,127024612343467,127024712341245,127024712341246,127024712341256,127024712342456,137023734563467,137023734573567,137024612343467,145024504561234,145024504571234,145024512344567,145024705671234,146024604671234,147023734674567,156023712353456,156023712353467,156023712353567,156023723453467,156024502561234,156024505671234,156024505672345,156024512341256,156024512342345,157023712353457,157024502571234,157024512341257,157024512342345,167023712353457,167023712363456,167023712363457,167023712363467,167023712363567,167023712364567,167023723563457,167023734563467,167024505671234,167024505672346,167024512341245,167024512341256,167024602671234,167024612341246,167024612341267,167024612342346,167024712341245,167024712341246,167024712341256,167024712342456,234024512344567,236023734564567,236024512343456,237023734563467,237023734564567,237023734573567,237024512343456,237024512344567,237024612343467,237024734674567,237025612352345,237025612352347,237025612352357,237025612352457,237025612353456,237025612353467,237025612353567,237025623453467,237025712352345,237025712352347,237025712352357,237025712352457,237025712353457,237026712352345,237026712352347,237026712352357,237026712352457,237026712353457,237026712363456,237026712363457,237026712363467,237026712363567,237026712364567,237026723563457,237026734563467,237026734564567,237036734564567,237056712352345,237056712352347,237056712352357,237056712352457,237123423464567,237123423474567,237123423674567,237123424674567,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237234734674567,237236734564567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025605672345,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026705672346,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412451267,247123412452457,247123412452567,247123412461267,247123412471247,247123412472457,247123412561267,247123412571257,247123412572457,247123412672456,247123414571457,247123414572457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424562456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid42 : Good values42 :=
  leaves values42 (.b (.b (.b (.b (.b (.b (.t 2371234456723467) (.b (.t 2371235125623456) (.t 2371235125623457))) (.b (.b (.t 2371235125623467) (.t 2371235125623567)) (.b (.t 2371235125624567) (.t 2371235234502567))))
  (.b (.b (.b (.t 2371235234702567) (.t 2371235235702567)) (.b (.t 2371235245702567) (.t 2371235256723457)))
  (.b (.b (.t 2371235345601256) (.t 2371235345701257)) (.b (.t 2371235345701267) (.t 2371235345712567)))))
  (.b (.b (.b (.t 2371235346701256) (.b (.t 2371235356701256) (.t 2371236126723456))) (.b (.b (.t 2371236126723457) (.t 2371236126723467)) (.b (.t 2371236126723567) (.t 2371236126724567))))
  (.b (.b (.b (.t 2371236345601267) (.t 2371236345701267)) (.b (.t 2371236346701267) (.t 2371236356701267)))
  (.b (.b (.t 2371236456701267) (.t 2372345346701256)) (.b (.t 2372356345701267) (.t 2373456346701237))))))
  (.b (.b (.b (.b (.t 2373456346701267) (.b (.t 2373456456702367) (.t 2373457356701237))) (.b (.b (.t 2373467456701247) (.t 2373467456712347)) (.b (.t 2450245123402456) (.t 2450245123402457))))
  (.b (.b (.b (.t 2450245123424567) (.t 2450246123402456)) (.b (.t 2450247123402456) (.t 2450247123402567)))
  (.b (.b (.t 2450247123424567) (.t 2450256123401256)) (.b (.t 2450256123402456) (.t 2450256123402467)))))
  (.b (.b (.b (.t 2450257123401257) (.b (.t 2450257123402456) (.t 2450257123402467))) (.b (.b (.t 2450257123402567) (.t 2450267123402467)) (.b (.t 2450267123423456) (.t 2450456123401245))))
  (.b (.b (.b (.t 2450456123402567) (.t 2450457123401245)) (.b (.t 2450467123402567) (.t 2450567123401256)))
  (.b (.b (.t 2450567123401267) (.t 2450567123402567)) (.b (.t 2450567234501256) (.t 2450567234601267)))))))
  (.b (.b (.b (.b (.b (.t 2451234123424567) (.b (.t 2451234123623456) (.t 2451234123723457))) (.b (.b (.t 2451234124501267) (.t 2451234124502567)) (.b (.t 2451234125601256) (.t 2451234125601267))))
  (.b (.b (.b (.t 2451234125701257) (.t 2451234234501256)) (.b (.t 2451234234501257) (.t 2451234234502567)))
  (.b (.b (.t 2451234234724567) (.t 2451234236723456)) (.b (.t 2451234245602567) (.t 2451234246702456)))))
  (.b (.b (.b (.t 2451234246702567) (.b (.t 2451234256702456) (.t 2451234256702467))) (.b (.b (.t 2451234256702567) (.t 2451234345602367)) (.b (.t 2451234456701245) (.t 2451234456702347))))
  (.b (.b (.b (.t 2460246123402456) (.t 2460246123402467)) (.b (.t 2460247123402456) (.t 2460256123402456)))
  (.b (.b (.t 2460267123401267) (.t 2460267123402456)) (.b (.t 2460456123402456) (.t 2460467123401246))))))
  (.b (.b (.b (.b (.t 2461234123623456) (.b (.t 2461234123723467) (.t 2461234124601267))) (.b (.b (.t 2461234126701267) (.t 2461234234601267)) (.b (.t 2461234245602456) (.t 2461234246702456))))
  (.b (.b (.b (.t 2461234346701237) (.t 2470247123424567)) (.b (.t 2470256123402456) (.t 2470256123424567)))
  (.b (.b (.t 2470267123424567) (.t 2470456123402456)) (.b (.t 2470457123424567) (.t 2470567123401245)))))
  (.b (.b (.b (.b (.t 2470567123424567) (.t 2471234123424567)) (.b (.t 2471234123723457) (.t 2471234123723467)))
  (.b (.b (.t 2471234124501267) (.t 2471234124502567)) (.b (.t 2471234124512457) (.t 2471234124601267))))
  (.b (.b (.b (.t 2471234124712457) (.t 2471234125601267)) (.b (.t 2471234125712457) (.t 2471234145712457)))
  (.b (.b (.t 2471234234724567) (.t 2471234236723456)) (.b (.t 2471234245601267) (.t 2471234245602456)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values43 : L :=
  [123023503450567,123023604673456,123023703474567,123023703673456,123023734563467,123023734573567,123024612343467,124023412454567,124023604673456,124023605673456,124023612343456,124023634564567,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,125023412454567,125023412564567,125023503450567,125023605673456,125023612343456,125023705673467,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125024502561234,125024502571234,125024504561234,125024504571234,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,127023412364567,127023412674567,127023602673456,127023612673456,127023634564567,127023703474567,127023703673456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023734573567,127023734674567,127024502571234,127024505671234,127024505672346,127024512341245,127024512341256,127024512341257,127024512342345,127024602671234,127024612341246,127024612341267,127024612342346,127024612343467,127024712341245,127024712341246,127024712341256,127024712342456,134023604673456,135023503450567,137023703474567,137023703673456,137023734563467,137023734573567,137024612343467,145023412454567,145023605673456,145023612343456,145023705673467,145023712343457,145023712343567,145024504561234,145024504571234,145024512344567,145024705671234,146024604671234,147023634564567,147023734674567,156023412564567,156023712343467,156023712353456,156023712353467,156023712353567,156023723453467,156024502561234,156024505671234,156024505672345,156024512341256,156024512342345,157023712353457,157024502571234,157024512341257,157024512342345,167023412364567,167023412674567,167023602673456,167023612673456,167023712353457,167023712363456,167023712363457,167023712363467,167023712363567,167023712364567,167023723563457,167023734563467,167024505671234,167024505672346,167024512341245,167024512341256,167024602671234,167024612341246,167024612341267,167024612342346,167024712341245,167024712341246,167024712341256,167024712342456,234023604673456,234023634564567,234023734564567,234024512344567,234024512454567,234024523474567,234024723474567,234025612564567,234025623474567,234026712364567,234026712674567,234026723474567,234026734564567,234036734564567,234045612361267,234045712361267,234045723474567,234046712361267,234056712361267,234056723474567,234123512354567,234123712374567,234124512454567,234135613564567,234136713674567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634674567,234345734674567,234346734674567,234346735674567,234346745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505671235,235036705673456,235056723673456,236023734564567,236024505673456,236024734564567,236026702673456,236045612343456,236045712343456,236056712353456,236056713453456,236056723453456,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,236234734564567,236236723673456,237023703474567,237023703673456,237023734563467,237023734564567,237023734573567,237024505673467,237024734674567,237025612354567,237025623453467,237026723563457,237026734563467,237026734564567,237034712374567,237036712373456,237036734564567,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237234734674567,237236734564567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025605672345,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026705672346,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412451267,247123412452457,247123412452567,247123412461267,247123412471247,247123412472457,247123412561267,247123412571257,247123412572457,247123412672456,247123414571457,247123414572457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424562456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid43 : Good values43 :=
  branches values41 values42 values43 valid41 valid42 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values44 : L :=
  [123015604561235,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612453467,123015623453467,123015704571235,123015712353457,123016701673456,123016701674567,123016704561236,123016704571356,123016704671236,123016705671236,123016712363456,123016712363467,123016712363567,123016713563457,123016734563467,123023404573567,123023503450567,123023604673456,123023703474567,123023703673456,123023734563467,123023734573567,123024612343467,124015604561235,124015604671235,124015604671245,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015623454567,124015701571234,124015704571235,124015712342345,124016701671234,124016701674567,124016704561236,124016704571356,124016704671236,124016705671234,124016705671236,124016705672346,124016712342346,124016712342456,124016712344567,124016712364567,124016723464567,124023402450567,124023402454567,124023404560567,124023404670567,124023405671245,124023412344567,124023412454567,124023604673456,124023605673456,124023612343456,124023634564567,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712562345,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023605673456,125023612343456,125023705673467,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125024502561234,125024502571234,125024504561234,125024504571234,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126016701672345,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723452356,126016723453456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,127015612343467,127015612344567,127015612353467,127015612353567,127015612354567,127015612453467,127015623453467,127015623454567,127015702451234,127015704571234,127015712341245,127015712353457,127016702344567,127016702363456,127016702461234,127016702561234,127016702562345,127016704671234,127016705671234,127016705672345,127016712341245,127016712342456,127016712363456,127016712363467,127016712363567,127016712364567,127016712562345,127016713563457,127016723464567,127016734563467,127023402674567,127023404561236,127023404571236,127023404572356,127023404573567,127023404671236,127023405671236,127023412364567,127023412674567,127023602673456,127023612673456,127023634564567,127023703474567,127023703673456,127023712363456,127023712363457,127023712363467,127023712363567,127023712364567,127023723563457,127023734573567,127023734674567,127024502571234,127024505671234,127024505672346,127024512341245,127024512341256,127024512341257,127024512342345,127024602671234,127024612341246,127024612341267,127024612342346,127024612343467,127024712341245,127024712341246,127024712341256,127024712342456,134015604561235,134015604671235,134015604671245,134015604672345,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,134023604673456,135015605671235,135016705671236,135023503450567,136015612353456,136016701673456,136016712363456,137015612343467,137015612353467,137015612353567,137015612453467,137015623453467,137015712353457,137016712363467,137016712363567,137016713563457,137016734563467,137023404573567,137023703474567,137023703673456,137023734563467,137023734573567,137024612343467,145015605671234,145015605671235,145015605672345,145015612342345,145015701571234,145015712342345,145016705671234,145016705671236,145016705672346,145016712341245,145016712341256,145023402450567,145023402454567,145023404560567,145023404670567,145023405671245,145023412344567,145023412454567,145023605673456,145023612343456,145023705673467,145023712343457,145023712343567,145024504561234,145024504571234,145024512344567,145024705671234,146016701671234,146016712341246,146016712342346,146024604671234,147015612344567,147015612354567,147015623454567,147016712341245,147016712341246,147016712341256,147016712342456,147016712344567,147016712364567,147016723464567,147023634564567,147023734674567,156015604561234,156015605671234,156015605672345,156015612341245,156015612344567,156016701671234,156016701672345,156016712341245,156016712341256,156016712342345,156016712342356,156016712343456,156016712353456,156016712452345,156016712452356,156016712452456,156016712453456,156016712562345,156016723452356,156016723453456,156023402564567,156023404671245,156023412564567,156023712453467,156024502561234,156024512341256,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156034505671235,156036712353456,156045612341235,156045612341256,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451256,156123412452345,156123412474567,156123412564567,156123512363456,156123512373467,156123512373567,156123512474567,156123523673456,156123712453467,156123723453467,156124723454567,157015704571234,157025704571234,157025712341245,157045712341235,157045712341257,157056712341235,157056712351235,157056712351245,157056712351345,157056712352345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423454567,157123423474567,157123423673456,157123425672567,157123512363456,157123512373456,157123512373457,157123512373567,157123512374567,157123512474567,157123512672356,157123512673456,157123515671567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453567,157123712454567,157123713453567,157123723453456,157123723453567,157123723454567,157124512474567,157124512562345,157124512572345,157124512672345,157124512672356,157124512673456,157124515671567,157124515672345,157124523452567,157124523474567,157124523673456,157124723454567,157125612562345,157125712572345,157126712672345,157126713452356,157126723452356,157126723453456,157134513474567,157134513673456,157134515671567,157234523474567,157234523673456,157234525672567,167016704671234,167016705671235,167016705671245,167016705671345,167023404571256,167023712563457,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167034505671236,167034712364567,167036712363456,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341267,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712351256,167056712352345,167056712352356,167056712353456,167056712451256,167056712452346,167056712452356,167056712453456,167056712562345,167056712672345,167056713451356,167056713453456,167056723452356,167056723453456,167123412354567,167123412361456,167123412363456,167123412364567,167123412451245,167123412451267,167123412452346,167123412452467,167123412461246,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123413461456,167123414561467,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512561256,167123512563456,167123512673456,167123523474567,167123523562356,167123523673456,167123612361346,167123612361356,167123612363456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123612562345,167123613463456,167123614563456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712463467,167123712563456,167123712563457,167123712563467,167123712564567,167123714563467,167123723563456,167123723563457,167123723564567,167123724563467,167123734563467,167123734564567,167124512561256,167124512562356,167124512562456,167124512563456,167124512672346,167124523462346,167124523562356,167124534563456,167124612461456,167124612672346,167124623462346,167124712564567,167124723464567,167124723564567,167124734564567,167125612562345,167125612672356,167125612672456,167125613462345,167125614562345,167125623452346,167125623452356,167125623452456,167125623453456,167125623462346,167125623474567,167125623673456,167125634563456,167126712672345,167126712672346,167126712672356,167126712672456,167126714562346,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234023402454567,234023404574567,234023502454567,234023605673456,234023634564567,234023704573567,234023704574567,234023704673456,234023705673456,234023734564567,234024502450567,234024503454567,234024504560567,234024504670567,234024523454567,234024523474567,234024704574567,234024723474567,234025602564567,234025604672345,234025612354567,234025623474567,234026702674567,234026704572356,234026704673456,234026705673456,234026723474567,234026734564567,234034704574567,234036704563456,234036704573456,234045605671235,234045605671245,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046712562345,234046723673456,234056705671235,234056712354567,234056712451245,234056723474567,234056723673456,234123412454567,234123512354567,234123512564567,234123712374567,234124512454567,234135613564567,234136713674567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634674567,234345734674567,234346734674567,234346735674567,234346745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505671235,235036705673456,235056723673456,236023734564567,236024505673456,236024734564567,236026702673456,236045612343456,236045712343456,236056712353456,236056713453456,236056723453456,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,236234734564567,236236723673456,237023703474567,237023703673456,237023734563467,237023734564567,237023734573567,237024505673467,237024734674567,237025612354567,237025623453467,237026723563457,237026734563467,237026734564567,237034712374567,237036712373456,237036734564567,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237234734674567,237236734564567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025605672345,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026705672346,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412451267,247123412452457,247123412452567,247123412461267,247123412471247,247123412472457,247123412561267,247123412571257,247123412572457,247123412672456,247123414571457,247123414572457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424562456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid44 : Good values44 :=
  branches values40 values43 values44 valid40 valid43 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values45 : L :=
  [123012703474567,123012703673456,123012704562367,123012704572357,123012704672367,123012705672367,123012723573457,123012723673456,123012723673467,123012723673567,123012734563467,123012734573567,123013404673456,123013503450567,123013703474567,123013703673456,123013704573567,123013734563467,123013734573567,123014501450567,123014501454567,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014734564567,123014734674567,123015601564567,123015604561235,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612453467,123015623453467,123015704571235,123015712353457,123016701673456,123016701674567,123016704561236,123016704571356,123016704671236,123016705671236,123016712363456,123016712363467,123016712363567,123016713563457,123016734563467,123023404573567,123023503450567,123023604673456,123023703474567,123023703673456,123023734563467,123023734573567,123024612343467,124012704562367,124012704572357,124012704672367,124012705671234,124012705672347,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,124012723474567,124012724674567,124012734674567,124013704573567,124013712343467,124014501450567,124014501454567,124014502340567,124014502344567,124014504560567,124014504561234,124014504571234,124014504670567,124014505671234,124014604671234,124014712344567,124015601561234,124015601564567,124015604561235,124015604671235,124015604671245,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015623454567,124015701571234,124015704571235,124015712342345,124016701671234,124016701674567,124016704561236,124016704571356,124016704671236,124016705671234,124016705671236,124016705672346,124016712342346,124016712342456,124016712344567,124016712364567,124016723464567,124023402450567,124023402454567,124023404560567,124023404670567,124023405671245,124023412344567,124023412454567,124023604673456,124023605673456,124023612343456,124023634564567,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,125012702451234,125012704571234,125012705671234,125012705672347,125012705672367,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723453457,125012723453467,125012723454567,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125014505671234,125014512344567,125015601561234,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712562345,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023605673456,125023612343456,125023705673467,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125024502561234,125024502571234,125024504561234,125024504571234,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723463467,126012723464567,126012723472456,126012723562367,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,126012734563467,126013404673456,126013712343467,126014505673456,126014512343456,126014604671234,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126016701672345,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723452356,126016723453456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,127012702373456,127012702374567,127012702451234,127012702461234,127012702474567,127012702561234,127012702572345,127012702672345,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567,127012723452357,127012723453457,127012723462367,127012723463467,127012723472457,127012723472467,127012723562367,127012723563567,127012723572567,127012724562467,127012724564567,127012724572567,127013404562367,127013404572357,127013404672367,127013505672367,127013623673456,127013723573457,127013723673467,127013723673567,127014505672347,127014505672467,127014512342357,127014512342567,127014612342367,127014723474567,127014724674567,127015612352367,127015612452467,127015613452367,127015712452347,127015723452357,127015723453457,127016712462347,127016712562357,127016712562457,127016714562347,127016723462367,127016723463467,127016723562367,127016723563567,127016724562467,127016724564567,127023404572567,127023725673457,127023734563467,127023734564567,127023734573567,127023734674567,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,127025723452567,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127026723452356,127026723453456,127026723462456,127026723563456,127034505672367,127034712374567,127034723674567,127036712373456,127036723673456,127036734564567,127045612341236,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712342357,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712342367,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712352367,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712452467,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414562367,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123623673456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123723573457,127123723673467,127123723673567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124515672347,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723474567,127124723564567,127124724564567,127124724674567,127124734564567,127125623452346,127125623452356,127125623452367,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127125723452357,127125723453457,127126723462367,127126723463467,127126723464567,127126723472456,127126723562367,127126723563457,127126723563567,127126724562467,127126724564567,127126734563467,127134734674567,127234523472567,127234523474567,127234523562356,127234523572357,127234523673456,127234524572567,127234534563456,127234534573457,127234623462456,127234623672367,127234634673467,127234723472457,127234723472467,127234723564567,127234723673456,127234724574567,127234725674567,127234734564567,127235623672367,127235623673456,127235634563456,127235635673567,127235723572567,127235734573457,127236723673456,127236724573456,127236725673456,127236734563467,127236734673467,127236735673567,127245624672467,127245645674567,127245724572567,127246745674567,127345634673467,127345645674567,127345734573567,127346745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604561235,134015604671345,134015613474567,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,134016704673456,134016705673456,134016713474567,134016734564567,134034704574567,134036704563456,134036704573456,134045604561234,134045604671234,134045605671235,134045605671245,134045605671345,134045605672345,134045612341234,134045612344567,134045704571234,134045705671234,134045712341234,134045712344567,134046704671234,134046705671235,134046705671245,134046705671345,134046705672345,134046712341234,134046712341456,134046712344567,134046712363456,134046713673456,134056712351235,134056712451245,134056713451345,134056713474567,134056713673456,134056723452345,134123512354567,134124512454567,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135613564567,134135614564567,134135634564567,134136734564567,134234523454567,134345634674567,134345734674567,134346734674567,134346735674567,134346745674567,135013503450567,135013605673456,135013705673456,135015605671235,135016705671236,135016705673456,135034505671235,135036705673456,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,136015612353456,136016701673456,136016712363456,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612353567,137015613453467,137015712353457,137016712363467,137016712363567,137016713563457,137016734563467,137016734564567,137034712374567,137036712373456,137036734564567,137045712343567,137056712343467,137056712353467,137056712453467,137056713453467,137056723453467,137123412453467,137123412563467,137123414563467,137123424563467,137123634563467,137123712373456,137123712373457,137123712373467,137123712373567,137123712374567,137123734573567,137126734563467,137136734563467,137136734564567,137236734563467,145014504561234,145014504571234,145014705671234,145015601561234,145015605671245,145015605671345,145015612341245,145015612342345,145015701571234,145015712341245,145015712342345,145016705671246,145016705671346,145016712341256,145023505671234,145023712343567,145034505671234,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705671245,145056705671345,145056705672345,145056712341245,145056712341256,145056712341267,145056712341456,145056712341467,145056712342345,145056712342456,145056712342467,145056712351235,145056712363456,145056712373467,145056712451245,145056713451345,145056723452345,145123412344567,145123412363456,145123412373457,145123412451567,145123412454567,146014604671234,146016701671234,146016712341246,146016712342346,146046712341246,147014712344567,147015612454567,147015613454567,147016712341456,147016712464567,147016713464567,147024712344567,147056712344567,147056712354567,147056712454567,147056713454567,147056723454567,147123412344567,147123412451245,147123412454567,147123412471247,147123412561256,147123412564567,147123412671267,147123412674567,147123414561456,147123414564567,147123414671467,147123414674567,147123424562456,147123424564567,147123424672467,147123424674567,147123634564567,147123712374567,147123734674567,147124712474567,147134713474567,147234723474567,156015604561234,156015605671235,156015605671245,156015605671345,156016701671235,156016701671245,156016701671345,156016712341245,156016712342345,156016712351256,156016712351345,156016712352356,156016712361345,156016712451256,156016712452345,156016712452456,156016713451356,156016713453456,156023404671245,156023712453467,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156034505671235,156036712353456,156045612341235,156045612341256,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451256,156123412452345,156123412474567,156123412564567,156123512363456,156123512373467,156123512373567,156123512474567,156123523673456,156123712453467,156123723453467,156124723454567,157015704571234,157025704571234,157025712341245,157045712341235,157045712341257,157056712341235,157056712351235,157056712351245,157056712351345,157056712352345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423454567,157123423474567,157123423673456,157123425672567,157123512363456,157123512373456,157123512373457,157123512373567,157123512374567,157123512474567,157123512672356,157123512673456,157123515671567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453567,157123712454567,157123713453567,157123723453456,157123723453567,157123723454567,157124512474567,157124512562345,157124512572345,157124512672345,157124512672356,157124512673456,157124515671567,157124515672345,157124523452567,157124523474567,157124523673456,157124723454567,157125612562345,157125712572345,157126712672345,157126713452356,157126723452356,157126723453456,157134513474567,157134513673456,157134515671567,157234523474567,157234523673456,157234525672567,167016704671234,167016705671235,167016705671245,167016705671345,167023404571256,167023712563457,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167034505671236,167034712364567,167036712363456,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341267,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712351256,167056712352345,167056712352356,167056712353456,167056712451256,167056712452346,167056712452356,167056712453456,167056712562345,167056712672345,167056713451356,167056713453456,167056723452356,167056723453456,167123412354567,167123412361456,167123412363456,167123412364567,167123412451245,167123412451267,167123412452346,167123412452467,167123412461246,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123413461456,167123414561467,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512561256,167123512563456,167123512673456,167123523474567,167123523562356,167123523673456,167123612361346,167123612361356,167123612363456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123612562345,167123613463456,167123614563456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712463467,167123712563456,167123712563457,167123712563467,167123712564567,167123714563467,167123723563456,167123723563457,167123723564567,167123724563467,167123734563467,167123734564567,167124512561256,167124512562356,167124512562456,167124512563456,167124512672346,167124523462346,167124523562356,167124534563456,167124612461456,167124612672346,167124623462346,167124712564567,167124723464567,167124723564567,167124734564567,167125612562345,167125612672356,167125612672456,167125613462345,167125614562345,167125623452346,167125623452356,167125623452456,167125623453456,167125623462346,167125623474567,167125623673456,167125634563456,167126712672345,167126712672346,167126712672356,167126712672456,167126714562346,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234023402454567,234023404574567,234023502454567,234023605673456,234023634564567,234023704573567,234023704574567,234023704673456,234023705673456,234023734564567,234024502450567,234024503454567,234024504560567,234024504670567,234024523454567,234024523474567,234024704574567,234024723474567,234025602564567,234025604672345,234025612354567,234025623474567,234026702674567,234026704572356,234026704673456,234026705673456,234026723474567,234026734564567,234034704574567,234036704563456,234036704573456,234045605671235,234045605671245,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046712562345,234046723673456,234056705671235,234056712354567,234056712451245,234056723474567,234056723673456,234123412454567,234123512354567,234123512564567,234123712374567,234124512454567,234135613564567,234136713674567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634674567,234345734674567,234346734674567,234346735674567,234346745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505671235,235036705673456,235056723673456,236023734564567,236024505673456,236024734564567,236026702673456,236045612343456,236045712343456,236056712353456,236056713453456,236056723453456,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,236234734564567,236236723673456,237023703474567,237023703673456,237023734563467,237023734564567,237023734573567,237024505673467,237024734674567,237025612354567,237025623453467,237026723563457,237026734563467,237026734564567,237034712374567,237036712373456,237036734564567,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237234734674567,237236734564567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025605672345,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026705672346,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412451267,247123412452457,247123412452567,247123412461267,247123412471247,247123412472457,247123412561267,247123412571257,247123412572457,247123412672456,247123414571457,247123414572457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424562456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid45 : Good values45 :=
  branches values37 values44 values45 valid37 valid44 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values46 : L :=
  [124024712344567,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025712341245,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,147024712344567,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,157025704571234,157025712341245,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167025712562345,234025612354567,237025612354567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025623454567,247025712341245,247026712342456,247026712342457,247026712342467,247026712342567,247026712344567,247026723464567,247045712342456,247045712342457,247045712342467,247045712342567,247056712342456,247056712342457,247056712342467,247056712342567,247123412452457,247123412472457,247123412474567,247123412564567,247123412572457,247123412674567,247123414572457,247123424562456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,247125623454567,247126723464567,256025605672345,256026702672345,256026712341256,256026712342346,256026712353456,256026712452346,256026712562345,256026723452356,256026723453456,256034712354567,256045612341245,256045612341256,256045612342467,256045705671234,256045712342567,256046712341245,256056712341256,256056712562345,256123412372346,256123412372347,256123412372367,256123412372467,256123412373467,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257026712562345,257045612341235,257045612342345,257045705671234,257045712341235,257045712341245,257045712341257,257045712342345,257045712342567,257046712341235,257046712342345,257056712341235,257056712342345,257123412342456,257123412342457,257123412342467,257123412342567,257123412344567,257123412354567,257123412362345,257123412362346,257123412362356,257123412362456,257123412363456,257123412372345,257123412372346,257123412372357,257123412372367,257123412372457,257123412372467,257123412373456,257123412373567,257123412374567,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,267026704671234,267026705671234,267026712342456,267026712344567,267045604561234,267045612342456,267045705671234,267045712342567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid46 : Good values46 :=
  leaves values46 (.b (.b (.b (.b (.b (.b (.t 2471234245602457) (.b (.t 2471234245602567) (.t 2471234245624567))) (.b (.b (.t 2471234245702457) (.t 2471234245702567)) (.b (.t 2471234245712457) (.t 2471234246702457))))
  (.b (.b (.b (.t 2471234246702567) (.t 2471234246724567)) (.b (.t 2471234256702457) (.t 2471234256702567)))
  (.b (.b (.t 2471234456701247) (.t 2471234456701256)) (.b (.t 2471234456701267) (.t 2471235456701256)))))
  (.b (.b (.b (.t 2472345456701256) (.b (.t 2472346456701267) (.t 2560256123402456))) (.b (.b (.t 2560256123402457) (.t 2560256123402567)) (.b (.t 2560256123424567) (.t 2560267123401267))))
  (.b (.b (.b (.t 2560267123402456) (.t 2560267123423456)) (.b (.t 2560267124523456) (.t 2560267234501267)))
  (.b (.b (.t 2560456123401256) (.t 2560457123402567)) (.b (.t 2560567123401256) (.t 2560567234501256))))))
  (.b (.b (.b (.b (.t 2561234123723467) (.b (.t 2561234124501256) (.t 2561234124501267))) (.b (.b (.t 2561234124502456) (.t 2561234124502467)) (.b (.t 2561234124724567) (.t 2561234125601267))))
  (.b (.b (.b (.t 2561234126701267) (.t 2561234126723456)) (.b (.t 2561234234501267) (.t 2561234234512567)))
  (.b (.b (.t 2561234235601267) (.t 2561234246702456)) (.b (.t 2561234345601267) (.t 2561234456701256)))))
  (.b (.b (.b (.t 2561235123623456) (.b (.t 2561235123723467) (.t 2561235123723567))) (.b (.b (.t 2561235124724567) (.t 2561235126723456)) (.b (.t 2561235234724567) (.t 2561235236723456))))
  (.b (.b (.b (.t 2561235345601267) (.t 2561235456702347)) (.b (.t 2561236124523456) (.t 2561236234523456)))
  (.b (.b (.t 2561237124523467) (.t 2561237234523467)) (.b (.t 2561245126723456) (.t 2561245234501267)))))))
  (.b (.b (.b (.b (.b (.t 2561245235601267) (.b (.t 2561245245601267) (.t 2561245345601267))) (.b (.b (.t 2561247234524567) (.t 2561256234501267)) (.b (.t 2561267234501267) (.t 2561267234523456))))
  (.b (.b (.b (.t 2562345235601267) (.t 2562345345601267)) (.b (.t 2570457123401257) (.t 2570457123402567)))
  (.b (.b (.t 2571234123424567) (.t 2571234123502456)) (.b (.t 2571234123502457) (.t 2571234123502467)))))
  (.b (.b (.b (.t 2571234123502567) (.b (.t 2571234123524567) (.t 2571234123623456))) (.b (.b (.t 2571234123723456) (.t 2571234123723567)) (.b (.t 2571234123724567) (.t 2571234124501257))))
  (.b (.b (.b (.t 2571234124502457) (.t 2571234124524567)) (.b (.t 2571234124724567) (.t 2571234126723456)))
  (.b (.b (.t 2571234234502456) (.t 2571234234502457)) (.b (.t 2571234234502467) (.t 2571234234502567))))))
  (.b (.b (.b (.b (.t 2571234234524567) (.b (.t 2571234234724567) (.t 2571234236723456))) (.b (.b (.t 2571235123623456) (.t 2571235123723456)) (.b (.t 2571235123723457) (.t 2571235123724567))))
  (.b (.b (.b (.t 2571235124724567) (.t 2571235126723456)) (.b (.t 2571235234724567) (.t 2571235236723456)))
  (.b (.b (.t 2571236124523456) (.t 2571236234523456)) (.b (.t 2571237124523456) (.t 2571237124523457)))))
  (.b (.b (.b (.b (.t 2571237124523567) (.t 2571237124524567)) (.b (.t 2571237234523456) (.t 2571237234523457)))
  (.b (.b (.t 2571237234523567) (.t 2571237234524567)) (.b (.t 2571245126723456) (.t 2571247234524567))))
  (.b (.b (.b (.t 2571256234501267) (.t 2571267234523456)) (.b (.t 2670267123402457) (.t 2670267123402467)))
  (.b (.b (.t 2670267123402567) (.t 2670267123424567)) (.b (.t 2670456123402456) (.t 2670457123402567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values47 : L :=
  [123034505670567,123034505671235,123034704574567,123034705674567,123034712374567,123036704573456,123036705673456,123036712373456,123036734564567,123045604560467,123045605671235,123045605671245,123045605672345,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045604560467,124045605671234,124045605671235,124045605671245,124045605672345,124045612341245,125026712342356,125026712353456,125026712452346,125034505670567,125034505671235,125034705674567,125034712344567,125034712354567,125036705673456,125036712343456,125045605671234,125045612341235,125045612341256,125045612342345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126034712354567,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127034712374567,127036712373456,127036734564567,127045612341236,134034704574567,134036704573456,134045604560467,134045605671235,134045605671245,134045605672345,135034505670567,135034505671235,135034705674567,135036705673456,137034712374567,137036712373456,137036734564567,145026712342356,145034712344567,145036712343456,145045605671234,145045612341245,156026712353456,156026712452346,156034712354567,156045612341235,156045612341245,156045612341256,156045612342345,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167045612341236,234034704574567,234036704573456,234045604560467,234045605671235,234045605671245,234045605672345,235034505670567,235034505671235,235034705674567,235036705673456,237034712374567,237036712373456,237036734564567,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,246026712341246,246026712342346,246026712342456,246045604561234,247026712341246,247026712341256,247026712342456,247045604561234,256026712341256,256026712342346,256026712353456,256026712452346,256026712562345,256034712354567,256045612341245,256045612341256,256045612342345,257026712562345,257045612341235,267026704671234,267026705671234,267026705672345,267026712342456,267026712344567,267045604561234,267045612342345,267045612342456,267045712341235,267045712341236,267045712341256,267045712342356,267045712343456,267046712341235,267046712341236,267046712341246,267046712341267,267046712342345,267046712342346,267056712341235,267056712341236,267056712341256,267056712341267,267056712342356,267056712343456,267056712452345,267056712452346,267056712452356,267056712452456,267056712453456,267056712562345,267056712672345,267123412354567,267123412362345,267123412362346,267123412362356,267123412362456,267123412363456,267123412364567,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,345056705671235,345056712351235,347045712344567,347056712354567,347123412454567,347123512564567,347123712374567,367045712343456,367056712353456,367123412453456,367123712373456,367123734564567,456045612342467,456056712342345,456123412351256,456123412352567,456123412361267,456123412362345,456123412362346,456123412362356,456123412362456,456123412363456,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid47 : Good values47 :=
  leaves values47 (.b (.b (.b (.b (.b (.b (.t 2670457123423456) (.b (.t 2670467123401267) (.t 2670567123401267))) (.b (.b (.t 2670567123423456) (.t 2670567124523456)) (.b (.t 2670567234501267) (.t 2671234123502456))))
  (.b (.b (.b (.t 2671234123502457) (.t 2671234123502467)) (.b (.t 2671234123502567) (.t 2671234123524567)))
  (.b (.b (.t 2671234123602456) (.t 2671234123602457)) (.b (.t 2671234123602467) (.t 2671234123602567)))))
  (.b (.b (.b (.t 2671234123623456) (.b (.t 2671234123624567) (.t 2671234124523456))) (.b (.b (.t 2671234124601267) (.t 2671234124602467)) (.b (.t 2671234124724567) (.t 2671234125601267))))
  (.b (.b (.b (.t 2671234125602457) (.t 2671234125602567)) (.b (.t 2671234125623456) (.t 2671234125624567)))
  (.b (.b (.t 2671234234502456) (.t 2671234234502457)) (.b (.t 2671234234502467) (.t 2671234234502567))))))
  (.b (.b (.b (.b (.t 2671234234512567) (.b (.t 2671234234523456) (.t 2671234234524567))) (.b (.b (.t 2671234234602457) (.t 2671234234602467)) (.b (.t 2671234234602567) (.t 2671234234623456))))
  (.b (.b (.b (.t 2671234234624567) (.t 2671234235601245)) (.b (.t 2671234235623456) (.t 2671234245602456)))
  (.b (.b (.t 2671234245602457) (.t 2671234245602567)) (.b (.t 2671234245623456) (.t 2671234245624567)))))
  (.b (.b (.b (.t 2671234345623456) (.b (.t 2671234456701267) (.t 2671234456723456))) (.b (.b (.t 2671235123623456) (.t 2671235123723456)) (.b (.t 2671235123723457) (.t 2671235123724567))))
  (.b (.b (.b (.t 2671235124724567) (.t 2671235126723456)) (.b (.t 2671235234724567) (.t 2671235236723456)))
  (.b (.b (.t 2671235345601256) (.t 2671236123723456)) (.b (.t 2671236123723457) (.t 2671236123723467)))))))
  (.b (.b (.b (.b (.b (.t 2671236123723567) (.b (.t 2671236123724567) (.t 2671236124523456))) (.b (.b (.t 2671236234523456) (.t 2671236345623456)) (.b (.t 2671237124523467) (.t 2671237125623456))))
  (.b (.b (.b (.t 2671237125623457) (.t 2671237125623467)) (.b (.t 2671237125623567) (.t 2671237125624567)))
  (.b (.b (.t 2671237234523467) (.t 2671237235623456)) (.b (.t 2671237235623457) (.t 2671237235623467)))))
  (.b (.b (.b (.t 2671237235623567) (.b (.t 2671237235624567) (.t 2671237346723456))) (.b (.b (.t 2671245125623456) (.t 2671245234523456)) (.b (.t 2671245234601256) (.t 2671245234623456))))
  (.b (.b (.b (.t 2671245235623456) (.t 2671245245623456)) (.b (.t 2671245345623456) (.t 2671247234524567)))
  (.b (.b (.t 2671247456723456) (.t 2671256234501267)) (.b (.t 2671256234502567) (.t 2671256234623456))))))
  (.b (.b (.b (.b (.t 2671256235623456) (.b (.t 2671256245623456) (.t 2671256345623456))) (.b (.b (.t 2671267234523456) (.t 3450567056701235)) (.b (.t 3450567123501235) (.t 3470457456701234))))
  (.b (.b (.b (.t 3470567456701235) (.t 3471234456701245)) (.b (.t 3471235456701256) (.t 3471237456701237)))
  (.b (.b (.t 3670457345601234) (.t 3670567345601235)) (.b (.t 3671234345601245) (.t 3671237345601237)))))
  (.b (.b (.b (.b (.t 3673456456701237) (.t 4560456046701234)) (.b (.t 4560456123402467) (.t 4560567123401245)))
  (.b (.b (.t 4560567123501234) (.t 4560567124501234)) (.b (.t 4560567234501234) (.t 4561234123501256))))
  (.b (.b (.b (.t 4561234123502567) (.t 4561234123601267)) (.b (.t 4561234123623456) (.t 4561234124501245)))
  (.b (.b (.t 4561234124501256) (.t 4561234124512567)) (.b (.t 4561234125601256) (.t 4561234234501256)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values48 : L :=
  [123034505670567,123034505671235,123034704574567,123034705674567,123034712374567,123036704573456,123036705673456,123036712373456,123036734564567,123045604560467,123045605671235,123045605671245,123045605672345,124024712344567,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045604560467,124045605671234,124045605671235,124045605671245,124045605672345,124045612341245,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025712341245,125026712342356,125026712353456,125026712452346,125034505670567,125034505671235,125034705674567,125034712344567,125034712354567,125036705673456,125036712343456,125045605671234,125045612341235,125045612341256,125045612342345,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126034712354567,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127034712374567,127036712373456,127036734564567,127045612341236,134034704574567,134036704573456,134045604560467,134045605671235,134045605671245,134045605672345,135034505670567,135034505671235,135034705674567,135036705673456,137034712374567,137036712373456,137036734564567,145026712342356,145034712344567,145036712343456,145045605671234,145045612341245,147024712344567,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156026712452346,156034712354567,156045612341235,156045612341245,156045612341256,156045612342345,157025704571234,157025712341245,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167025712562345,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167045612341236,234025612354567,234034704574567,234036704573456,234045604560467,234045605671235,234045605671245,234045605672345,235034505670567,235034505671235,235034705674567,235036705673456,237025612354567,237034712374567,237036712373456,237036734564567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025623454567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247026723464567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247056712342456,247056712342457,247056712342467,247056712342567,247123412452457,247123412472457,247123412474567,247123412564567,247123412572457,247123412674567,247123414572457,247123424562456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,247125623454567,247126723464567,256025605672345,256026702672345,256026723452356,256026723453456,256045612342345,256045612342467,256045705671234,256045712342567,256046712341245,256056712341256,256056712562345,256123412372346,256123412372347,256123412372367,256123412372467,256123412373467,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257045612342345,257045705671234,257045712341235,257045712341245,257045712341257,257045712342345,257045712342567,257046712341235,257046712342345,257056712341235,257056712342345,257123412342456,257123412342457,257123412342467,257123412342567,257123412344567,257123412354567,257123412362345,257123412362346,257123412362356,257123412362456,257123412363456,257123412372345,257123412372346,257123412372357,257123412372367,257123412372457,257123412372467,257123412373456,257123412373567,257123412374567,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,267026705672345,267045612342345,267045705671234,267045712341235,267045712341236,267045712341256,267045712342356,267045712342567,267045712343456,267046712341235,267046712341236,267046712341246,267046712341267,267046712342345,267046712342346,267056712341235,267056712341236,267056712341256,267056712341267,267056712342356,267056712343456,267056712452345,267056712452346,267056712452356,267056712452456,267056712453456,267056712562345,267056712672345,267123412354567,267123412362345,267123412362346,267123412362356,267123412362456,267123412363456,267123412364567,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,345056705671235,345056712351235,347045712344567,347056712354567,347123412454567,347123512564567,347123712374567,367045712343456,367056712353456,367123412453456,367123712373456,367123734564567,456045612342467,456056712342345,456123412351256,456123412352567,456123412361267,456123412362345,456123412362346,456123412362356,456123412362456,456123412363456,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid48 : Good values48 :=
  branches values46 values47 values48 valid46 valid47 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values49 : L :=
  [123045612343456,123045705670567,123045712343457,123045712343567,123045712344567,123045712351567,123045712373567,123045712672356,123046705671235,123046705671245,123046705672345,123046712343467,123046712562345,123056705671235,123056712343467,123056712353467,123056712353567,124045705670567,124045712341245,124045712344567,124045712351567,124045712373567,124045712672356,124046705671234,124046705671235,124046705671245,124046705672345,124046712341246,124046712562345,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,125045712341235,125045712341257,125045712342345,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126046712342346,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712353456,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712353456,127056712353467,127056712353567,127056712354567,134045705670567,134045712344567,134045712351567,134045712373567,134045712672356,134046705671235,134046705671245,134046705672345,134046712562345,134056712351235,135056705671235,135056712351235,136045612343456,137045712343457,137045712343567,137046712343467,137056712343467,137056712353467,137056712353567,145045712341245,145046705671234,145056705671234,145056705671235,145056705672345,145056712341245,145056712341256,145056712341267,145056712342345,145056712342456,145056712342467,145056712351235,146046712341246,147056712344567,147056712354567,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,157045712341235,157045712341245,157045712341257,157045712342345,157056712341235,157056712341245,157056712342345,157056712351235,157056712351245,157056712352345,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341246,167046712341267,167046712342346,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712352345,167056712353456,234045705670567,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046705672345,234046712562345,234056705671235,234056712354567,236045612343456,236045712343456,236056712353456,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,245045612342467,245045712341245,245046705671234,245056705671234,245056705672345,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,246045612342467,246046712341246,247045712344567,247056712344567,256045612342345,256045612342467,256045705671234,256045712342567,256046712341245,256056712341256,257045612342345,257045705671234,257045712341235,257045712341245,257045712341257,257045712342345,257045712342567,257046712341235,257046712342345,257056712341235,257056712342345,267045612342345,267045705671234,267045712341235,267045712341236,267045712341256,267045712342356,267045712342567,267045712343456,267046712341235,267046712341236,267046712341246,267046712341267,267046712342345,267046712342346,267056712341235,267056712341236,267056712341256,267056712341267,267056712342356,267056712343456,345056705671235,345056712351235,347045712344567,347056712354567,367045712343456,367056712353456,456045612342467,456056712342345,456123412363456,456123423452567,456123424562467,457123412342456,457123412342457,457123412342467,457123412342567,457123412351256,457123412352567,457123412361267,457123412372345,457123412372347,457123412372357,457123412372457,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123412351256,467123412352567,467123412361267,467123412372346,467123412372347,467123412372367,467123412372467,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,467123414561456,467123423452567,467123424562456,567056712452345,567123412351256,567123412352567,567123412361267,567123412362345,567123412362346,567123412362356,567123412362456,567123412372346,567123412372347,567123412372367,567123412372467,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,567123412672456,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123613453456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123712453467,567123723452346,567123723452347,567123723452367,567123723452467,567123723453467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid49 : Good values49 :=
  leaves values49 (.b (.b (.b (.b (.b (.b (.t 4561234234502567) (.b (.t 4561234246702456) (.t 4561234345601236))) (.b (.b (.t 4570567056701234) (.t 4570567123402567)) (.b (.t 4571234123424567) (.t 4571234123501257))))
  (.b (.b (.b (.t 4571234123501267) (.t 4571234123512567)) (.b (.t 4571234123601267) (.t 4571234123723457)))
  (.b (.b (.t 4571234124501245) (.t 4571234124501257)) (.b (.t 4571234125601267) (.t 4571234125701257)))))
  (.b (.b (.b (.t 4571234234501257) (.b (.t 4571234234724567) (.t 4571234235601267))) (.b (.b (.t 4571234236723456) (.t 4571234256702567)) (.b (.t 4571234345602367) (.t 4571234345701237))))
  (.b (.b (.b (.t 4571234356701237) (.t 4571234456701234)) (.b (.t 4571234456702347) (.t 4571235156701234)))
  (.b (.b (.t 4571237356701234) (.t 4571267235601234)) (.b (.t 4670567123401245) (.t 4670567123501234))))))
  (.b (.b (.b (.b (.t 4670567124501234) (.b (.t 4670567234501234) (.t 4671234123501256))) (.b (.b (.t 4671234123502567) (.t 4671234123601267)) (.b (.t 4671234123723467) (.t 4671234124501256))))
  (.b (.b (.b (.t 4671234124512456) (.t 4671234124512567)) (.b (.t 4671234124601246) (.t 4671234124601267)))
  (.b (.b (.t 4671234124612456) (.t 4671234125612456)) (.b (.t 4671234126701267) (.t 4671234145612456)))))
  (.b (.b (.b (.t 4671234234501256) (.b (.t 4671234234502567) (.t 4671234234601267))) (.b (.b (.t 4671234245612456) (.t 4671234346701237)) (.b (.t 4671256234501234) (.t 5670567123401245))))
  (.b (.b (.b (.t 5670567123501235) (.t 5670567123501245)) (.b (.t 5670567123502345) (.t 5670567234501245)))
  (.b (.b (.t 5671234123501257) (.t 5671234123501267)) (.b (.t 5671234123512567) (.t 5671234123601267)))))))
  (.b (.b (.b (.b (.b (.t 5671234123623456) (.b (.t 5671234123723467) (.t 5671234124501245))) (.b (.b (.t 5671234124501256) (.t 5671234124501257)) (.b (.t 5671234124501267) (.t 5671234124502567))))
  (.b (.b (.b (.t 5671234124724567) (.t 5671234125601245)) (.b (.t 5671234125601256) (.t 5671234125601267)))
  (.b (.b (.t 5671234126701245) (.t 5671234126701267)) (.b (.t 5671234126723456) (.t 5671234234501245)))))
  (.b (.b (.b (.t 5671234234501257) (.b (.t 5671234235601267) (.t 5671234245601245))) (.b (.b (.t 5671234246701245) (.t 5671234345601267)) (.b (.t 5671234346701237) (.t 5671234456701247))))
  (.b (.b (.b (.t 5671235123501234) (.t 5671235123501235)) (.b (.t 5671235123501245) (.t 5671235123501256)))
  (.b (.b (.t 5671235123501257) (.t 5671235123501267)) (.b (.t 5671235123502345) (.t 5671235123502567))))))
  (.b (.b (.b (.b (.t 5671235123512345) (.b (.t 5671235123512567) (.t 5671235123623456))) (.b (.b (.t 5671235123723467) (.t 5671235123723567)) (.b (.t 5671235124501256) (.t 5671235124501257))))
  (.b (.b (.b (.t 5671235124501267) (.t 5671235124502567)) (.b (.t 5671235124512567) (.t 5671235124724567)))
  (.b (.b (.t 5671235126723456) (.t 5671235156712345)) (.b (.t 5671235234501256) (.t 5671235234501257)))))
  (.b (.b (.b (.b (.t 5671235234501267) (.t 5671235234502567)) (.b (.t 5671235234512567) (.t 5671235234724567)))
  (.b (.b (.t 5671235236723456) (.t 5671235345601267)) (.b (.t 5671235345602367) (.t 5671235346701237))))
  (.b (.b (.b (.t 5671235356701237) (.t 5671235456701247)) (.b (.t 5671235456702347) (.t 5671236124523456)))
  (.b (.b (.t 5671236234523456) (.t 5671236345612345)) (.b (.t 5671237124523467) (.t 5671237234523467)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values50 : L :=
  [123056712451245,123056712453467,123056713453456,123056723452345,123056723453467,124056712451245,124056712562345,124056712672346,124056723454567,124123412373467,124123412451245,125056712672346,125056723452345,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,126056712452345,126056712452346,126056712452356,126056712452456,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,127056712452345,127056712452346,127056712452356,127056712452456,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,134056712451245,134056723452345,136056713453456,137056712453467,137056723453467,145056712562345,145056712672346,145056723452345,145123412344567,145123412363456,145123412373457,146123412363456,147056723454567,147123412344567,147123412373457,147123412373467,147123412451245,156056712452345,156056712562345,156123412373467,156123412451245,157056712452345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451245,167056712452346,167056712452356,167056712452456,167056712453456,167056712562345,167056712672345,167056723452356,167056723453456,167123412354567,167123412363456,167123412364567,167123412451245,234056712451245,234056723452345,236056713453456,237056712453467,237056723453467,245056712562345,245056712672346,245056723452345,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,247056723454567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,256056712562345,256123412372346,256123412372347,256123412372367,256123412372467,256123412373467,257123412342456,257123412342457,257123412342467,257123412342567,257123412344567,257123412354567,257123412362345,257123412362346,257123412362356,257123412362456,257123412363456,257123412372345,257123412372346,257123412372357,257123412372367,257123412372457,257123412372467,257123412373456,257123412373567,257123412374567,267056712452345,267056712452346,267056712452356,267056712452456,267056712453456,267056712562345,267056712672345,267056723452356,267056723453456,267123412354567,267123412362345,267123412362346,267123412362356,267123412362456,267123412363456,267123412364567,456123412351256,456123412352567,456123412361267,456123412362345,456123412362346,456123412362356,456123412362456,457123412342456,457123412342457,457123412342467,457123412342567,457123412351256,457123412352567,457123412361267,457123412372345,457123412372347,457123412372357,457123412372457,467123412351256,467123412352567,467123412361267,467123412372346,467123412372347,467123412372367,467123412372467,567056712452345,567123412351256,567123412352567,567123412361267,567123412362345,567123412362346,567123412362356,567123412362456,567123412372346,567123412372347,567123412372367,567123412372467,567123423452345,567123613453456,567123712453467,567123723453467,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123414574567,1234123512354567,1234123512564567,1234123513564567,1234123515674567,1234123523564567,1234123612564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123623564567,1234123623674567,1234123634564567,1234123712374567,1234123712453467,1234123712563467,1234123712674567,1234123713674567,1234123714573456,1234123714573567,1234123714574567,1234123723674567,1234123724563467,1234123734674567,1234124512451247,1234124512451567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid50 : Good values50 :=
  leaves values50 (.b (.b (.b (.b (.b (.b (.t 5671245124501234) (.b (.t 5671245126723456) (.t 5671245234501256))) (.b (.b (.t 5671245234501257) (.t 5671245234502567)) (.b (.t 5671245234512567) (.t 5671245234601267))))
  (.b (.b (.b (.t 5671245235601267) (.t 5671245245601267)) (.b (.t 5671245345601267) (.t 5671245346701237)))
  (.b (.b (.t 5671247234524567) (.t 5671256234501245)) (.b (.t 5671256234501256) (.t 5671256234501267)))))
  (.b (.b (.b (.t 5671267234501267) (.b (.t 5671267234523456) (.t 5671267234601245))) (.b (.b (.t 5671345345601236) (.t 5672345234501234)) (.b (.t 5672345234501245) (.t 5672345235601267))))
  (.b (.b (.b (.t 5672345345601267) (.t 5672345346701237)) (.b (.t 5672345456701247) (.t 12341234245602457)))
  (.b (.b (.t 12341234245702457) (.t 12341234245724567)) (.b (.t 12341234246702457) (.t 12341234256702457))))))
  (.b (.b (.b (.b (.t 12341234456701245) (.b (.t 12341234456701247) (.t 12341234456701257))) (.b (.b (.t 12341234456712457) (.t 12341235125602456)) (.b (.t 12341235125602457) (.t 12341235125602467))))
  (.b (.b (.b (.t 12341235125602567) (.t 12341235125624567)) (.b (.t 12341235256702456) (.t 12341235256702457)))
  (.b (.b (.t 12341235256702467) (.t 12341235256702567)) (.b (.t 12341235256724567) (.t 12341235456701257)))))
  (.b (.b (.b (.t 12341235456701267) (.b (.t 12341235456712356) (.t 12341235456712567))) (.b (.b (.t 12341236126702456) (.t 12341236126702457)) (.b (.t 12341236126702467) (.t 12341236126702567))))
  (.b (.b (.b (.t 12341236126724567) (.t 12341236234502456)) (.b (.t 12341236234502567) (.t 12341236234524567)))
  (.b (.b (.t 12341236234602456) (.t 12341236234602567)) (.b (.t 12341236234624567) (.t 12341236235602456)))))))
  (.b (.b (.b (.b (.b (.t 12341236235602567) (.b (.t 12341236235624567) (.t 12341236245602456))) (.b (.b (.t 12341236245602567) (.t 12341236245624567)) (.b (.t 12341236245723456) (.t 12341236246723456))))
  (.b (.b (.b (.t 12341236345601245) (.t 12341236345601246)) (.b (.t 12341236345601257) (.t 12341236345601267)))
  (.b (.b (.t 12341236345612457) (.t 12341236345612467)) (.b (.t 12341236456701267) (.t 12341236456712356)))))
  (.b (.b (.b (.t 12341236456712367) (.b (.t 12341236456723456) (.t 12341237124523456))) (.b (.b (.t 12341237124523457) (.t 12341237124523467)) (.b (.t 12341237124523567) (.t 12341237124524567))))
  (.b (.b (.b (.t 12341237124723456) (.t 12341237124723457)) (.b (.t 12341237124723467) (.t 12341237124723567)))
  (.b (.b (.t 12341237124724567) (.t 12341237234502457)) (.b (.t 12341237234602467) (.t 12341237234602567))))))
  (.b (.b (.b (.b (.t 12341237234624567) (.b (.t 12341237234702457) (.t 12341237234702467))) (.b (.b (.t 12341237234702567) (.t 12341237234724567)) (.b (.t 12341237235702457) (.t 12341237236702467))))
  (.b (.b (.b (.t 12341237236702567) (.t 12341237236724567)) (.b (.t 12341237245623467) (.t 12341237245702457)))
  (.b (.b (.t 12341237245723456) (.t 12341237245723567)) (.b (.t 12341237245724567) (.t 12341237246702467)))))
  (.b (.b (.b (.b (.t 12341237246702567) (.t 12341237246724567)) (.b (.t 12341237345601257) (.t 12341237345612457)))
  (.b (.b (.t 12341237345701245) (.t 12341237345701247)) (.b (.t 12341237346701247) (.t 12341237346701256))))
  (.b (.b (.b (.t 12341237356701257) (.t 12341237356712457)) (.b (.t 12341237456701257) (.t 12341237456712367)))
  (.b (.b (.t 12341237456712457) (.t 12341237456723467)) (.b (.t 12341245124501247) (.t 12341245124501567)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values51 : L :=
  [123045612343456,123045705670567,123045712343457,123045712343567,123045712344567,123045712351567,123045712373567,123045712672356,123046705671235,123046705671245,123046705672345,123046712343467,123046712562345,123056705671235,123056712343467,123056712353467,123056712353567,123056712451245,123056712453467,123056713453456,123056723452345,123056723453467,124045705670567,124045712341245,124045712344567,124045712351567,124045712373567,124045712672356,124046705671234,124046705671235,124046705671245,124046705672345,124046712341246,124046712562345,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712451245,124056712562345,124056712672346,124056723454567,124123412373467,124123412451245,125045712341235,125045712341257,125045712342345,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056723452345,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126046712342346,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712353456,126056712452345,126056712452346,126056712452356,126056712452456,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,134045705670567,134045712344567,134045712351567,134045712373567,134045712672356,134046705671235,134046705671245,134046705672345,134046712562345,134056712351235,134056712451245,134056723452345,135056705671235,135056712351235,136045612343456,136056713453456,137045712343457,137045712343567,137046712343467,137056712343467,137056712353467,137056712353567,137056712453467,137056723453467,145045712341245,145046705671234,145056705671234,145056705671235,145056705672345,145056712341245,145056712341256,145056712341267,145056712342345,145056712342456,145056712342467,145056712351235,145056712562345,145056712672346,145056723452345,145123412344567,145123412363456,145123412373457,146046712341246,146123412363456,147056712344567,147056712354567,147056723454567,147123412344567,147123412373457,147123412373467,147123412451245,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451245,157045712341235,157045712341245,157045712341257,157045712342345,157056712341235,157056712341245,157056712342345,157056712351235,157056712351245,157056712352345,157056712452345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451245,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341246,167046712341267,167046712342346,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712352345,167056712353456,167056712452346,167056712452356,167056712452456,167056712453456,167056712562345,167056712672345,167056723452356,167056723453456,167123412354567,167123412363456,167123412364567,167123412451245,234045705670567,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046705672345,234046712562345,234056705671235,234056712354567,234056712451245,234056723452345,236045612343456,236045712343456,236056712353456,236056713453456,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237056723453467,245045612342467,245045712341245,245046705671234,245056705671234,245056705672345,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245056723452345,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,247045712344567,247056712344567,247056723454567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,256045612342345,256045612342467,256045705671234,256045712342567,256046712341245,256056712341256,256056712562345,256123412372346,256123412372347,256123412372367,256123412372467,256123412373467,257045612342345,257045705671234,257045712341235,257045712341245,257045712341257,257045712342345,257045712342567,257046712341235,257046712342345,257056712341235,257056712342345,257123412342456,257123412342457,257123412342467,257123412342567,257123412344567,257123412354567,257123412362345,257123412362346,257123412362356,257123412362456,257123412363456,257123412372345,257123412372346,257123412372357,257123412372367,257123412372457,257123412372467,257123412373456,257123412373567,257123412374567,267045612342345,267045705671234,267045712341235,267045712341236,267045712341256,267045712342356,267045712342567,267045712343456,267046712341235,267046712341236,267046712341246,267046712341267,267046712342345,267046712342346,267056712341235,267056712341236,267056712341256,267056712341267,267056712342356,267056712343456,267056712452345,267056712452346,267056712452356,267056712452456,267056712453456,267056712562345,267056712672345,267056723452356,267056723453456,267123412354567,267123412362345,267123412362346,267123412362356,267123412362456,267123412363456,267123412364567,345056705671235,345056712351235,347045712344567,347056712354567,367045712343456,367056712353456,456045612342467,456056712342345,456123412351256,456123412352567,456123412361267,456123412362345,456123412362346,456123412362356,456123412362456,456123412363456,456123423452567,456123424562467,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,467123414561456,467123423452567,467123424562456,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,567123412672456,567123423452345,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123723452346,567123723452347,567123723452367,567123723452467,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123414574567,1234123512354567,1234123512564567,1234123513564567,1234123515674567,1234123523564567,1234123612564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123623564567,1234123623674567,1234123634564567,1234123712374567,1234123712453467,1234123712563467,1234123712674567,1234123713674567,1234123714573456,1234123714573567,1234123714574567,1234123723674567,1234123724563467,1234123734674567,1234124512451247,1234124512451567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid51 : Good values51 :=
  branches values49 values50 values51 valid49 valid50 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values52 : L :=
  [123034505670567,123034505671235,123034704574567,123034705674567,123034712374567,123036704573456,123036705673456,123036712373456,123036734564567,123045604560467,123045605671235,123045605671245,123045605672345,123045612343456,123045705670567,123045712343457,123045712343567,123045712344567,123045712351567,123045712373567,123045712672356,123046705671235,123046705671245,123046705672345,123046712343467,123046712562345,123056705671235,123056712343467,123056712353467,123056712353567,123056712451245,123056712453467,123056713453456,123056723452345,123056723453467,124024712344567,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045604560467,124045605671234,124045605671235,124045605671245,124045605672345,124045612341245,124045705670567,124045712341245,124045712344567,124045712351567,124045712373567,124045712672356,124046705671234,124046705671235,124046705671245,124046705672345,124046712341246,124046712562345,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712451245,124056712562345,124056712672346,124056723454567,124123412373467,124123412451245,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025712341245,125026712342356,125026712353456,125026712452346,125034505670567,125034505671235,125034705674567,125034712344567,125034712354567,125036705673456,125036712343456,125045605671234,125045612341235,125045612341256,125045612342345,125045712341235,125045712341257,125045712342345,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056723452345,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126034712354567,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126046712342346,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712353456,126056712452345,126056712452346,126056712452356,126056712452456,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127034712374567,127036712373456,127036734564567,127045612341236,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,134034704574567,134036704573456,134045604560467,134045605671235,134045605671245,134045605672345,134045705670567,134045712344567,134045712351567,134045712373567,134045712672356,134046705671235,134046705671245,134046705672345,134046712562345,134056712351235,134056712451245,134056723452345,135034505670567,135034505671235,135034705674567,135036705673456,135056705671235,135056712351235,136045612343456,136056713453456,137034712374567,137036712373456,137036734564567,137045712343457,137045712343567,137046712343467,137056712343467,137056712353467,137056712353567,137056712453467,137056723453467,145026712342356,145034712344567,145036712343456,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705672345,145056712341245,145056712341256,145056712341267,145056712342345,145056712342456,145056712342467,145056712351235,145056712562345,145056712672346,145056723452345,145123412344567,145123412363456,145123412373457,146046712341246,146123412363456,147024712344567,147056712344567,147056712354567,147056723454567,147123412344567,147123412373457,147123412373467,147123412451245,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156026712452346,156034712354567,156045612341235,156045612341245,156045612341256,156045612342345,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451245,157025704571234,157025712341245,157045712341235,157045712341245,157045712341257,157045712342345,157056712341235,157056712341245,157056712342345,157056712351235,157056712351245,157056712352345,157056712452345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451245,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167025712562345,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341246,167046712341267,167046712342346,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712352345,167056712353456,167056712452346,167056712452356,167056712452456,167056712453456,167056712562345,167056712672345,167056723452356,167056723453456,167123412354567,167123412363456,167123412364567,167123412451245,234025612354567,234034704574567,234036704573456,234045604560467,234045605671235,234045605671245,234045605672345,234045705670567,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046705672345,234046712562345,234056705671235,234056712354567,234056712451245,234056723452345,235034505670567,235034505671235,235034705674567,235036705673456,236045612343456,236045712343456,236056712353456,236056713453456,237025612354567,237034712374567,237036712373456,237036734564567,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237056723453467,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056705672345,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245056723452345,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025623454567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247026723464567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247056723454567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412452457,247123412472457,247123412474567,247123412564567,247123412572457,247123412674567,247123414572457,247123424562456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,247125623454567,247126723464567,256025605672345,256026702672345,256026723452356,256026723453456,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,267026705672345,267056723452356,267056723453456,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,347123412454567,347123512564567,347123712374567,367123412453456,367123712373456,367123734564567,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345,456123423452567,456123424562467,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,467123414561456,467123423452567,467123424562456,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,567123412672456,567123423452345,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123723452346,567123723452347,567123723452367,567123723452467,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123414574567,1234123512354567,1234123512564567,1234123513564567,1234123515674567,1234123523564567,1234123612564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123623564567,1234123623674567,1234123634564567,1234123712374567,1234123712453467,1234123712563467,1234123712674567,1234123713674567,1234123714573456,1234123714573567,1234123714574567,1234123723674567,1234123724563467,1234123734674567,1234124512451247,1234124512451567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid52 : Good values52 :=
  branches values48 values51 values52 valid48 valid51 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values53 : L :=
  [123123412453467,123123412563467,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,137123412453467,137123412563467,145123412451567,145123412454567,146123412562345,147123412451567,147123412454567,147123412471247,147123412474567,147123412561256,147123412564567,147123412572345,147123412671267,147123412672346,147123412672456,156123412451256,156123412451567,156123412452345,156123412474567,156123412564567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,167123412451267,167123412451567,167123412452346,167123412452467,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,234123412454567,236123412453456,237123412453456,237123412453467,237123412454567,237123412563467,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,246123412461267,246123412671267,246123412672346,247123412451267,247123412452567,247123412461267,247123412471247,247123412474567,247123412561267,247123412564567,247123412571257,247123412672456,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412672456,347123412454567,367123412453456,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,1234123412454567,1234123512454567,1234123512564567,1234123612564567,1234123712453467,1234123712563467,1234124512451247,1234124512454567,1234124512673456,1234124513454567,1234124514561567,1234124514671567,1234124515671567,1234124515672345,1234124523454567,1234124523474567,1234124523673456,1234124712673456,1234124712674567,1234124714571457,1234124714574567,1234124715671567,1234124715672345,1234124723452567,1234124724562456,1234124724564567,1234124724672467,1234124724674567,1234125612564567,1234125612672457,1234125613564567,1234125614672345,1234125615672457,1234125623452456,1234125623452467,1234125623564567,1234125624572567,1234125712672457,1234125715671567,1234125715672457,1234125723452456,1234125723452467,1234125723454567,1234125724572567,1234125725672567,1234126712672457,1234126712674567,1234126714572356,1234126723452345,1234126723452457,1234126723452467,1234126723453456,1234126723454567,1234126723462346,1234126723462457,1234126723463456,1234126723464567,1234126723562356,1234126723562456,1234126723562457,1234126723563456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid53 : Good values53 :=
  leaves values53 (.b (.b (.b (.b (.b (.b (.t 12341245124502456) (.b (.t 12341245124502457) (.t 12341245124502467))) (.b (.b (.t 12341245124502567) (.t 12341245124524567)) (.b (.t 12341245124712457) (.t 12341245125601256))))
  (.b (.b (.b (.t 12341245125612567) (.t 12341245125701257)) (.b (.t 12341245125702456) (.t 12341245125702457)))
  (.b (.b (.t 12341245125702467) (.t 12341245125702567)) (.b (.t 12341245125712567) (.t 12341245125724567)))))
  (.b (.b (.b (.t 12341245126701267) (.b (.t 12341245126702456) (.t 12341245126702467))) (.b (.b (.t 12341245126712567) (.t 12341245126723456)) (.b (.t 12341245156701456) (.t 12341245156701467))))
  (.b (.b (.b (.t 12341245156712567) (.t 12341245234501256)) (.b (.t 12341245234501257) (.t 12341245234502567)))
  (.b (.b (.t 12341245234512567) (.t 12341245234601267)) (.b (.t 12341245245602567) (.t 12341245246701267))))))
  (.b (.b (.b (.b (.t 12341245246702567) (.b (.t 12341245256702456) (.t 12341245256702467))) (.b (.b (.t 12341245256702567) (.t 12341245256712567)) (.b (.t 12341245345602367) (.t 12341245346701237))))
  (.b (.b (.b (.t 12341245456701245) (.t 12341245456701247)) (.b (.t 12341245456701257) (.t 12341245456702347)))
  (.b (.b (.t 12341245456712345) (.t 12341246126702467)) (.b (.t 12341246246701267) (.t 12341247124701247)))))
  (.b (.b (.b (.t 12341247124712457) (.b (.t 12341247125612567) (.t 12341247125712457))) (.b (.b (.t 12341247125712567) (.t 12341247126712567)) (.b (.t 12341247126723456) (.t 12341247145712457))))
  (.b (.b (.b (.t 12341247156712567) (.t 12341247234512567)) (.b (.t 12341247245602567) (.t 12341247245624567)))
  (.b (.b (.t 12341247245702567) (.t 12341247245712457)) (.b (.t 12341247245724567) (.t 12341247246702567)))))))
  (.b (.b (.b (.b (.b (.t 12341247246724567) (.b (.t 12341247256702567) (.t 12341247256712567))) (.b (.b (.t 12341247456701247) (.t 12341247456701256)) (.b (.t 12341247456701257) (.t 12341247456701267))))
  (.b (.b (.b (.t 12341247456712457) (.t 12341256125601247)) (.b (.t 12341256125601257) (.t 12341256125602456)))
  (.b (.b (.t 12341256125602467) (.t 12341256125602567)) (.b (.t 12341256125624567) (.t 12341256125712567)))))
  (.b (.b (.b (.t 12341256126702457) (.b (.t 12341256126702567) (.t 12341256126723456))) (.b (.b (.t 12341256126724567) (.t 12341256234501246)) (.b (.t 12341256234502456) (.t 12341256234512467))))
  (.b (.b (.b (.t 12341256234601267) (.t 12341256235601267)) (.b (.t 12341256245712567) (.t 12341256246701267)))
  (.b (.b (.t 12341256345601267) (.t 12341256346701237)) (.b (.t 12341256456701247) (.t 12341256456701256))))))
  (.b (.b (.b (.b (.t 12341256456701267) (.b (.t 12341256456712356) (.t 12341257125701257))) (.b (.b (.t 12341257125702457) (.t 12341257125712567)) (.b (.t 12341257126712567) (.t 12341257156712567))))
  (.b (.b (.b (.t 12341257234501247) (.t 12341257234502457)) (.b (.t 12341257234502567) (.t 12341257234524567)))
  (.b (.b (.t 12341257245712567) (.t 12341257256712567)) (.b (.t 12341267126701247) (.t 12341267126701257)))))
  (.b (.b (.b (.b (.t 12341267126702467) (.t 12341267126702567)) (.b (.t 12341267126724567) (.t 12341267234502567)))
  (.b (.b (.t 12341267234523456) (.t 12341267234524567)) (.b (.t 12341267234601247) (.t 12341267234602467))))
  (.b (.b (.b (.t 12341267234602567) (.t 12341267234623456)) (.b (.t 12341267234624567) (.t 12341267235601257)))
  (.b (.b (.t 12341267235612457) (.t 12341267235623456)) (.b (.t 12341267245601247) (.t 12341267245601267)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values54 : L :=
  [123123424563467,123123512354567,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,127123412673456,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,134123512354567,137123424563467,146123414561456,147123412674567,147123414561456,147123414571457,147123423452567,147123423474567,147123423673456,147123424562456,147123424564567,147123424672467,147123424674567,156123415672345,156123423452345,156123512351345,156123512363456,156123512373467,156123512373567,156123512474567,157123412673456,157123423452345,157123423454567,157123423474567,157123423673456,157123425672567,157123512351345,157123512363456,157123512373456,157123512373457,157123512374567,157123512474567,167123412674567,167123414561456,167123415672345,167123423462346,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512563456,234123512354567,234123512564567,237123424563467,237123512564567,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246123424562456,246123424562467,247123412674567,247123414571457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,267123412672456,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,347123512564567,456123423452567,456123424562467,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123414561456,467123423452567,467123424562456,567123412672456,567123423452345,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,1234123512354567,1234123513564567,1234123523564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123615673456,1234123623564567,1234123623674567,1234123634564567,1234123712674567,1234123713674567,1234123714573456,1234123714673456,1234123715673456,1234123723674567,1234123724563467,1234123734564567,1234124512673456,1234124515671567,1234124515672345,1234124523673456,1234124712673456,1234124712674567,1234124714571457,1234124715671567,1234124715672345,1234124723452567,1234124723474567,1234124724562456,1234124724564567,1234124724672467,1234124724674567,1234125612672457,1234125613564567,1234125615672457,1234125623452456,1234125623452467,1234125623474567,1234125623564567,1234125624572567,1234125712672457,1234125715671567,1234125715672457,1234125723452456,1234125723452467,1234125723454567,1234125724572567,1234125725672567,1234126712672457,1234126714673456,1234126715673456,1234126723452345,1234126723452457,1234126723452467,1234126723453456,1234126723454567,1234126723462346,1234126723462457,1234126723463456,1234126723464567,1234126723474567,1234126723562356,1234126723562456,1234126723562457,1234126723563456,1234126734564567,1234135613564567,1234136713674567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634674567,1234345734674567,1234346734674567,1234346735674567,1234346745674567,1235123513451567,1235123615673456,1235123715673456,1235123715673457,1235123715674567,1235124715674567,1235125612673456,1235125623474567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid54 : Good values54 :=
  leaves values54 (.b (.b (.b (.b (.b (.b (.t 12341267245602567) (.b (.t 12341267245623456) (.t 12341267245624567))) (.b (.b (.t 12341267245712567) (.t 12341267245723456)) (.b (.t 12341267345601257) (.t 12341267345612457))))
  (.b (.b (.b (.t 12341267345623456) (.t 12341267456701247)) (.b (.t 12341267456701267) (.t 12341267456712367)))
  (.b (.b (.t 12341267456723456) (.t 12341356456712356)) (.b (.t 12341367345614567) (.t 12341367456712367)))))
  (.b (.b (.b (.t 12341456145601467) (.b (.t 12341457145701247) (.t 12341457345612367))) (.b (.b (.t 12341467345612367) (.t 12341567156712457)) (.b (.t 12341567234501256) (.t 12341567234501267))))
  (.b (.b (.b (.t 12341567234512456) (.t 12341567234512467)) (.b (.t 12341567245712567) (.t 12341567345612367)))
  (.b (.b (.t 12342345234501267) (.t 12342345234501567)) (.b (.t 12342345236702457) (.t 12342345245612567))))))
  (.b (.b (.b (.b (.t 12342345246712567) (.b (.t 12342345256701247) (.t 12342345256702456))) (.b (.b (.t 12342345256702467) (.t 12342345456701257)) (.b (.t 12342346234601267) (.t 12342346236702457))))
  (.b (.b (.b (.t 12342346245601267) (.t 12342347245602457)) (.b (.t 12342347245702457) (.t 12342347245724567)))
  (.b (.b (.t 12342347246702457) (.t 12342347256702457)) (.b (.t 12342347456701247) (.t 12342347456701257)))))
  (.b (.b (.b (.t 12342347456712567) (.b (.t 12342347456723457) (.t 12342347456723567))) (.b (.b (.t 12342356235601267) (.t 12342356236702457)) (.b (.t 12342356456701267) (.t 12342356456712356))))
  (.b (.b (.b (.t 12342356456723456) (.t 12342367245602457)) (.b (.t 12342367245723456) (.t 12342367345601247)))
  (.b (.b (.t 12342367345601257) (.t 12342367345612457)) (.b (.t 12342367456712367) (.t 12342456245601247)))))))
  (.b (.b (.b (.b (.b (.t 12342456245602467) (.b (.t 12342456246701267) (.t 12342456246702456))) (.b (.b (.t 12342456346701237) (.t 12342456456701247)) (.b (.t 12342457256712567) (.t 12342467246701247))))
  (.b (.b (.b (.t 12342467456701247) (.t 12342567256701257)) (.b (.t 12342567256702457) (.t 12343456345601267)))
  (.b (.b (.t 12343456456701267) (.t 12343456456712367)) (.b (.t 12343467456734567) (.t 12351235134501567)))))
  (.b (.b (.b (.t 12351235456701234) (.b (.t 12351236234502567) (.t 12351236234602567))) (.b (.b (.t 12351236235602567) (.t 12351236245602567)) (.b (.t 12351236256723456) (.t 12351236345601256))))
  (.b (.b (.b (.t 12351236345601257) (.t 12351236345601267)) (.b (.t 12351236345612567) (.t 12351237125623456)))
  (.b (.b (.t 12351237125623457) (.t 12351237125623467)) (.b (.t 12351237125623567) (.t 12351237125624567))))))
  (.b (.b (.b (.b (.t 12351237234602567) (.b (.t 12351237234702567) (.t 12351237235602567))) (.b (.b (.t 12351237235702567) (.t 12351237246702567)) (.b (.t 12351237256702567) (.t 12351237256723456))))
  (.b (.b (.b (.t 12351237256723457) (.t 12351237256724567)) (.b (.t 12351237345601257) (.t 12351237345601267)))
  (.b (.b (.t 12351237345612567) (.t 12351237345701257)) (.b (.t 12351237345701267) (.t 12351237345712567)))))
  (.b (.b (.b (.b (.t 12351237346701256) (.t 12351237356701256)) (.b (.t 12351237456701257) (.t 12351237456701267)))
  (.b (.b (.t 12351237456712567) (.t 12351247245602567)) (.b (.t 12351247245702567) (.t 12351247246702567))))
  (.b (.b (.b (.t 12351247256702567) (.t 12351247256724567)) (.b (.t 12351247456701256) (.t 12351247456701257)))
  (.b (.b (.t 12351247456701267) (.t 12351247456712567)) (.b (.t 12351256345601267) (.t 12351256456702347)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values55 : L :=
  [123123412453467,123123412563467,123123424563467,123123512354567,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,134123512354567,137123412453467,137123412563467,137123424563467,145123412451567,145123412454567,146123412562345,146123414561456,147123412451567,147123412454567,147123412471247,147123412474567,147123412561256,147123412564567,147123412572345,147123412671267,147123412672346,147123412672456,147123412674567,147123414561456,147123414571457,147123423452567,147123423474567,147123423673456,147123424562456,147123424564567,147123424672467,147123424674567,156123412451256,156123412451567,156123412452345,156123412474567,156123412564567,156123415672345,156123423452345,156123512351345,156123512363456,156123512373467,156123512373567,156123512474567,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423452345,157123423454567,157123423474567,157123423673456,157123425672567,157123512351345,157123512363456,157123512373456,157123512373457,157123512374567,157123512474567,167123412451267,167123412451567,167123412452346,167123412452467,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123414561456,167123415672345,167123423462346,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512563456,234123412454567,234123512354567,234123512564567,236123412453456,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247123412451267,247123412452567,247123412461267,247123412471247,247123412474567,247123412561267,247123412564567,247123412571257,247123412672456,247123412674567,247123414571457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,347123412454567,347123512564567,367123412453456,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345,456123423452567,456123424562467,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,467123414561456,467123423452567,467123424562456,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,567123412672456,567123423452345,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,1234123412454567,1234123512354567,1234123512454567,1234123512564567,1234123513564567,1234123523564567,1234123612564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123615673456,1234123623564567,1234123623674567,1234123634564567,1234123712453467,1234123712563467,1234123712674567,1234123713674567,1234123714573456,1234123714673456,1234123715673456,1234123723674567,1234123724563467,1234123734564567,1234124512451247,1234124512454567,1234124513454567,1234124514561567,1234124514671567,1234124523454567,1234124523474567,1234124714574567,1234124723474567,1234125612564567,1234125614672345,1234125623474567,1234126712674567,1234126714572356,1234126714673456,1234126715673456,1234126723474567,1234126734564567,1234135613564567,1234136713674567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634674567,1234345734674567,1234346734674567,1234346735674567,1234346745674567,1235123513451567,1235123615673456,1235123715673456,1235123715673457,1235123715674567,1235124715674567,1235125612673456,1235125623474567]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid55 : Good values55 :=
  branches values53 values54 values55 valid53 valid54 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values56 : L :=
  [123123515673457,123123612363456,123123712373456,123123712374567,124123712374567,125123512673456,125123523474567,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453457,125123723453467,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123623563456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,136123612363456,137123515673457,137123712373456,137123712374567,147123712374567,156123513451567,156123523673456,156123612453456,156123623453456,156123712453467,156123723453467,157123512673456,157123513451567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453457,157123712453567,157123712454567,157123723453456,157123723453457,167123512673456,167123513451567,167123523474567,167123523673456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712563456,167123712563457,167123712563467,167123712563567,167123712564567,234123712374567,236123612363456,236123712373456,237123515673457,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,347123712374567,367123712373456,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123723452346,567123723452347,567123723452367,567123723452467,1234123515674567,1234123634564567,1234123712374567,1235123715673457,1235123715674567,1235124715674567,1235125612673456,1235125623474567,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236134734564567,1236136713673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237124515673467,1237125623453467,1237125723453467,1237125723453567,1237125723454567,1237126723453467,1237126723463467,1237126723563456,1237126723563457,1237126723563567,1237126723564567,1237126724563467,1237126734563467,1237234525673467]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid56 : Good values56 :=
  leaves values56 (.b (.b (.b (.b (.b (.b (.t 12351267234502567) (.b (.t 12351267234602567) (.t 12351267235602567))) (.b (.b (.t 12351267245602567) (.t 12351267256723456)) (.b (.t 12351267345601257) (.t 12351267345601267))))
  (.b (.b (.b (.t 12351267345612567) (.t 12351345156701567)) (.b (.t 12351567345701237) (.t 12351567456712347)))
  (.b (.b (.t 12352345236702567) (.t 12352346236702567)) (.b (.t 12352347245602567) (.t 12352347245702567)))))
  (.b (.b (.b (.t 12352347246702567) (.b (.t 12352347256702567) (.t 12352347256724567))) (.b (.b (.t 12352347456701257) (.t 12352347456701267)) (.b (.t 12352347456712567) (.t 12352356236702567))))
  (.b (.b (.b (.t 12352367245602567) (.t 12352367256723456)) (.b (.t 12352367345601256) (.t 12352367345601257)))
  (.b (.b (.t 12352367345601267) (.t 12352367345612567)) (.b (.t 12361236345601236) (.t 12361236345612367))))))
  (.b (.b (.b (.b (.t 12361237126723456) (.b (.t 12361237126723457) (.t 12361237126723467))) (.b (.b (.t 12361237126723567) (.t 12361237126724567)) (.b (.t 12361237345601267) (.t 12361237345612367))))
  (.b (.b (.b (.t 12361237345701267) (.t 12361237346701267)) (.b (.t 12361237356701267) (.t 12361237456701267)))
  (.b (.b (.t 12361245234502567) (.t 12361245234602567)) (.b (.t 12361245235602567) (.t 12361245245602567)))))
  (.b (.b (.b (.t 12361245256723456) (.b (.t 12361245345601256) (.t 12361245345601257))) (.b (.b (.t 12361245345601267) (.t 12361245345612567)) (.b (.t 12361267345612367) (.t 12361267345623456))))
  (.b (.b (.b (.t 12361367345612367) (.t 12362345234502567)) (.b (.t 12362345234602567) (.t 12362345235602567)))
  (.b (.b (.t 12362345245602567) (.t 12362345256723456)) (.b (.t 12362345345601256) (.t 12362345345601257)))))))
  (.b (.b (.b (.b (.b (.t 12362345345612567) (.b (.t 12362346345601267) (.t 12362356345601267))) (.b (.b (.t 12362367345612367) (.t 12362456345601267)) (.b (.t 12363456345601267) (.t 12363456456712347))))
  (.b (.b (.b (.t 12371237345601237) (.t 12371237345601267)) (.b (.t 12371237345602367) (.t 12371237345612367)))
  (.b (.b (.t 12371237456701237) (.t 12371237456701247)) (.b (.t 12371237456702347) (.t 12371237456712347)))))
  (.b (.b (.b (.t 12371245125723456) (.b (.t 12371245125723457) (.t 12371245125723467))) (.b (.b (.t 12371245125723567) (.t 12371245125724567)) (.b (.t 12371245234602567) (.t 12371245234702567))))
  (.b (.b (.b (.t 12371245236702567) (.t 12371245246702567)) (.b (.t 12371245256723467) (.t 12371245345601257)))
  (.b (.b (.t 12371245345701257) (.t 12371245346701256)) (.b (.t 12371245346701267) (.t 12371245346712567))))))
  (.b (.b (.b (.b (.t 12371245356701257) (.b (.t 12371245456701257) (.t 12371256126723456))) (.b (.b (.t 12371256126723457) (.t 12371256126723467)) (.b (.t 12371256126723567) (.t 12371256126724567))))
  (.b (.b (.b (.t 12371256345601267) (.t 12371256345701267)) (.b (.t 12371256346701267) (.t 12371256356701267)))
  (.b (.b (.t 12371256456701267) (.t 12371257234523456)) (.b (.t 12371257234523457) (.t 12371257234523467)))))
  (.b (.b (.b (.b (.t 12371257234523567) (.t 12371257234524567)) (.b (.t 12371267235623456) (.t 12371267235623457)))
  (.b (.b (.t 12371267235623467) (.t 12371267235623567)) (.b (.t 12371267235624567) (.t 12371267346723456))))
  (.b (.b (.b (.t 12372345234602567) (.t 12372345234702567)) (.b (.t 12372345236702567) (.t 12372345246702567)))
  (.b (.b (.t 12372345256723467) (.t 12372345345601257)) (.b (.t 12372345345701257) (.t 12372345346701256)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values57 : L :=
  [123123734563467,123123734564567,123123734573567,123123734674567,123124512454567,123125623453467,123126723563457,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523454567,123236734563467,123345634564567,123345634673467,123345645674567,123345734573567,123346734674567,123346745674567,123456745674567,124124512454567,124125623454567,124126723464567,124135613564567,124136713674567,124234523454567,124234723474567,124345634564567,124346734674567,124456745674567,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126123723463467,126123723563456,126123723563457,126123723563567,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124724564567,126124734564567,126125623452346,126125623452356,126125623452456,126125623452567,126125623453456,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126723452356,126126723453456,126134734564567,126136713673456,126234523562356,126234534563456,126234623462456,126234723564567,126234734564567,126235623673456,126235634563456,126236723673456,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723564567,127124724564567,127124734564567,127125623452346,127125623452356,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127126723464567,127126723563457,127126734563467,127134734674567,127234523474567,127234523562356,127234523673456,127234525672567,127234534563456,127234623462456,127234723474567,127234723564567,127234734564567,127235623673456,127235634563456,127236723673456,127236734563467,127345634673467,127345645674567,127345734573567,127346745674567,134124512454567,134135613564567,134136713674567,134234523454567,134345634564567,134346734674567,134456745674567,136134734564567,136136713673456,137123734563467,137123734564567,137123734573567,137123734674567,137125623453467,137126723563457,137126734563467,137134734674567,137236734563467,137345634673467,137345645674567,137345734573567,137346745674567,147125623454567,147126723464567,147234723474567,156124512562345,156124515672345,156124523452345,156124723454567,156125612562345,157123723453567,157123723454567,157124512562345,157124512672345,157124512672356,157124512672456,157124512673456,157124515672345,157124523452345,157124723454567,157125612562345,157126712672345,157126723452356,157126723453456,157234523474567,157234523673456,157234525672567,167123723463467,167123723563456,167123723563457,167123723563567,167123723564567,167123724563467,167123734563467,167123734564567,167124512562356,167124512562456,167124512563456,167124512672346,167124515672345,167124523462346,167124523562356,167124524562456,167124534563456,167124723464567,167124723564567,167124724564567,167124734564567,167125612562345,167125623452346,167125623452356,167125623452456,167125623452567,167125623453456,167125623462346,167125623562356,167125624562456,167125634563456,167126712672345,167126723452356,167126723453456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234124512454567,234135613564567,234136713674567,234234523454567,234345634564567,234346734674567,234456745674567,236123734564567,236134734564567,236136713673456,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237236734563467,237345634673467,237345645674567,237345734573567,237346745674567,247125623454567,247126723464567,247234723474567,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,257234523474567,257234523673456,257234525672567,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,367123734564567,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123734674567,1234124512454567,1234135613564567,1234136713674567,1234234523454567,1234345634564567,1234346734674567,1234456745674567,1236134734564567,1236136713673456,1237123734563467,1237123734564567,1237123734573567,1237124734674567,1237125723453467,1237125723453567,1237125723454567,1237126723453467,1237126723463467,1237126723563456,1237126723563567,1237126723564567,1237126724563467,1237126734564567,1237156723453467,1237234525673467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid57 : Good values57 :=
  leaves values57 (.b (.b (.b (.b (.b (.b (.t 12372345346712567) (.b (.t 12372345356701257) (.t 12372345456701257))) (.b (.b (.t 12372346346701267) (.t 12372356345601267)) (.b (.t 12372356345701267) (.t 12372356356701267))))
  (.b (.b (.b (.t 12372356456701267) (.t 12372456346701267)) (.b (.t 12373456346701237) (.t 12373456346701267)))
  (.b (.b (.t 12373456456701237) (.t 12373456456701267)) (.b (.t 12373456456702367) (.t 12373457356701237)))))
  (.b (.b (.b (.t 12373467456701237) (.b (.t 12373467456712347) (.t 12451245456701234))) (.b (.b (.t 12451256126723456) (.t 12451256234501267)) (.b (.t 12451256234501567) (.t 12451256235601267))))
  (.b (.b (.b (.t 12451256245601267) (.t 12451256345601267)) (.b (.t 12451257126723456) (.t 12451267234501257)))
  (.b (.b (.t 12451267234523456) (.t 12451267234601267)) (.b (.t 12451267234602567) (.t 12451267234612567))))))
  (.b (.b (.b (.b (.t 12451267234623456) (.b (.t 12451267235601257) (.t 12451267235623456))) (.b (.b (.t 12451267245601257) (.t 12451267245623456)) (.b (.t 12451267345601257) (.t 12451267345623456))))
  (.b (.b (.b (.t 12451567234501567) (.t 12452345234501267)) (.b (.t 12452345234501567) (.t 12452346234601267)))
  (.b (.b (.t 12452356235601267) (.t 12452456245601267)) (.b (.t 12453456345601267) (.t 12471267456723456)))))
  (.b (.b (.b (.t 12472345245602567) (.b (.t 12472345245702567) (.t 12472345246702567))) (.b (.b (.t 12472345256702567) (.t 12472345256724567)) (.b (.t 12472345456701256) (.t 12472345456701257))))
  (.b (.b (.b (.t 12472345456712567) (.t 12472346456701267)) (.b (.t 12472356456701267) (.t 12472456456701267)))
  (.b (.b (.t 12473456456701267) (.t 12561256234501256)) (.b (.t 12561256234501257) (.t 12561256234501267)))))))
  (.b (.b (.b (.b (.b (.t 12561256234502567) (.b (.t 12561256234512567) (.t 12561267234502567))) (.b (.b (.t 12561267234623456) (.t 12561267235623456)) (.b (.t 12561267245623456) (.t 12561267345623456))))
  (.b (.b (.b (.t 12562345234601267) (.t 12562345235601267)) (.b (.t 12562345245601267) (.t 12562345256701267)))
  (.b (.b (.t 12562345345601267) (.t 12562345346701237)) (.b (.t 12562345456701247) (.t 12562346234601267)))))
  (.b (.b (.b (.t 12562356235601267) (.b (.t 12562456245601267) (.t 12563456345601267))) (.b (.b (.t 12671267234501257) (.t 12671267234501267)) (.b (.t 12671267234502567) (.t 12671267234512567))))
  (.b (.b (.b (.t 12672345234502567) (.t 12672345234602567)) (.b (.t 12672345235601257) (.t 12672345235601267)))
  (.b (.b (.t 12672345235612567) (.t 12672345245602567)) (.b (.t 12672345256723456) (.t 12672345345601257))))))
  (.b (.b (.b (.b (.t 12672345345601267) (.b (.t 12672345345612567) (.t 12672346456701247))) (.b (.b (.t 12672356345701237) (.t 12673456346701237)) (.b (.t 13473456456701236) (.t 13473467456701237))))
  (.b (.b (.b (.t 13561356456701234) (.t 13671367345601236)) (.b (.t 13671367456701234) (.t 23452345456701234)))
  (.b (.b (.t 23452347456701257) (.t 23452356235601267)) (.b (.t 23452367345601257) (.t 23452567256701257)))))
  (.b (.b (.b (.b (.t 23453456345601267) (.t 23462346245601267)) (.b (.t 23472347456701247) (.t 23472356456701267)))
  (.b (.b (.t 23473456456701267) (.t 23562367345601267)) (.b (.t 23563456345601267) (.t 23672367345601267))))
  (.b (.b (.b (.t 23673456346701237) (.t 34563456456701234)) (.b (.t 34563467346701237) (.t 34564567456701237)))
  (.b (.b (.t 34573457356701237) (.t 34673467456701234)) (.b (.t 34674567456701237) (.t 45674567456701234)))))))) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values58 : L :=
  [123123515673457,123123612363456,123123712373456,123123712374567,123123734563467,123123734564567,123123734573567,123123734674567,123124512454567,123125623453467,123126723563457,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523454567,123236734563467,123345634564567,123345634673467,123345645674567,123345734573567,123346734674567,123346745674567,123456745674567,124123712374567,124124512454567,124125623454567,124126723464567,124135613564567,124136713674567,124234523454567,124234723474567,124345634564567,124346734674567,124456745674567,125123512673456,125123523474567,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453457,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123623563456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723463467,126123723563456,126123723563457,126123723563567,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124724564567,126124734564567,126125623452346,126125623452356,126125623452456,126125623452567,126125623453456,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126723452356,126126723453456,126134734564567,126136713673456,126234523562356,126234534563456,126234623462456,126234723564567,126234734564567,126235623673456,126235634563456,126236723673456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723564567,127124724564567,127124734564567,127125623452346,127125623452356,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127126723464567,127126723563457,127126734563467,127134734674567,127234523474567,127234523562356,127234523673456,127234525672567,127234534563456,127234623462456,127234723474567,127234723564567,127234734564567,127235623673456,127235634563456,127236723673456,127236734563467,127345634673467,127345645674567,127345734573567,127346745674567,134124512454567,134135613564567,134136713674567,134234523454567,134345634564567,134346734674567,134456745674567,136123612363456,136134734564567,136136713673456,137123515673457,137123712373456,137123712374567,137123734563467,137123734564567,137123734573567,137123734674567,137125623453467,137126723563457,137126734563467,137134734674567,137236734563467,137345634673467,137345645674567,137345734573567,137346745674567,147123712374567,147125623454567,147126723464567,147234723474567,156123513451567,156123523673456,156123612453456,156123623453456,156123712453467,156123723453467,156124512562345,156124515672345,156124523452345,156124723454567,156125612562345,157123512673456,157123513451567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453457,157123712453567,157123712454567,157123723453456,157123723453457,157123723453567,157123723454567,157124512562345,157124512672345,157124512672356,157124512672456,157124512673456,157124515672345,157124523452345,157124723454567,157125612562345,157126712672345,157126723452356,157126723453456,157234523474567,157234523673456,157234525672567,167123512673456,167123513451567,167123523474567,167123523673456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712563456,167123712563457,167123712563467,167123712563567,167123712564567,167123723463467,167123723563456,167123723563457,167123723563567,167123723564567,167123724563467,167123734563467,167123734564567,167124512562356,167124512562456,167124512563456,167124512672346,167124515672345,167124523462346,167124523562356,167124524562456,167124534563456,167124723464567,167124723564567,167124724564567,167124734564567,167125612562345,167125623452346,167125623452356,167125623452456,167125623452567,167125623453456,167125623462346,167125623562356,167125624562456,167125634563456,167126712672345,167126723452356,167126723453456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234123712374567,234124512454567,234135613564567,234136713674567,234234523454567,234345634564567,234346734674567,234456745674567,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237236734563467,237345634673467,237345645674567,237345734573567,237346745674567,247125623454567,247126723464567,247234723474567,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,257234523474567,257234523673456,257234525672567,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,347123712374567,367123712373456,367123734564567,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123723452346,567123723452347,567123723452367,567123723452467,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123515674567,1234123634564567,1234123712374567,1234123734674567,1234124512454567,1234135613564567,1234136713674567,1234234523454567,1234345634564567,1234346734674567,1234456745674567,1235123715673457,1235123715674567,1235124715674567,1235125612673456,1235125623474567,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237123734563467,1237123734564567,1237123734573567,1237124515673467,1237124734674567,1237125623453467,1237126723563457,1237126734563467,1237126734564567,1237156723453467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid58 : Good values58 :=
  branches values56 values57 values58 valid56 valid57 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values59 : L :=
  [123123412453467,123123412563467,123123424563467,123123512354567,123123515673457,123123612363456,123123712373456,123123712374567,123123734563467,123123734564567,123123734573567,123123734674567,123124512454567,123125623453467,123126723563457,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523454567,123236734563467,123345634564567,123345634673467,123345645674567,123345734573567,123346734674567,123346745674567,123456745674567,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512454567,124125623454567,124126723464567,124135613564567,124136713674567,124234523454567,124234723474567,124345634564567,124346734674567,124456745674567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453457,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123623563456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723463467,126123723563456,126123723563457,126123723563567,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124724564567,126124734564567,126125623452346,126125623452356,126125623452456,126125623452567,126125623453456,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126723452356,126126723453456,126134734564567,126136713673456,126234523562356,126234534563456,126234623462456,126234723564567,126234734564567,126235623673456,126235634563456,126236723673456,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723564567,127124724564567,127124734564567,127125623452346,127125623452356,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127126723464567,127126723563457,127126734563467,127134734674567,127234523474567,127234523562356,127234523673456,127234525672567,127234534563456,127234623462456,127234723474567,127234723564567,127234734564567,127235623673456,127235634563456,127236723673456,127236734563467,127345634673467,127345645674567,127345734573567,127346745674567,134123512354567,134124512454567,134135613564567,134136713674567,134234523454567,134345634564567,134346734674567,134456745674567,136123612363456,136134734564567,136136713673456,137123412453467,137123412563467,137123424563467,137123515673457,137123712373456,137123712374567,137123734563467,137123734564567,137123734573567,137123734674567,137125623453467,137126723563457,137126734563467,137134734674567,137236734563467,137345634673467,137345645674567,137345734573567,137346745674567,145123412451567,145123412454567,146123412562345,146123414561456,147123412451567,147123412454567,147123412471247,147123412474567,147123412561256,147123412564567,147123412572345,147123412671267,147123412672346,147123412672456,147123412674567,147123414561456,147123414571457,147123423452567,147123423474567,147123423673456,147123424562456,147123424564567,147123424672467,147123424674567,147123712374567,147125623454567,147126723464567,147234723474567,156123412451256,156123412451567,156123412452345,156123412474567,156123412564567,156123415672345,156123423452345,156123512351345,156123512363456,156123512373467,156123512373567,156123512474567,156123513451567,156123523673456,156123612453456,156123623453456,156123712453467,156123723453467,156124512562345,156124515672345,156124523452345,156124723454567,156125612562345,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423452345,157123423454567,157123423474567,157123423673456,157123425672567,157123512351345,157123512363456,157123512373456,157123512373457,157123512374567,157123512474567,157123512673456,157123513451567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453457,157123712453567,157123712454567,157123723453456,157123723453457,157123723453567,157123723454567,157124512562345,157124512672345,157124512672356,157124512672456,157124512673456,157124515672345,157124523452345,157124723454567,157125612562345,157126712672345,157126723452356,157126723453456,157234523474567,157234523673456,157234525672567,167123412451267,167123412451567,167123412452346,167123412452467,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123414561456,167123415672345,167123423462346,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512563456,167123512673456,167123513451567,167123523474567,167123523673456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712563456,167123712563457,167123712563467,167123712563567,167123712564567,167123723463467,167123723563456,167123723563457,167123723563567,167123723564567,167123724563467,167123734563467,167123734564567,167124512562356,167124512562456,167124512563456,167124512672346,167124515672345,167124523462346,167124523562356,167124524562456,167124534563456,167124723464567,167124723564567,167124724564567,167124734564567,167125612562345,167125623452346,167125623452356,167125623452456,167125623452567,167125623453456,167125623462346,167125623562356,167125624562456,167125634563456,167126712672345,167126723452356,167126723453456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234123412454567,234123512354567,234123512564567,234123712374567,234124512454567,234135613564567,234136713674567,234234523454567,234345634564567,234346734674567,234456745674567,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237236734563467,237345634673467,237345645674567,237345734573567,237346745674567,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247123412451267,247123412452567,247123412461267,247123412471247,247123412474567,247123412561267,247123412564567,247123412571257,247123412672456,247123412674567,247123414571457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424564567,247123424672467,247123424674567,247123425672567,247123512564567,247125623454567,247126723464567,247234723474567,256123412451256,256123412451267,256123412452456,256123412452467,256123412472456,256123412472457,256123412472467,256123412472567,256123412474567,256123412561267,256123412562345,256123412564567,256123412572345,256123412671267,256123412672345,256123412672346,256123412672456,256123415672345,256123423452567,256123424562467,256123512362345,256123512362346,256123512362356,256123512362456,256123512363456,256123512372346,256123512372347,256123512372356,256123512372357,256123512372467,256123512372567,256123512373467,256123512373567,256123512472456,256123512472457,256123512472467,256123512472567,256123512474567,256123512672345,256123512672346,256123512672356,256123512672456,256123523452367,256123523462367,256123523472456,256123523472457,256123523472467,256123523472567,256123523562367,256123523672456,256123523673456,256123612452345,256123612452346,256123612452356,256123612452456,256123612453456,256123623452345,256123623452346,256123623452356,256123623452456,256123623453456,256123712452346,256123712452347,256123712452367,256123712452467,256123712453467,256123723452346,256123723452347,256123723452367,256123723452467,256123723453467,256124512672346,256124723452456,256124723452457,256124723452467,256124723452567,256124723454567,256125612672345,256126712672345,256126723452345,256126723452346,256126723452456,257123412451257,257123412452456,257123412452467,257123412452567,257123412454567,257123412472456,257123412472457,257123412472467,257123412472567,257123412474567,257123412672345,257123412672346,257123412672356,257123412672456,257123412673456,257123423452367,257123423454567,257123423462367,257123423472456,257123423472457,257123423472467,257123423472567,257123423474567,257123423562367,257123423672456,257123423673456,257123512362345,257123512362346,257123512362356,257123512362456,257123512363456,257123512372346,257123512372347,257123512372356,257123512372357,257123512372467,257123512372567,257123512373456,257123512373457,257123512374567,257123512472456,257123512472457,257123512472467,257123512472567,257123512474567,257123512672345,257123512672346,257123512672356,257123512672456,257123512673456,257123523452367,257123523462367,257123523472456,257123523472457,257123523472467,257123523472567,257123523474567,257123523562367,257123523672456,257123523673456,257123612452345,257123612452346,257123612452356,257123612452456,257123612453456,257123623452345,257123623452346,257123623452356,257123623452456,257123623453456,257123712452346,257123712452347,257123712452367,257123712452467,257123712453456,257123712453457,257123712453567,257123712454567,257123723452346,257123723452347,257123723452367,257123723452467,257123723453456,257123723453457,257123723453567,257123723454567,257124512672345,257124512672346,257124512672356,257124512672456,257124512673456,257124723452456,257124723452457,257124723452467,257124723452567,257124723454567,257125612672345,257126723452345,257126723452346,257126723452356,257126723452456,257126723453456,257234523474567,257234523673456,257234525672567,267123412452345,267123412452346,267123412452456,267123412453456,267123412461267,267123412462467,267123412472456,267123412472457,267123412472467,267123412472567,267123412474567,267123412561267,267123412562346,267123412562356,267123412562467,267123412563456,267123412564567,267123412572345,267123412672345,267123412674567,267123415672345,267123423452345,267123423452567,267123423462346,267123423462456,267123423562356,267123423564567,267123424562456,267123424562467,267123434563456,267123434564567,267123512362345,267123512362346,267123512362356,267123512362456,267123512363456,267123512372346,267123512372347,267123512372356,267123512372357,267123512372467,267123512372567,267123512373456,267123512373457,267123512374567,267123512472456,267123512472457,267123512472467,267123512472567,267123512474567,267123512563456,267123512672345,267123512672346,267123512672356,267123512672456,267123512673456,267123523452367,267123523462367,267123523472456,267123523472457,267123523472467,267123523472567,267123523474567,267123523562367,267123523672456,267123523673456,267123612373456,267123612373457,267123612373467,267123612373567,267123612374567,267123612452345,267123612452346,267123612452356,267123612452456,267123612453456,267123623452345,267123623452346,267123623452356,267123623452456,267123623463456,267123623563456,267123624563456,267123634563456,267123712452346,267123712452347,267123712452367,267123712452467,267123712453467,267123712563456,267123712563457,267123712563467,267123712563567,267123712564567,267123723452346,267123723452347,267123723452367,267123723452467,267123723463467,267123723563456,267123723563457,267123723563567,267123723564567,267123724563467,267123734563467,267124512562345,267124512562356,267124512562456,267124512563456,267124523452345,267124523462346,267124523562356,267124524562456,267124534563456,267124723452456,267124723452457,267124723452467,267124723452567,267124723464567,267124723564567,267124724564567,267124734564567,267125612672345,267125623452346,267125623452356,267125623452456,267125623452567,267125623453456,267125623462346,267125623562356,267125624562456,267125634563456,267126723452345,267126723452346,267126723452356,267126723452456,267126723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,347123412454567,347123512564567,347123712374567,367123412453456,367123712373456,367123734564567,456123412451245,456123412451257,456123412451267,456123412451567,456123412452567,456123412561256,456123412562345,456123423452567,456123424562467,457123412451245,457123412451257,457123412561267,457123412571257,457123412572345,457123423452367,457123423462367,457123423472456,457123423472457,457123423472467,457123423472567,457123423562367,457123423672456,457123425672567,467123412451245,467123412451257,467123412451267,467123412451567,467123412452567,467123412461267,467123412561256,467123412671267,467123412672346,467123414561456,467123423452567,467123424562456,567123412451245,567123412451257,567123412452345,567123412452456,567123412452467,567123412452567,567123412472456,567123412472457,567123412472467,567123412472567,567123412561256,567123412561267,567123412572345,567123412671267,567123412672345,567123412672346,567123412672456,567123423452345,567123512351345,567123512362345,567123512362346,567123512362356,567123512362456,567123512372346,567123512372347,567123512372356,567123512372357,567123512372467,567123512372567,567123512472456,567123512472457,567123512472467,567123512472567,567123512672345,567123512672346,567123512672356,567123512672456,567123513451567,567123523452367,567123523462367,567123523472456,567123523472457,567123523472467,567123523472567,567123523562367,567123523672456,567123612452345,567123612452346,567123612452356,567123612452456,567123623452345,567123623452346,567123623452356,567123623452456,567123712452346,567123712452347,567123712452367,567123712452467,567123723452346,567123723452347,567123723452367,567123723452467,567124512562345,567124512672346,567124515672345,567124523452345,567124723452456,567124723452457,567124723452467,567124723452567,567125612562345,567125612672345,567126712672345,567126723452345,567126723452346,567126723452456,1234123412454567,1234123512354567,1234123512454567,1234123512564567,1234123513564567,1234123515674567,1234123523564567,1234123612564567,1234123612674567,1234123613564567,1234123613674567,1234123614573456,1234123614673456,1234123615673456,1234123623564567,1234123623674567,1234123712374567,1234123712453467,1234123712563467,1234123712674567,1234123713674567,1234123714573456,1234123714673456,1234123715673456,1234123723674567,1234123724563467,1234123734564567,1234123734674567,1234124512451247,1234124513454567,1234124514561567,1234124514671567,1234124523454567,1234124523474567,1234124714574567,1234124723474567,1234125612564567,1234125614672345,1234125623474567,1234126712674567,1234126714572356,1234126714673456,1234126715673456,1234126723474567,1234126734564567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523454567,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634564567,1234345634674567,1234345734674567,1234346735674567,1234346745674567,1234456745674567,1235123513451567,1235123615673456,1235123715673456,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237123734563467,1237123734564567,1237123734573567,1237124515673467,1237124734674567,1237125623453467,1237126723563457,1237126734563467,1237126734564567,1237156723453467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
lemma valid59 : Good values59 :=
  branches values55 values58 values59 valid55 valid58 rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
def values60 : L :=
  [123034505670567,123034505671235,123034704574567,123034705674567,123034712374567,123036704573456,123036705673456,123036712373456,123036734564567,123045604560467,123045605671235,123045605671245,123045605672345,123045612343456,123045705670567,123045712343457,123045712343567,123045712344567,123045712351567,123045712373567,123045712672356,123046705671235,123046705671245,123046705672345,123046712343467,123046712562345,123056705671235,123056712343467,123056712353467,123056712353567,123056712451245,123056712453467,123056713453456,123056723452345,123056723453467,123123412453467,123123412563467,123123424563467,123123512354567,123123515673457,123123612363456,123123712373456,123123712374567,123123734563467,123123734564567,123123734573567,123123734674567,123124512454567,123125623453467,123126723563457,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523454567,123236734563467,123345634564567,123345634673467,123345645674567,123345734573567,123346734674567,123346745674567,123456745674567,124024712344567,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045604560467,124045605671234,124045605671235,124045605671245,124045605672345,124045612341245,124045705670567,124045712341245,124045712344567,124045712351567,124045712373567,124045712672356,124046705671234,124046705671235,124046705671245,124046705672345,124046712341246,124046712562345,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712451245,124056712562345,124056712672346,124056723454567,124123412373467,124123412451245,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512454567,124125623454567,124126723464567,124135613564567,124136713674567,124234523454567,124234723474567,124345634564567,124346734674567,124456745674567,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025712341245,125026712342356,125026712353456,125026712452346,125034505670567,125034505671235,125034705674567,125034712344567,125034712354567,125036705673456,125036712343456,125045605671234,125045612341235,125045612341256,125045612342345,125045712341235,125045712341257,125045712342345,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056723452345,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453457,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126034712354567,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126046712342346,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712353456,126056712452345,126056712452346,126056712452356,126056712452456,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123623563456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723463467,126123723563456,126123723563457,126123723563567,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124724564567,126124734564567,126125623452346,126125623452356,126125623452456,126125623452567,126125623453456,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126723452356,126126723453456,126134734564567,126136713673456,126234523562356,126234534563456,126234623462456,126234723564567,126234734564567,126235623673456,126235634563456,126236723673456,127024723464567,127025602671234,127025602672345,127025612341245,127025612341256,127025612341267,127025612342345,127025612342356,127025612343456,127025612353456,127025612452345,127025612452356,127025612452456,127025612453456,127025612562345,127025612672345,127025623452356,127025623453456,127025704571234,127025712341245,127025712562345,127026704671234,127026705671234,127026705672345,127026712341246,127026712341256,127026712344567,127026712562345,127034712374567,127036712373456,127036734564567,127045612341236,127045712341236,127045712341245,127045712341256,127045712341257,127045712342345,127045712342356,127045712343457,127045712343567,127046712341236,127046712341246,127046712341267,127046712342346,127046712343467,127056712341236,127056712341256,127056712341267,127056712342345,127056712342356,127056712343456,127056712343467,127056712344567,127056712353456,127056712353467,127056712353567,127056712354567,127056712452345,127056712452346,127056712452356,127056712452456,127056712453456,127056712453467,127056712562345,127056712672345,127056723452356,127056723453456,127056723453467,127056723454567,127123412364567,127123412373456,127123412373457,127123412373467,127123412373567,127123412374567,127123412451245,127123412451257,127123412451267,127123412452345,127123412452346,127123412452467,127123412453467,127123412462467,127123412471247,127123412474567,127123412562346,127123412562356,127123412562467,127123412563456,127123412563467,127123412571257,127123412572345,127123412672346,127123412672356,127123412673456,127123414571457,127123415672345,127123423452345,127123423452567,127123423454567,127123423462346,127123423462456,127123423562356,127123423564567,127123424562456,127123424562467,127123424563467,127123424564567,127123424672467,127123424674567,127123425672567,127123434563456,127123434564567,127123512563456,127123515673457,127123612373456,127123612373457,127123612373467,127123612373567,127123612374567,127123623453456,127123623463456,127123623563456,127123624563456,127123634563456,127123712453456,127123712453457,127123712453467,127123712453567,127123712454567,127123712563456,127123712563457,127123712563467,127123712563567,127123712564567,127123723453456,127123723453457,127123723453567,127123723454567,127123723463467,127123723563456,127123723563457,127123723563567,127123723564567,127123724563467,127123734573567,127123734674567,127124512562345,127124512562356,127124512562456,127124512563456,127124512672345,127124512672346,127124512672356,127124512672456,127124512673456,127124523452345,127124523462346,127124523562356,127124524562456,127124534563456,127124723454567,127124723464567,127124723564567,127124724564567,127124734564567,127125623452346,127125623452356,127125623452456,127125623452567,127125623453456,127125623453467,127125623454567,127125623462346,127125623562356,127125624562456,127125634563456,127126723464567,127126723563457,127126734563467,127134734674567,127234523474567,127234523562356,127234523673456,127234525672567,127234534563456,127234623462456,127234723474567,127234723564567,127234734564567,127235623673456,127235634563456,127236723673456,127236734563467,127345634673467,127345645674567,127345734573567,127346745674567,134034704574567,134036704573456,134045604560467,134045605671235,134045605671245,134045605672345,134045705670567,134045712344567,134045712351567,134045712373567,134045712672356,134046705671235,134046705671245,134046705672345,134046712562345,134056712351235,134056712451245,134056723452345,134123512354567,134124512454567,134135613564567,134136713674567,134234523454567,134345634564567,134346734674567,134456745674567,135034505670567,135034505671235,135034705674567,135036705673456,135056705671235,135056712351235,136045612343456,136056713453456,136123612363456,136134734564567,136136713673456,137034712374567,137036712373456,137036734564567,137045712343457,137045712343567,137046712343467,137056712343467,137056712353467,137056712353567,137056712453467,137056723453467,137123412453467,137123412563467,137123424563467,137123515673457,137123712373456,137123712374567,137123734563467,137123734564567,137123734573567,137123734674567,137125623453467,137126723563457,137126734563467,137134734674567,137236734563467,137345634673467,137345645674567,137345734573567,137346745674567,145026712342356,145034712344567,145036712343456,145045605671234,145045612341245,145045712341245,145046705671234,145056705671234,145056705671235,145056705672345,145056712341245,145056712341256,145056712341267,145056712342345,145056712342456,145056712342467,145056712351235,145056712562345,145056712672346,145056723452345,145123412344567,145123412363456,145123412373457,145123412451567,145123412454567,146046712341246,146123412363456,146123412562345,146123414561456,147024712344567,147056712344567,147056712354567,147056723454567,147123412344567,147123412373457,147123412373467,147123412451245,147123412451567,147123412454567,147123412471247,147123412474567,147123412561256,147123412564567,147123412572345,147123412671267,147123412672346,147123412672456,147123412674567,147123414561456,147123414571457,147123423452567,147123423474567,147123423673456,147123424562456,147123424564567,147123424672467,147123424674567,147123712374567,147125623454567,147126723464567,147234723474567,156024712344567,156024712354567,156024723454567,156025604561234,156025605671234,156025605672345,156025612341245,156025612344567,156026712353456,156026712452346,156034712354567,156045612341235,156045612341245,156045612341256,156045612342345,156046712341235,156046712341245,156046712342345,156056712341245,156056712341256,156056712351235,156056712351245,156056712352345,156056712452345,156056712562345,156123412373467,156123412451245,156123412451256,156123412451567,156123412452345,156123412474567,156123412564567,156123415672345,156123423452345,156123512351345,156123512363456,156123512373467,156123512373567,156123512474567,156123513451567,156123523673456,156123612453456,156123623453456,156123712453467,156123723453467,156124512562345,156124515672345,156124523452345,156124723454567,156125612562345,157025704571234,157025712341245,157045712341235,157045712341245,157045712341257,157045712342345,157056712341235,157056712341245,157056712342345,157056712351235,157056712351245,157056712352345,157056712452345,157123412344567,157123412354567,157123412363456,157123412373456,157123412373567,157123412374567,157123412451245,157123412451257,157123412452345,157123412454567,157123412474567,157123412561256,157123412571257,157123412671267,157123412672356,157123412673456,157123423452345,157123423454567,157123423474567,157123423673456,157123425672567,157123512351345,157123512363456,157123512373456,157123512373457,157123512374567,157123512474567,157123512673456,157123513451567,157123523474567,157123523673456,157123612453456,157123623453456,157123712453456,157123712453457,157123712453567,157123712454567,157123723453456,157123723453457,157123723453567,157123723454567,157124512562345,157124512672345,157124512672356,157124512672456,157124512673456,157124515672345,157124523452345,157124723454567,157125612562345,157126712672345,157126723452356,157126723453456,157234523474567,157234523673456,157234525672567,167024712344567,167024723464567,167025602671234,167025602672345,167025612341245,167025612341256,167025612341267,167025612342345,167025612342356,167025612343456,167025612353456,167025612452345,167025612452356,167025612452456,167025612453456,167025612562345,167025612672345,167025623452356,167025623453456,167025712562345,167026704671234,167026705671234,167026705672345,167026712341246,167026712341256,167026712344567,167026712562345,167045612341236,167045712341235,167045712341236,167045712341256,167045712342356,167046712341236,167046712341246,167046712341267,167046712342346,167056712341235,167056712341236,167056712341245,167056712341256,167056712341267,167056712342356,167056712343456,167056712351235,167056712351245,167056712352345,167056712353456,167056712452346,167056712452356,167056712452456,167056712453456,167056712562345,167056712672345,167056723452356,167056723453456,167123412354567,167123412363456,167123412364567,167123412451245,167123412451267,167123412451567,167123412452346,167123412452467,167123412462467,167123412474567,167123412562346,167123412562356,167123412562467,167123412563456,167123412564567,167123412672456,167123412674567,167123414561456,167123415672345,167123423462346,167123423462456,167123423562356,167123423564567,167123424562467,167123434563456,167123434564567,167123512351345,167123512363456,167123512373456,167123512373457,167123512374567,167123512474567,167123512563456,167123512673456,167123513451567,167123523474567,167123523673456,167123612373456,167123612373457,167123612373467,167123612373567,167123612374567,167123612453456,167123623463456,167123623563456,167123624563456,167123634563456,167123712373456,167123712453467,167123712563456,167123712563457,167123712563467,167123712563567,167123712564567,167123723463467,167123723563456,167123723563457,167123723563567,167123723564567,167123724563467,167123734563467,167123734564567,167124512562356,167124512562456,167124512563456,167124512672346,167124515672345,167124523462346,167124523562356,167124524562456,167124534563456,167124723464567,167124723564567,167124724564567,167124734564567,167125612562345,167125623452346,167125623452356,167125623452456,167125623452567,167125623453456,167125623462346,167125623562356,167125624562456,167125634563456,167126712672345,167126723452356,167126723453456,167234523562356,167234534563456,167234623462456,167234723564567,167234734564567,167235623673456,167235634563456,167236723673456,234025612354567,234034704574567,234036704573456,234045604560467,234045605671235,234045605671245,234045605672345,234045705670567,234045712351567,234045712373567,234045712672356,234046705671235,234046705671245,234046705672345,234046712562345,234056705671235,234056712354567,234056712451245,234056723452345,234123412454567,234123512354567,234123512564567,234123712374567,234124512454567,234135613564567,234136713674567,234234523454567,234345634564567,234346734674567,234456745674567,235034505670567,235034505671235,235034705674567,235036705673456,236045612343456,236045712343456,236056712353456,236056713453456,236123412453456,236123612363456,236123712373456,236123734564567,236134734564567,236136713673456,237025612354567,237034712374567,237036712373456,237036734564567,237045712343456,237045712343457,237045712343567,237045712344567,237046712343467,237056712343467,237056712353456,237056712353467,237056712353567,237056712354567,237056712453467,237056723453467,237123412453456,237123412453467,237123412454567,237123412563467,237123424563467,237123512564567,237123515673457,237123734563467,237123734573567,237123734674567,237125623453467,237126723563457,237126734563467,237134734674567,237236734563467,237345634673467,237345645674567,237345734573567,237346745674567,245024712342456,245024712342457,245024712342467,245024712342567,245025602671234,245025612341245,245025612342467,245025712341245,245026702671234,245026704561234,245026712341256,245026712342346,245026712342356,245034712344567,245036712343456,245045605671234,245045612341245,245045612342467,245045712341245,245046705671234,245056705671234,245056705672345,245056712341245,245056712341256,245056712341267,245056712342345,245056712342456,245056712342467,245056712562345,245056712672346,245056723452345,245123412342456,245123412342457,245123412342467,245123412342567,245123412344567,245123412362345,245123412362346,245123412362356,245123412362456,245123412363456,245123412372345,245123412372347,245123412372357,245123412372457,245123412373457,245123412451267,245123412452567,245123412454567,245123412561256,245123412561267,245123412562345,245123412571257,245123412572345,245123423452367,245123423452567,245123423462367,245123423472456,245123423472457,245123423472467,245123423472567,245123423562367,245123423672456,245123424562467,245123425672567,246025602561234,246025602671234,246025612342467,246026702671234,246026704561234,246026712341246,246026712342346,246026712342456,246045604561234,246045612342467,246046712341246,246123412362345,246123412362346,246123412362356,246123412362456,246123412363456,246123412372346,246123412372347,246123412372367,246123412372467,246123412461267,246123412671267,246123412672346,246123424562456,246123424562467,247024712342456,247024712342457,247024712342467,247024712342567,247024712344567,247025602561234,247025612341245,247025612342456,247025612342457,247025612342467,247025612342567,247025612344567,247025623454567,247025712341245,247026712341246,247026712341256,247026712342457,247026712342467,247026712342567,247026712344567,247026723464567,247045604561234,247045712342456,247045712342457,247045712342467,247045712342567,247045712344567,247056712342456,247056712342457,247056712342467,247056712342567,247056712344567,247056723454567,247123412342456,247123412342457,247123412342467,247123412342567,247123412344567,247123412372345,247123412372346,247123412372357,247123412372367,247123412372457,247123412372467,247123412373457,247123412373467,247123412451245,247123412451267,247123412452457,247123412452567,247123412461267,247123412471247,247123412472457,247123412561267,247123412571257,247123412572457,247123412672456,247123414571457,247123414572457,247123423452367,247123423462367,247123423472456,247123423472457,247123423472467,247123423472567,247123423474567,247123423562367,247123423672456,247123423673456,247123424562456,247234723474567,256025605672345,256026702672345,256026723452356,256026723453456,257234523474567,257234523673456,257234525672567,267026705672345,267056723452356,267056723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,1234123412454567,1234123414574567,1234123512454567,1234123615673456,1234123634564567,1234123714573567,1234123714574567,1234123714673456,1234123715673456,1234123734564567,1234124512451567,1234124513454567,1234124514561567,1234124514671567,1234124523454567,1234124523474567,1234124714574567,1234124723474567,1234125612564567,1234125614672345,1234125623474567,1234126712674567,1234126714572356,1234126714673456,1234126715673456,1234126723474567,1234126734564567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523454567,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634564567,1234345634674567,1234345734674567,1234346735674567,1234346745674567,1234456745674567,1235123513451567,1235123615673456,1235123715673456,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237123734563467,1237123734564567,1237123734573567,1237124515673467,1237124734674567,1237125623453467,1237126723563457,1237126734563467,1237126734564567,1237156723453467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma valid60 : Good values60 :=
  branches values52 values59 values60 valid52 valid59 rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
def values61 : L :=
  [123012703474567,123012703673456,123012704562367,123012704572357,123012704672367,123012705672367,123012723573457,123012723673456,123012723673467,123012723673567,123012734563467,123012734573567,123013404673456,123013503450567,123013703474567,123013703673456,123013704573567,123013734563467,123013734573567,123014501450567,123014501454567,123014504560567,123014504670567,123014505671234,123014505673456,123014505673467,123014512343456,123014512343457,123014512344567,123014734564567,123014734674567,123015601564567,123015604561235,123015604671235,123015604671245,123015604672345,123015605671235,123015612343467,123015612353456,123015612353467,123015612353567,123015612453467,123015623453467,123015704571235,123015712353457,123016701673456,123016701674567,123016704561236,123016704571356,123016704671236,123016705671236,123016712363456,123016712363467,123016712363567,123016713563457,123016734563467,123023404573567,123023503450567,123023604673456,123023703474567,123023703673456,123023734563467,123023734573567,123024612343467,123034505670567,123034505671235,123034704574567,123034705674567,123034712374567,123036704573456,123036705673456,123036712373456,123036734564567,123045604560467,123045605671235,123045605671245,123045605672345,123045612343456,123045705670567,123045712343457,123045712343567,123045712344567,123045712351567,123045712373567,123045712672356,123046705671235,123046705671245,123046705672345,123046712343467,123046712562345,123056705671235,123056712343467,123056712353467,123056712353567,123056712451245,123056712453467,123056713453456,123056723452345,123056723453467,123123412453467,123123412563467,123123424563467,123123512354567,123123515673457,123123612363456,123123712373456,123123712374567,123123734563467,123123734564567,123123734573567,123123734674567,123124512454567,123125623453467,123126723563457,123126734563467,123134734564567,123134734674567,123135613564567,123136713673456,123136713674567,123234523454567,123236734563467,123345634564567,123345634673467,123345645674567,123345734573567,123346734674567,123346745674567,123456745674567,124012704562367,124012704572357,124012704672367,124012705671234,124012705672347,124012705672467,124012705673467,124012712342357,124012712342367,124012712342567,124012712343457,124012712344567,124012723474567,124012724674567,124012734674567,124013704573567,124013712343467,124014501450567,124014501454567,124014502340567,124014502344567,124014504560567,124014504561234,124014504571234,124014504670567,124014505671234,124014604671234,124014712344567,124015601561234,124015601564567,124015604561235,124015604671235,124015604671245,124015604672345,124015605671234,124015605671235,124015605672345,124015612342345,124015612344567,124015612354567,124015623454567,124015701571234,124015704571235,124015712342345,124016701671234,124016701674567,124016704561236,124016704571356,124016704671236,124016705671234,124016705671236,124016705672346,124016712342346,124016712342456,124016712344567,124016712364567,124016723464567,124023402450567,124023402454567,124023404560567,124023404670567,124023405671245,124023412344567,124023412454567,124023604673456,124023605673456,124023612343456,124023634564567,124023705673467,124023712343457,124023712343567,124023734674567,124024504561234,124024504571234,124024512344567,124024604671234,124024705671234,124024712344567,124026712342356,124034704574567,124034712344567,124036704573456,124036712343456,124045604560467,124045605671234,124045605671235,124045605671245,124045605672345,124045612341245,124045705670567,124045712341245,124045712344567,124045712351567,124045712373567,124045712672356,124046705671234,124046705671235,124046705671245,124046705672345,124046712341246,124046712562345,124056705671234,124056705671235,124056705672345,124056712341245,124056712341256,124056712341267,124056712342345,124056712342456,124056712342467,124056712344567,124056712354567,124056712451245,124056712562345,124056712672346,124056723454567,124123412373467,124123412451245,124123412471247,124123412474567,124123412561256,124123412562345,124123412564567,124123412572345,124123412671267,124123412672346,124123412672456,124123412674567,124123414571457,124123423452567,124123423474567,124123423673456,124123424562456,124123424564567,124123424672467,124123424674567,124123512354567,124123712374567,124124512454567,124125623454567,124126723464567,124135613564567,124136713674567,124234523454567,124234723474567,124345634564567,124346734674567,124456745674567,125012702451234,125012704571234,125012705671234,125012705672347,125012705672367,125012705672467,125012705673467,125012712341245,125012712342357,125012712342367,125012712342567,125012712343457,125012712343467,125012712344567,125012712353457,125012712353467,125012712353567,125012712354567,125012712452347,125012712452367,125012712452467,125012712453467,125012723452357,125012723452367,125012723453457,125012723453467,125012723454567,125013503450567,125014502340567,125014502344567,125014504561234,125014504571234,125014505671234,125014512344567,125015601561234,125015602344567,125015602451234,125015604561234,125015612341245,125015612342345,125015612344567,125015701571234,125015702451234,125015704571234,125015712341245,125015712342345,125016701671234,125016701672345,125016705671234,125016705672346,125016712342345,125016712342356,125016712343456,125016712353456,125016712452345,125016712452356,125016712452456,125016712453456,125016712562345,125016723452356,125016723453456,125023402450567,125023402454567,125023402564567,125023404560567,125023404561235,125023404571235,125023404670567,125023404671235,125023404672345,125023405671235,125023405671245,125023412344567,125023412454567,125023412564567,125023503450567,125023605673456,125023612343456,125023705673467,125023712343457,125023712343467,125023712343567,125023712353456,125023712353457,125023712353467,125023712353567,125023723453467,125024502561234,125024502571234,125024504561234,125024504571234,125024505671234,125024505672345,125024512341256,125024512341257,125024512344567,125024705671234,125024712344567,125024712354567,125024723454567,125025604561234,125025605671234,125025605672345,125025612341245,125025612344567,125025704571234,125025712341245,125026712342356,125026712353456,125026712452346,125034505670567,125034505671235,125034705674567,125034712344567,125034712354567,125036705673456,125036712343456,125045605671234,125045612341235,125045612341256,125045612342345,125045712341235,125045712341257,125045712342345,125046705671234,125046712341235,125046712341245,125046712342345,125056705671234,125056705672345,125056712341235,125056712341245,125056712341267,125056712342456,125056712342467,125056712672346,125056723452345,125123412354567,125123412373456,125123412373457,125123412373467,125123412373567,125123412374567,125123412451256,125123412451257,125123412561256,125123412564567,125123412571257,125123412671267,125123412672356,125123412673456,125123415672345,125123423454567,125123423474567,125123423673456,125123425672567,125123512373456,125123512373457,125123512373467,125123512373567,125123512374567,125123512673456,125123523474567,125123712453456,125123712453457,125123712453467,125123712453567,125123712454567,125123723453456,125123723453457,125123723453467,125123723453567,125123723454567,125124512672345,125124512672356,125124512672456,125124512673456,125126712672345,125126723452356,125126723453456,125234523474567,125234523673456,125234525672567,126012702344567,126012702363456,126012702461234,126012702561234,126012702562345,126012704671234,126012705671234,126012705672345,126012712341245,126012712342456,126012712343467,126012712344567,126012712353457,126012712353467,126012712353567,126012712354567,126012712363456,126012712363457,126012712363467,126012712363567,126012712364567,126012712452347,126012712452367,126012712452467,126012712453467,126012712562345,126012712562347,126012712562357,126012712562457,126012712563457,126012723452367,126012723453467,126012723454567,126012723462367,126012723463467,126012723464567,126012723472456,126012723562367,126012723563457,126012723563567,126012723673456,126012724562467,126012724564567,126012734563467,126013404673456,126013712343467,126014505673456,126014512343456,126014604671234,126014734564567,126015602344567,126015602451234,126015604561234,126015605671234,126015605672345,126015612341245,126015612344567,126015612353456,126016701672345,126016701673456,126016702344567,126016702363456,126016702461234,126016702561234,126016702562345,126016704671234,126016705671234,126016705672345,126016712341245,126016712342345,126016712342346,126016712342356,126016712343456,126016712344567,126016712353456,126016712452345,126016712452356,126016712452456,126016712453456,126016723452356,126016723453456,126023402564567,126023402674567,126023404561235,126023404561236,126023404571235,126023404571236,126023404572356,126023404671235,126023404671236,126023404672345,126023405671235,126023405671236,126023412364567,126023412564567,126023412674567,126023602673456,126023612673456,126023712343467,126023712353456,126023712353457,126023712353467,126023712353567,126023712363456,126023712363457,126023712363467,126023712363567,126023712364567,126023723453467,126023723563457,126023734563467,126024502561234,126024505672345,126024505672346,126024512341245,126024512342345,126024602671234,126024604671234,126024612341246,126024612341267,126024612342346,126024712341245,126024712341246,126024712341256,126024712342456,126024712354567,126024723454567,126024723464567,126025602671234,126025602672345,126025604561234,126025605671234,126025605672345,126025612341256,126025612341267,126025612342345,126025612342356,126025612343456,126025612344567,126025612353456,126025612452345,126025612452356,126025612452456,126025612453456,126025612562345,126025612672345,126025623452356,126025623453456,126025712562345,126026704671234,126026705671234,126026705672345,126026712341246,126026712341256,126026712344567,126026712353456,126026712452346,126026712562345,126034712354567,126045612341235,126045612341236,126045612341245,126045612341256,126045612342345,126045612343456,126045712341235,126045712341236,126045712341256,126045712342356,126046712341235,126046712341236,126046712341245,126046712341267,126046712342345,126046712342346,126056712341235,126056712341236,126056712341267,126056712342356,126056712343456,126056712353456,126056712452345,126056712452346,126056712452356,126056712452456,126056712453456,126056712672345,126056713453456,126056723452356,126056723453456,126123412354567,126123412364567,126123412373467,126123412451256,126123412451267,126123412452345,126123412452346,126123412452467,126123412462467,126123412562345,126123412562346,126123412562356,126123412562467,126123412563456,126123412672456,126123412674567,126123423452345,126123423462346,126123423462456,126123423562356,126123423564567,126123424562467,126123434563456,126123434564567,126123512373456,126123512373457,126123512373467,126123512373567,126123512374567,126123512563456,126123512673456,126123523474567,126123612363456,126123612373456,126123612373457,126123612373467,126123612373567,126123612374567,126123623453456,126123623463456,126123623563456,126123624563456,126123634563456,126123712373456,126123712563456,126123712563457,126123712563467,126123712563567,126123712564567,126123723453467,126123723463467,126123723563456,126123723563457,126123723563567,126123723564567,126123724563467,126123734563467,126123734564567,126124512562345,126124512562356,126124512562456,126124512563456,126124512672346,126124523452345,126124523462346,126124523562356,126124524562456,126124534563456,126124723454567,126124723464567,126124723564567,126124724564567,126124734564567,126125623452346,126125623452356,126125623452456,126125623452567,126125623453456,126125623462346,126125623562356,126125624562456,126125634563456,126126712672345,126126723452356,126126723453456,126134734564567,126136713673456,126234523562356,126234534563456,126234623462456,126234723564567,126234734564567,126235623673456,126235634563456,126236723673456,127012702373456,127012702374567,127012702451234,127012702461234,127012702474567,127012702561234,127012702572345,127012702672345,127012702673456,127012704571234,127012704671234,127012705671234,127012712342456,127012712344567,127012723452357,127012723453457,127012723462367,127012723463467,127012723472457,127012723472467,127012723562367,127012723563567,127012723572567,127012724562467,127012724564567,127012724572567,127013404562367,127013404572357,127013404672367,127013505672367,127013623673456,127013723573457,127013723673467,127013723673567,127014505672347,127014505672467,127014512342357,127014512342567,127014612342367,127014723474567,127014724674567,127015612352367,127015612452467,127015613452367,127015712452347,127015723452357,127015723453457,127016712462347,127016712562357,127016712562457,127016714562347,127016723462367,127016723463467,127016723562367,127016723563567,127016724562467,127016724564567,127023404572567,127023725673457,127023734563467,127023734564567,127023734573567,127023734674567,127025723452567,127026723452356,127026723453456,127026723462456,127026723563456,127034505672367,127034723674567,127036723673456,127045712342357,127046712342367,127056712352367,127056712452467,127123414562367,127123623673456,127123723573457,127123723673467,127123723673567,127124515672347,127124723474567,127124724674567,127125623452367,127125723452357,127125723453457,127126723462367,127126723463467,127126723472456,127126723562367,127126723563567,127126724562467,127126724564567,127234523472567,127234523572357,127234524572567,127234525672567,127234534573457,127234623672367,127234634673467,127234723472457,127234723472467,127234723474567,127234723673456,127234724574567,127234725674567,127235623672367,127235635673567,127235723572567,127235734573457,127236724573456,127236725673456,127236734673467,127236735673567,127245624672467,127245645674567,127245724572567,127246745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604561235,134015604671345,134015613474567,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,134016704673456,134016705673456,134016713474567,134016734564567,134036704563456,134045604560467,134045604561234,134045604671234,134045605671345,134045612341234,134045612344567,134045704571234,134045705670567,134045705671234,134045712341234,134045712351567,134045712373567,134045712672356,134046704671234,134046705671345,134046712341234,134046712341456,134046712344567,134046712363456,134046712562345,134046713673456,134056713451345,134056713474567,134056713673456,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135614564567,134135634564567,134136713674567,134136734564567,134345634564567,134345634674567,134345734674567,134346735674567,134346745674567,134456745674567,135013503450567,135013605673456,135013705673456,135015605671235,135016705671236,135016705673456,135034505670567,135034705674567,135056705671235,135056712351235,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,136015612353456,136016701673456,136016712363456,136045612343456,136056713453456,136123612363456,136134734564567,136136713673456,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612353567,137015613453467,137015712353457,137016712363467,137016712363567,137016713563457,137016734563467,137016734564567,137045712343457,137046712343467,137056712353567,137056713453467,137123414563467,137123515673457,137123634563467,137123712373457,137123712373467,137123712373567,137123734563467,137123734564567,137123734674567,137125623453467,137126723563457,137134734674567,137136734563467,137136734564567,137345634673467,137345645674567,137345734573567,137346745674567,145014504561234,145014504571234,145014705671234,145015601561234,145015605671245,145015605671345,145015612341245,145015612342345,145015701571234,145015712341245,145015712342345,145016705671246,145016705671346,145016712341256,145023505671234,145023712343567,145026712342356,145034505671234,145034712344567,145036712343456,145056705671245,145056705671345,145056712341456,145056712341467,145056712363456,145056712373467,145056712451245,145056712562345,145056712672346,145056713451345,146014604671234,146016701671234,146016712341246,146016712342346,146123412363456,146123412562345,146123414561456,147014712344567,147015612454567,147015613454567,147016712341456,147016712464567,147016713464567,147056712454567,147056713454567,147123412373457,147123412373467,147123412451567,147123412474567,147123412572345,147123412672346,147123412672456,147123414564567,147123414571457,147123414671467,147123414674567,147123423452567,147123423474567,147123423673456,147123634564567,147123734674567,147124712474567,147125623454567,147126723464567,147134713474567,156015604561234,156015605671235,156015605671245,156015605671345,156016701671235,156016701671245,156016701671345,156016712341245,156016712342345,156016712351256,156016712351345,156016712352356,156016712361345,156016712451256,156016712452345,156016712452456,156016713451356,156016713453456,156023404671245,156023712453467,156026712452346,156034505671235,156034712354567,156036712353456,156045612341245,156045612342345,156123412451245,156123412451567,156123415672345,156123423452345,156123512351345,156123513451567,156123612453456,156123623453456,156124512562345,156124515672345,156124523452345,156125612562345,157015704571234,157045712341245,157045712342345,157056712341245,157056712342345,157056712351345,157056712452345,157123412451245,157123423452345,157123512351345,157123512373567,157123512672356,157123513451567,157123515671567,157123712453457,157123713453567,157123723453457,157124512474567,157124512572345,157124512672456,157124515671567,157124523452345,157124523452567,157124523474567,157124523673456,157125712572345,157126713452356,157134513474567,157134513673456,157134515671567,167016704671234,167016705671235,167016705671245,167016705671345,167023404571256,167023712563457,167025712562345,167034505671236,167034712364567,167036712363456,167046712341246,167046712342346,167056712351256,167056712352356,167056712451256,167056712452456,167056713451356,167056713453456,167123412361456,167123412451567,167123412461246,167123413461456,167123414561456,167123414561467,167123415672345,167123423462346,167123512561256,167123513451567,167123523562356,167123612361346,167123612361356,167123612363456,167123612562345,167123613463456,167123614563456,167123712463467,167123712563567,167123714563467,167123723463467,167123723563567,167124512561256,167124515672345,167124524562456,167124612461456,167124612672346,167124623462346,167124712564567,167124724564567,167125612672356,167125612672456,167125613462345,167125614562345,167125623452567,167125623474567,167125623562356,167125623673456,167125624562456,167126712672346,167126712672356,167126712672456,167126714562346,167126723452356,167126723453456,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,234023402454567,234023404574567,234023502454567,234023605673456,234023634564567,234023704573567,234023704574567,234023704673456,234023705673456,234023734564567,234024502450567,234024503454567,234024504560567,234024504670567,234024523454567,234024523474567,234024704574567,234024723474567,234025602564567,234025604672345,234025623474567,234026702674567,234026704572356,234026704673456,234026705673456,234026723474567,234026734564567,234036704563456,234045604560467,234045605672345,234045705670567,234046705672345,234046723673456,234056723452345,234056723474567,234056723673456,234234523454567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634564567,234345634674567,234345734674567,234346735674567,234346745674567,234456745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505670567,235034705674567,235056723673456,236023734564567,236024505673456,236024734564567,236026702673456,236056723453456,236234734564567,236236723673456,237023703474567,237023703673456,237023734563467,237023734564567,237023734573567,237024505673467,237024734674567,237025623453467,237026723563457,237026734563467,237026734564567,237056723453467,237234734674567,237236734563467,237236734564567,237345634673467,237345645674567,237345734573567,237346745674567,245025605672345,245026705672346,245056705672345,245056723452345,247025623454567,247026723464567,247056723454567,247234723474567,256025605672345,256026702672345,256026723452356,256026723453456,257234523474567,257234523673456,257234525672567,267026705672345,267056723452356,267056723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,1234123412454567,1234123414574567,1234123512454567,1234123615673456,1234123634564567,1234123714573567,1234123714574567,1234123714673456,1234123715673456,1234123734564567,1234124512451567,1234124513454567,1234124514561567,1234124514671567,1234124523454567,1234124523474567,1234124714574567,1234124723474567,1234125612564567,1234125614672345,1234125623474567,1234126712674567,1234126714572356,1234126714673456,1234126715673456,1234126723474567,1234126734564567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523454567,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634564567,1234345634674567,1234345734674567,1234346735674567,1234346745674567,1234456745674567,1235123513451567,1235123615673456,1235123715673456,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237123734563467,1237123734564567,1237123734573567,1237124515673467,1237124734674567,1237125623453467,1237126723563457,1237126734563467,1237126734564567,1237156723453467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma valid61 : Good values61 :=
  branches values45 values60 values61 valid45 valid60 rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
def values62 : L :=
  [123012301343456,123012301343457,123012301343467,123012301353567,123012303463456,123012303473457,123012303473467,123012303573567,123012401343456,123012401343457,123012401343467,123012501353567,123012503450567,123012504562345,123012504572345,123012523453456,123012523453457,123012603462456,123012603463456,123012603562345,123012604562345,123012604672346,123012605672356,123012623453456,123012623463467,123012623563567,123012703452567,123012703472457,123012703472467,123012703473457,123012703473467,123012703572345,123012703572567,123012703573567,123012703672346,123012703672356,123012704572345,123012704672346,123012705672356,123012723453457,123012723463467,123012723563567,123013401340456,123013401340457,123013401340467,123013402343456,123013402343457,123013402343467,123013403450456,123013403450457,123013403460467,123013403560456,123013403570457,123013403670456,123013403670467,123013404560467,123013404564567,123013404570567,123013404674567,123013412343456,123013412343457,123013412343467,123013412363456,123013412373457,123013412373467,123013501350567,123013502353567,123013503560567,123013503670567,123013512353567,123013512373567,123013603463456,123013603673456,123013612363456,123013703473457,123013703473467,123013703573567,123013712373457,123013712373467,123013712373567,123013734563467,123013734564567,123013734573567,123013734674567,123014501453456,123014501453457,123014503470567,123014503561234,123014503571234,123014512363456,123014512373457,123014601463467,123014603671234,123014612373467,123014703474567,123015601563456,123015601563567,123015603461245,123015603562345,123015603671235,123015603671345,123015604562345,123015612363456,123015612373567,123015623453456,123015701573457,123015703471245,123015703572345,123015704572345,123015712373457,123015723453457,123016701673467,123016701673567,123016703451256,123016703471246,123016703471456,123016703571256,123016703672346,123016703672356,123016704672346,123016705672356,123016712373467,123016712373567,123016723463467,123016723563567,123023503450567,123023703453567,123025603452345,123025703452345,123026703452356,123026703462346,123026703562356,123034503450356,123034503450357,123034503450567,123034503474567,123034503560567,123034503670567,123034503673456,123034504561234,123034504571234,123034603460367,123034604560456,123034604671234,123034703564567,123034703674567,123034704570457,123034704670467,123034712451567,123034712474567,123034712672456,123034723452567,123034723474567,123034723673456,123035603560367,123035603673456,123035604561234,123035605671235,123035612562345,123035704571234,123035705670567,123035712572345,123036703673456,123036704671234,123036705671235,123036712341456,123036712363456,123036712562345,123036712672346,123036712672356,123045604671234,123045612341234,123045612344567,123045612363456,123045612562345,123045705671234,123045712341234,123045712373457,123045712572345,123046712341234,123046712344567,123046712373467,123046712672346,123056712351235,123056712373567,123056712672356,123123412343456,123123412343457,123123412343467,123123412363456,123123412373457,123123412373467,123123412453456,123123412453457,123123412463467,123123512353567,123123512373567,123123512453456,123123512453457,123123512563567,123123612363456,123123612453456,123123612463467,123123612563456,123123612563567,123123623463456,123123624563456,123123712373457,123123712373467,123123712373567,123123712453457,123123712463467,123123712563567,123123712573457,123123712673467,123123712673567,123123723473457,123123723473467,123123723573567,123123724573457,123123724673467,123123725673567,123123734563467,123123734564567,123123734573567,123123734674567,123124513453456,123124513453457,123124523453456,123124523453457,123124613463467,123124623463467,123125612563456,123125613563567,123125623453456,123125623563567,123125712573457,123125723453457,123126712673467,123126712673567,123126723463467,123126723563567,123234523453456,123234523453457,123234523563456,123234523573457,123234623463467,123234623563456,123234623673467,123234723573457,123234723673467,123235623563567,123235623673567,123235624563456,123235634563456,123235723673567,123235724573457,123235734573457,123236724673467,123236725673567,123236734673467,123236735673567,123345634563456,123345734573457,123346734673467,123356735673567,124012401454567,124012402340456,124012402340457,124012402340467,124012404574567,124012501454567,124012504562345,124012504572345,124012604562345,124012604672346,124012605672456,124012624564567,124012704572345,124012704572567,124012704574567,124012704672346,124012704672456,124012705672456,124012724564567,124014501450567,124014502454567,124014504560567,124014504670567,124014512454567,124014512474567,124014704574567,124014712474567,124015601564567,124015604562345,124015604671245,124015612474567,124015704572345,124016701674567,124016704571256,124016704672346,124016704672456,124016705672456,124016712474567,124016724564567,124023404560456,124023404564567,124023404570457,124023404570567,124023404670467,124023404674567,124023604563456,124023704563467,124023704573457,124023704673467,124026704562346,124026704562456,124045604560467,124045605671245,124045612562345,124045705670567,124045712572345,124045723452567,124045723474567,124045723673456,124046705671245,124046712672346,124046712672456,124056712451245,124056712474567,124056712672456,124124512454567,124124512474567,124124512564567,124124612564567,124124712474567,124124712564567,124124712674567,124124724574567,124124725674567,124125614564567,124125624564567,124126712674567,124126724564567,124245624564567,124245624674567,124245724674567,124246725674567,124246745674567,124456745674567,125012502350567,125012502450567,125012505672345,125012605672356,125012605672456,125012623453456,125012705672356,125012705672456,125012723452567,125012723453457,125013404562345,125013404572345,125013623453456,125013723453457,125014505671234,125015601562345,125015701572345,125016705672356,125016705672456,125016712562345,125023404570567,125023505670567,125023505672345,125023705673457,125023705673567,125023723453567,125024505670567,125024705674567,125025705672345,125026723452356,125034505672345,125034723454567,125036723453456,125045612342345,125045712342345,125056712672356,125056712672456,125056723452567,125056723474567,125056723673456,125123623453456,125123723453457,125125612562345,125125712572345,126012602363456,126012602562345,126012623452356,126012623453456,126012623462456,126012723463467,126012723563567,126012724564567,126013404562356,126013404672346,126013505672356,126013623563456,126013723463467,126013723563567,126014505672456,126014512342356,126014724564567,126015612452346,126015623452356,126015623453456,126016701672346,126016701672356,126016701672456,126016723452356,126016723453456,126016723462456,126016723563456,126023404672456,126023724563467,126026723462456,126034505672356,126034723564567,126036723563456,126045612342356,126046712342346,126056712352356,126056712452456,126123623563456,126123723463467,126123723563567,126124724564567,126125623452356,126125623453456,126126712672346,126126712672356,126126712672456,126126723452356,126126723453456,126126723462456,126126723563456,126234523562356,126234534563456,126234623462456,126235634563456,127012702373457,127012702373467,127012702373567,127012702474567,127012702572345,127012702672346,127012702672356,127012702672456,127012723452357,127012723453457,127012723462367,127012723463467,127012723472457,127012723472467,127012723562367,127012723563567,127012723572567,127012724562467,127012724564567,127012724572567,127013404562367,127013404572357,127013404672367,127013505672367,127013623673456,127013723573457,127013723673467,127013723673567,127014505672347,127014505672467,127014512342357,127014512342567,127014612342367,127014723474567,127014724674567,127015612352367,127015612452467,127015613452367,127015712452347,127015723452357,127015723453457,127016712462347,127016712562357,127016712562457,127016714562347,127016723462367,127016723463467,127016723562367,127016723563567,127016724562467,127016724564567,127023404572567,127023725673457,127023734563467,127023734564567,127023734573567,127023734674567,127025723452567,127026723452356,127026723453456,127026723462456,127026723563456,127034505672367,127034723674567,127036723673456,127045712342357,127046712342367,127056712352367,127056712452467,127123414562367,127123623673456,127123723573457,127123723673467,127123723673567,127124515672347,127124723474567,127124724674567,127125623452367,127125723452357,127125723453457,127126723462367,127126723463467,127126723472456,127126723562367,127126723563567,127126724562467,127126724564567,127234523472567,127234523572357,127234524572567,127234525672567,127234534573457,127234623672367,127234634673467,127234723472457,127234723472467,127234723474567,127234723673456,127234724574567,127234725674567,127235623672367,127235635673567,127235723572567,127235734573457,127236724573456,127236725673456,127236734673467,127236735673567,127245624672467,127245645674567,127245724572567,127246745674567,134013401454567,134013404574567,134013501454567,134013605673456,134013634564567,134013704573567,134013704574567,134013704673456,134013705673456,134013734564567,134014501450567,134014503454567,134014504560567,134014504561234,134014504571234,134014504670567,134014513454567,134014513474567,134014604671234,134014704574567,134014713474567,134015601564567,134015604561235,134015604671345,134015613474567,134015704571235,134016701674567,134016704561236,134016704571356,134016704671236,134016704673456,134016705673456,134016713474567,134016734564567,134036704563456,134045604560467,134045604561234,134045604671234,134045605671345,134045612341234,134045612344567,134045704571234,134045705670567,134045705671234,134045712341234,134045712351567,134045712373567,134045712672356,134046704671234,134046705671345,134046712341234,134046712341456,134046712344567,134046712363456,134046712562345,134046713673456,134056713451345,134056713474567,134056713673456,134134513454567,134134513474567,134134513564567,134134613564567,134134713474567,134134713564567,134134713674567,134134734574567,134134735674567,134135614564567,134135634564567,134136713674567,134136734564567,134345634564567,134345634674567,134345734674567,134346735674567,134346745674567,134456745674567,135013503450567,135013605673456,135013705673456,135015605671235,135016705671236,135016705673456,135034505670567,135034705674567,135056705671235,135056712351235,135056713673456,136013734564567,136014505673456,136014512343456,136014734564567,136015612353456,136016701673456,136016712363456,136045612343456,136056713453456,136123612363456,136134734564567,136136713673456,137013703474567,137013703673456,137013734563467,137013734564567,137013734573567,137014505673467,137014512343457,137014612343467,137014734674567,137015612353567,137015613453467,137015712353457,137016712363467,137016712363567,137016713563457,137016734563467,137016734564567,137045712343457,137046712343467,137056712353567,137056713453467,137123414563467,137123515673457,137123634563467,137123712373457,137123712373467,137123712373567,137123734563467,137123734564567,137123734674567,137125623453467,137126723563457,137134734674567,137136734563467,137136734564567,137345634673467,137345645674567,137345734573567,137346745674567,145014504561234,145014504571234,145014705671234,145015601561234,145015605671245,145015605671345,145015612341245,145015612342345,145015701571234,145015712341245,145015712342345,145016705671246,145016705671346,145016712341256,145023505671234,145023712343567,145026712342356,145034505671234,145034712344567,145036712343456,145056705671245,145056705671345,145056712341456,145056712341467,145056712363456,145056712373467,145056712451245,145056712562345,145056712672346,145056713451345,146014604671234,146016701671234,146016712341246,146016712342346,146123412363456,146123412562345,146123414561456,147014712344567,147015612454567,147015613454567,147016712341456,147016712464567,147016713464567,147056712454567,147056713454567,147123412373457,147123412373467,147123412451567,147123412474567,147123412572345,147123412672346,147123412672456,147123414564567,147123414571457,147123414671467,147123414674567,147123423452567,147123423474567,147123423673456,147123634564567,147123734674567,147124712474567,147125623454567,147126723464567,147134713474567,156015604561234,156015605671235,156015605671245,156015605671345,156016701671235,156016701671245,156016701671345,156016712341245,156016712342345,156016712351256,156016712351345,156016712352356,156016712361345,156016712451256,156016712452345,156016712452456,156016713451356,156016713453456,156023404671245,156023712453467,156026712452346,156034505671235,156034712354567,156036712353456,156045612341245,156045612342345,156123412451245,156123412451567,156123415672345,156123423452345,156123512351345,156123513451567,156123612453456,156123623453456,156124512562345,156124515672345,156124523452345,156125612562345,157015704571234,157045712341245,157045712342345,157056712341245,157056712342345,157056712351345,157056712452345,157123412451245,157123423452345,157123512351345,157123512373567,157123512672356,157123513451567,157123515671567,157123712453457,157123713453567,157123723453457,157124512474567,157124512572345,157124512672456,157124515671567,157124523452345,157124523452567,157124523474567,157124523673456,157125712572345,157126713452356,157134513474567,157134513673456,157134515671567,167016704671234,167016705671235,167016705671245,167016705671345,167023404571256,167023712563457,167025712562345,167034505671236,167034712364567,167036712363456,167046712341246,167046712342346,167056712351256,167056712352356,167056712451256,167056712452456,167056713451356,167056713453456,167123412361456,167123412451567,167123412461246,167123413461456,167123414561456,167123414561467,167123415672345,167123423462346,167123512561256,167123513451567,167123523562356,167123612361346,167123612361356,167123612363456,167123612562345,167123613463456,167123614563456,167123712463467,167123712563567,167123714563467,167123723463467,167123723563567,167124512561256,167124515672345,167124524562456,167124612461456,167124612672346,167124623462346,167124712564567,167124724564567,167125612672356,167125612672456,167125613462345,167125614562345,167125623452567,167125623474567,167125623562356,167125623673456,167125624562456,167126712672346,167126712672356,167126712672456,167126714562346,167126723452356,167126723453456,167126723462456,167126723563456,167134513561356,167134534563456,167134613461456,167134713564567,167134734564567,167135613673456,167135634563456,167136713673456,234023402454567,234023404574567,234023502454567,234023605673456,234023634564567,234023704573567,234023704574567,234023704673456,234023705673456,234023734564567,234024502450567,234024503454567,234024504560567,234024504670567,234024523454567,234024523474567,234024704574567,234024723474567,234025602564567,234025604672345,234025623474567,234026702674567,234026704572356,234026704673456,234026705673456,234026723474567,234026734564567,234036704563456,234045604560467,234045605672345,234045705670567,234046705672345,234046723673456,234056723452345,234056723474567,234056723673456,234234523454567,234234523474567,234234523564567,234234623564567,234234723474567,234234723564567,234234723674567,234234734574567,234234735674567,234235624564567,234235634564567,234236723674567,234236734564567,234345634564567,234345634674567,234345734674567,234346735674567,234346745674567,234456745674567,235023503450567,235023605673456,235023705673456,235026705673456,235034505670567,235034705674567,235056723673456,236023734564567,236024505673456,236024734564567,236026702673456,236056723453456,236234734564567,236236723673456,237023703474567,237023703673456,237023734563467,237023734564567,237023734573567,237024505673467,237024734674567,237025623453467,237026723563457,237026734563467,237026734564567,237056723453467,237234734674567,237236734563467,237236734564567,237345634673467,237345645674567,237345734573567,237346745674567,245025605672345,245026705672346,245056705672345,245056723452345,247025623454567,247026723464567,247056723454567,247234723474567,256025605672345,256026702672345,256026723452356,256026723453456,257234523474567,257234523673456,257234525672567,267026705672345,267056723452356,267056723453456,267234523562356,267234534563456,267234623462456,267234723564567,267234734564567,267235623673456,267235634563456,267236723673456,1234123412454567,1234123414574567,1234123512454567,1234123615673456,1234123634564567,1234123714573567,1234123714574567,1234123714673456,1234123715673456,1234123734564567,1234124512451567,1234124513454567,1234124514561567,1234124514671567,1234124523454567,1234124523474567,1234124714574567,1234124723474567,1234125612564567,1234125614672345,1234125623474567,1234126712674567,1234126714572356,1234126714673456,1234126715673456,1234126723474567,1234126734564567,1234136714563456,1234145614561467,1234145615672345,1234145715671567,1234146715672345,1234146723673456,1234156723452345,1234156723474567,1234156723673456,1234234523454567,1234234523474567,1234234523564567,1234234623564567,1234234723474567,1234234723564567,1234234723674567,1234234734574567,1234234735674567,1234235624564567,1234235634564567,1234236723674567,1234236734564567,1234345634564567,1234345634674567,1234345734674567,1234346735674567,1234346745674567,1234456745674567,1235123513451567,1235123615673456,1235123715673456,1235126715673456,1235134515671567,1235134715674567,1235156723673456,1236123734564567,1236124515673456,1236124734564567,1236126712673456,1236156723453456,1236234734564567,1236236723673456,1237123713474567,1237123713673456,1237123734563467,1237123734564567,1237123734573567,1237124515673467,1237124734674567,1237125623453467,1237126723563457,1237126734563467,1237126734564567,1237156723453467,1237234734674567,1237236734563467,1237236734564567,1237345634673467,1237345645674567,1237345734573567,1237346745674567,1245125615672345,1245126715672346,1245156715672345,1245156723452345,1247125623454567,1247126723464567,1247156723454567,1247234723474567,1256125615672345,1256126712672345,1256126723452356,1256126723453456,1257234523474567,1257234523673456,1257234525672567,1267126715672345,1267156723452356,1267156723453456,1267234523562356,1267234534563456,1267234623462456,1267234723564567,1267234734564567,1267235623673456,1267235634563456,1267236723673456]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma valid62 : Good values62 :=
  branches values30 values61 values62 valid30 valid61 rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
lemma valid_expression (a : Co3 ℕ) (ha : Closed3 a) : readAll a expression = 0 :=
  final_check values62 valid62 rfl a ha

/- The identity on a single ordered 7-simplex. The hypotheses on the
    4-faces are precisely the mod-two cocycle condition. -/
set_option maxHeartbeats 5000000 in
theorem adem32 {X : Type} (a : Co3 X) (u : ℕ → X)
    (ha : ∀ i j k l m : ℕ, cycle a (u i) (u j) (u k) (u l) (u m)) :
    boundary6 (correction a) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) =
    sq52 (sq32 a) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) +
    sq43 (sq31 a) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) := by
  let b : Co3 ℕ := fun i j k l => a (u i) (u j) (u k) (u l)
  have h := valid_expression b ha
  rw [← expression_eval] at h
  have e (x y : F) (hx : x + y = 0) : x = y :=
    add_right_cancel (hx.trans (twice y).symm)
  exact e _ _ h

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
variable {X : Type}

abbrev Co2 (X : Type) := X → X → X → F
abbrev Co4 (X : Type) := X → X → X → X → X → F
abbrev Co5 (X : Type) := X → X → X → X → X → X → F
abbrev Co6 (X : Type) := X → X → X → X → X → X → X → F
abbrev Co7 (X : Type) := X → X → X → X → X → X → X → X → F

def d2 (a : Co2 X) (x0 x1 x2 x3 : X) : F :=
  ((a x1 x2 x3 +
    a x0 x2 x3) +
    (a x0 x1 x3 +
    a x0 x1 x2))

def d3 (a : Co3 X) (x0 x1 x2 x3 x4 : X) : F :=
  ((a x1 x2 x3 x4 +
    a x0 x2 x3 x4) +
    (a x0 x1 x3 x4 +
    (a x0 x1 x2 x4 +
    a x0 x1 x2 x3)))

def d4 (a : Co4 X) (x0 x1 x2 x3 x4 x5 : X) : F :=
  ((a x1 x2 x3 x4 x5 +
    (a x0 x2 x3 x4 x5 +
    a x0 x1 x3 x4 x5)) +
    (a x0 x1 x2 x4 x5 +
    (a x0 x1 x2 x3 x5 +
    a x0 x1 x2 x3 x4)))

def d5 (a : Co5 X) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  ((a x1 x2 x3 x4 x5 x6 +
    (a x0 x2 x3 x4 x5 x6 +
    a x0 x1 x3 x4 x5 x6)) +
    ((a x0 x1 x2 x4 x5 x6 +
    a x0 x1 x2 x3 x5 x6) +
    (a x0 x1 x2 x3 x4 x6 +
    a x0 x1 x2 x3 x4 x5)))

def sq21 {X : Type} (a : X → X → X → F) (x0 x1 x2 x3 : X) : F :=
  ((a x0 x1 x3 * a x1 x2 x3) +
    (a x0 x2 x3 * a x0 x1 x2))


def sq22 {X : Type} (a : X → X → X → F) (x0 x1 x2 x3 x4 : X) : F :=
  (a x0 x1 x2 * a x2 x3 x4)


def sq33 {X : Type} (a : X → X → X → X → F) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  (a x0 x1 x2 x3 * a x3 x4 x5 x6)


def sq42 {X : Type} (a : X → X → X → X → X → F) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  ((((a x0 x1 x2 x5 x6 * a x2 x3 x4 x5 x6) +
    (a x0 x1 x2 x4 x5 * a x2 x3 x4 x5 x6)) +
    ((a x0 x1 x2 x3 x4 * a x2 x3 x4 x5 x6) +
    (a x0 x1 x4 x5 x6 * a x1 x2 x3 x4 x6))) +
    (((a x0 x1 x3 x4 x5 * a x1 x2 x3 x5 x6) +
    (a x0 x1 x2 x3 x4 * a x1 x2 x4 x5 x6)) +
    ((a x0 x3 x4 x5 x6 * a x0 x1 x2 x3 x6) +
    ((a x0 x2 x3 x4 x5 * a x0 x1 x2 x5 x6) +
    (a x0 x1 x2 x3 x4 * a x0 x1 x4 x5 x6)))))

def cup32 (a b : Co3 X) (x0 x1 x2 x3 x4 x5 : X) : F :=
  ((a x0 x1 x2 x5 * b x2 x3 x4 x5) +
    ((a x0 x1 x4 x5 * b x1 x2 x3 x4) +
    (a x0 x3 x4 x5 * b x0 x1 x2 x3)))

def cup41 (a b : Co4 X) (x0 x1 x2 x3 x4 x5 : X) : F :=
  (((a x0 x1 x3 x4 x5 * b x1 x2 x3 x4 x5) +
    ((a x0 x1 x2 x3 x5 * b x1 x2 x3 x4 x5) +
    (a x0 x2 x3 x4 x5 * b x0 x1 x2 x4 x5))) +
    ((a x0 x2 x3 x4 x5 * b x0 x1 x2 x3 x4) +
    ((a x0 x1 x2 x3 x5 * b x0 x1 x3 x4 x5) +
    (a x0 x1 x2 x4 x5 * b x0 x1 x2 x3 x4))))

def tr21 (x : Co2 X) (a : Co3 X) (x0 x1 x2 x3 : X) : F :=
  (((x x0 x2 x3 * a x0 x1 x2 x3) +
    (x x0 x1 x2 * a x0 x1 x2 x3)) +
    ((x x1 x2 x3 * x x0 x1 x3) +
    (x x0 x1 x2 * x x0 x2 x3)))

def tr22 (x : Co2 X) (a : Co3 X) (x0 x1 x2 x3 x4 : X) : F :=
  ((x x0 x1 x4 * a x1 x2 x3 x4) +
    ((x x0 x3 x4 * a x0 x1 x2 x3) +
    (x x2 x3 x4 * x x0 x1 x2)))

def tr33 (x : Co3 X) (a : Co4 X) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  (((x x0 x1 x2 x6 * a x2 x3 x4 x5 x6) +
    (x x0 x1 x5 x6 * a x1 x2 x3 x4 x5)) +
    ((x x0 x4 x5 x6 * a x0 x1 x2 x3 x4) +
    (x x3 x4 x5 x6 * x x0 x1 x2 x3)))

def tr42 (x : Co4 X) (a : Co5 X) (x0 x1 x2 x3 x4 x5 x6 : X) : F :=
  (((((x x0 x1 x4 x5 x6 * a x1 x2 x3 x4 x5 x6) +
    (x x0 x1 x3 x4 x6 * a x1 x2 x3 x4 x5 x6)) +
    ((x x0 x1 x2 x3 x6 * a x1 x2 x3 x4 x5 x6) +
    (x x0 x3 x4 x5 x6 * a x0 x1 x2 x3 x5 x6))) +
    (((x x0 x3 x4 x5 x6 * a x0 x1 x2 x3 x4 x5) +
    (x x0 x2 x3 x4 x6 * a x0 x1 x2 x4 x5 x6)) +
    ((x x0 x2 x3 x5 x6 * a x0 x1 x2 x3 x4 x5) +
    ((x x0 x1 x2 x3 x6 * a x0 x1 x3 x4 x5 x6) +
    (x x0 x1 x2 x5 x6 * a x0 x1 x2 x3 x4 x5))))) +
    ((((x x2 x3 x4 x5 x6 * x x0 x1 x2 x5 x6) +
    (x x2 x3 x4 x5 x6 * x x0 x1 x2 x4 x5)) +
    ((x x2 x3 x4 x5 x6 * x x0 x1 x2 x3 x4) +
    (x x1 x2 x3 x4 x6 * x x0 x1 x4 x5 x6))) +
    (((x x1 x2 x3 x5 x6 * x x0 x1 x3 x4 x5) +
    (x x1 x2 x4 x5 x6 * x x0 x1 x2 x3 x4)) +
    ((x x0 x1 x2 x3 x6 * x x0 x3 x4 x5 x6) +
    ((x x0 x1 x2 x5 x6 * x x0 x2 x3 x4 x5) +
    (x x0 x1 x4 x5 x6 * x x0 x1 x2 x3 x4))))))

set_option maxHeartbeats 3500000 in
lemma trans21 (x : Co2 X) :
    d3 (tr21 x (d2 x)) = sq31 (d2 x) := by
  funext x0 x1 x2 x3 x4
  simp only [d3,tr21,d2,sq31]
  grind only

set_option maxHeartbeats 3500000 in
lemma trans22 (x : Co2 X) :
    d4 (tr22 x (d2 x)) = sq32 (d2 x) := by
  funext x0 x1 x2 x3 x4 x5
  simp only [d4,tr22,d2,sq32]
  grind only

set_option maxHeartbeats 3500000 in
lemma trans33 (x : Co3 X) :
    boundary6 (tr33 x (d3 x)) = sq43 (d3 x) := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  simp only [boundary6,tr33,d3,sq43]
  grind only

set_option maxHeartbeats 3500000 in
lemma trans42 (x : Co4 X) :
    boundary6 (tr42 x (d4 x)) = sq52 (d4 x) := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  simp only [boundary6,tr42,d4,sq52]
  grind only

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
variable {X : Type}
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
lemma cross33 (m b : Co3 X) (hm : d3 m = 0) :
    d5 (cup32 m b) = sq33 m + tr33 b (d3 b) + tr33 (m + b) (d3 b) := by
  funext x0 x1 x2 x3 x4 x5 x6
  have z0 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x4
  have z1 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x5
  have z2 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x6
  have z3 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x4) x5
  have z4 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x4) x6
  have z5 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x5) x6
  have z6 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x4) x5
  have z7 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x4) x6
  have z8 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x5) x6
  have z9 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x4) x5) x6
  have z10 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x4) x5
  have z11 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x4) x6
  have z12 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x5) x6
  have z13 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x4) x5) x6
  have z14 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x3) x4) x5) x6
  have z15 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x4) x5
  have z16 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x4) x6
  have z17 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x5) x6
  have z18 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x4) x5) x6
  have z19 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x3) x4) x5) x6
  have z20 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x2) x3) x4) x5) x6
  clear hm
  simp only [d5,cup32,sq33,tr33,d3,Pi.add_apply, Pi.zero_apply] at *
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
lemma cross42 (m b : Co4 X) (hm : d4 m = 0) :
    d5 (cup41 m b) = sq42 m + tr42 b (d4 b) + tr42 (m + b) (d4 b) := by
  funext x0 x1 x2 x3 x4 x5 x6
  have z0 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x4) x5
  have z1 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x4) x6
  have z2 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x5) x6
  have z3 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x4) x5) x6
  have z4 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x4) x5) x6
  have z5 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x4) x5) x6
  have z6 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x4) x5) x6
  clear hm
  simp only [d5,cup41,sq42,tr42,d4,Pi.add_apply, Pi.zero_apply] at *
  grind only

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
variable {X : Type}

lemma d2_cycle (b : Co2 X) (i j k l m : X) : cycle (d2 b) i j k l m := by
  unfold cycle d2
  grind only

def filling (b : Co2 X) : Co2 (Option X)
  | some i, some j, some k => b i j k
  | _,_,_ => 0

def coneA (b : Co2 X) : Co3 (Option X)
  | none,some j,some k,some l => b j k l
  | i,j,k,l => d2 (filling b) i j k l

lemma coneA_eq (b : Co2 X) : coneA b = d2 (filling b) := by
  funext i j k l
  cases i <;> cases j <;> cases k <;> cases l <;> simp [coneA,filling,d2]

def coneCorrection (b : Co2 X) (i j k l m n : X) :=
  correction (coneA b) none (some i) (some j) (some k) (some l) (some m) (some n)

/- Evaluate the degree-three identity on a cone with one new vertex. -/
set_option maxHeartbeats 5000000 in
lemma transCorrection (b : Co2 X) (i j k l m n o : X) :
    correction (d2 b) i j k l m n o + d5 (coneCorrection b) i j k l m n o =
    tr42 (tr22 b (d2 b)) (sq32 (d2 b)) i j k l m n o +
      tr33 (tr21 b (d2 b)) (sq31 (d2 b)) i j k l m n o := by
  let u : ℕ → Option X
    | 0 => none
    | 1 => some i
    | 2 => some j
    | 3 => some k
    | 4 => some l
    | 5 => some m
    | 6 => some n
    | _ => some o
  have h := adem32 (coneA b) u (by
    rw [coneA_eq]
    intro p q r s t
    exact d2_cycle _ _ _ _ _ _)
  refine Eq.trans ?_ h
  change correction (d2 b) i j k l m n o + d5 (coneCorrection b) i j k l m n o =
    (((correction (d2 b) i j k l m n o + coneCorrection b j k l m n o) +
      (coneCorrection b i k l m n o + coneCorrection b i j l m n o)) +
    ((coneCorrection b i j k m n o + coneCorrection b i j k l n o) +
      (coneCorrection b i j k l m o + coneCorrection b i j k l m n)))
  simp only [d5,add_assoc]

set_option synthInstance.maxSize 4096 in
lemma d5sum (u v : Co5 X) : d5 (u + v) = d5 u + d5 v := by
  funext i j k l m n o
  simp only [d5, Pi.add_apply]
  ac_rfl

set_option synthInstance.maxSize 4096 in
lemma d4sum (u v : Co4 X) : d4 (u + v) = d4 u + d4 v := by
  funext i j k l m n
  simp only [d4, Pi.add_apply]
  ac_rfl

set_option synthInstance.maxSize 4096 in
lemma d3sum (u v : Co3 X) : d3 (u + v) = d3 u + d3 v := by
  funext i j k l m
  simp only [d3, Pi.add_apply]
  ac_rfl

end ReLU53Work.ModTwo

/- Pass from the Adem relation on a cone to the secondary obstruction. -/
namespace ReLU53Work.ModTwo
variable {X : Type}

def stage4 (x : Co2 X) (b : Co4 X) (i j k l m : X) :=
  b i j k l m + tr22 x (d2 x) i j k l m

def stage3 (x : Co2 X) (c : Co3 X) (i j k l : X) :=
  c i j k l + tr21 x (d2 x) i j k l

def second (a : Co3 X) (b : Co4 X) (c : Co3 X) (i j k l m n o : X) :=
  correction a i j k l m n o + tr42 b (d4 b) i j k l m n o +
    tr33 c (d3 c) i j k l m n o

def transfer (x : Co2 X) (b : Co4 X) (c : Co3 X) (e : Co5 X) (i j k l m n : X) :=
  e i j k l m n + coneCorrection x i j k l m n +
    cup41 (stage4 x b) (tr22 x (d2 x)) i j k l m n +
    cup32 (stage3 x c) (tr21 x (d2 x)) i j k l m n

set_option synthInstance.maxSize 4096 in
lemma stage4_closed (x : Co2 X) (b : Co4 X) (hb : d4 b = sq32 (d2 x)) :
    d4 (stage4 x b) = 0 := by
  change d4 (b + tr22 x (d2 x)) = 0
  rw [d4sum,hb,trans22]
  funext i j k l m n
  exact twice _

set_option synthInstance.maxSize 4096 in
lemma stage3_closed (x : Co2 X) (c : Co3 X) (hc : d3 c = sq31 (d2 x)) :
    d3 (stage3 x c) = 0 := by
  change d3 (c + tr21 x (d2 x)) = 0
  rw [d3sum,hc,trans21]
  funext i j k l m
  exact twice _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem transfer_eq (x : Co2 X) (b : Co4 X) (c : Co3 X) (e : Co5 X)
    (hb : d4 b = sq32 (d2 x)) (hc : d3 c = sq31 (d2 x))
    (he : d5 e = second (d2 x) b c) :
    d5 (transfer x b c e) = sq42 (stage4 x b) + sq33 (stage3 x c) := by
  have h4 : stage4 x b + tr22 x (d2 x) = b := by
    funext i j k l m
    simp only [Pi.add_apply,stage4,add_assoc,twice,add_zero]
  have h3 : stage3 x c + tr21 x (d2 x) = c := by
    funext i j k l
    simp only [Pi.add_apply,stage3,add_assoc,twice,add_zero]
  change d5 (e + coneCorrection x + cup41 (stage4 x b) (tr22 x (d2 x)) +
    cup32 (stage3 x c) (tr21 x (d2 x))) = _
  rw [d5sum,d5sum,d5sum,he,cross42 _ _ (stage4_closed x b hb),
    cross33 _ _ (stage3_closed x c hc),h4,h3,trans22,trans21]
  funext i j k l m n o
  simp only [Pi.add_apply,second,hb,hc]
  have h := transCorrection x i j k l m n o
  grind only

set_option synthInstance.maxSize 4096 in
lemma exact_sq33 (u : Co2 X) : d5 (fun i j k l m n => u i j k * d2 u k l m n) = sq33 (d2 u) := by
  funext i j k l m n o
  simp only [d5,sq33,d2]
  grind only

def primitive (x : Co2 X) (b : Co4 X) (c : Co3 X) (e : Co5 X) (u : Co2 X)
    (i j k l m n : X) :=
  transfer x b c e i j k l m n + u i j k * d2 u k l m n

/- If the three lower equations lift and the degree-three class vanishes,
   Sq² of the degree-four class is a coboundary, with an explicit primitive. -/
set_option synthInstance.maxSize 4096 in
theorem primitive_eq (x : Co2 X) (b : Co4 X) (c : Co3 X) (e : Co5 X) (u : Co2 X)
    (hb : d4 b = sq32 (d2 x)) (hc : d3 c = sq31 (d2 x))
    (he : d5 e = second (d2 x) b c) (hu : d2 u = stage3 x c) :
    d5 (primitive x b c e u) = sq42 (stage4 x b) := by
  change d5 (transfer x b c e + (fun i j k l m n => u i j k * d2 u k l m n)) = _
  rw [d5sum,transfer_eq x b c e hb hc he,exact_sq33,hu]
  funext i j k l m n o
  simp only [Pi.add_apply,add_assoc,twice,add_zero]

end ReLU53Work.ModTwo

noncomputable section
namespace ReLU53Work.ModTwo
variable {X Y : Type}
abbrev Co0 (X : Type) := X → F
abbrev Co1 (X : Type) := X → X → F
def d0 (a : Co0 X) (x y : X) := a y + a x
def d1 (a : Co1 X) (x y z : X) := a y z + a x z + a x y

def res0 (f : Y → X) (a : Co0 X) (x0 : Y) := a (f x0)
def onZero0 (s : Set X) (a : Co0 X) := ∀ x0, x0 ∈ s → a x0 = 0

def res1 (f : Y → X) (a : Co1 X) (x0 x1 : Y) := a (f x0) (f x1)
def onZero1 (s : Set X) (a : Co1 X) := ∀ x0 x1, x0 ∈ s → x1 ∈ s → a x0 x1 = 0
def insert1 (p : X) (a : Co1 X) : Co0 X := a p
def mask1 (p : X) (a : Co0 X) (x0 : X) : F := by
  classical
  exact if x0 ≠ p then a x0 else 0

def res2 (f : Y → X) (a : Co2 X) (x0 x1 x2 : Y) := a (f x0) (f x1) (f x2)
def onZero2 (s : Set X) (a : Co2 X) := ∀ x0 x1 x2, x0 ∈ s → x1 ∈ s → x2 ∈ s → a x0 x1 x2 = 0
def insert2 (p : X) (a : Co2 X) : Co1 X := a p
def mask2 (p : X) (a : Co1 X) (x0 x1 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p then a x0 x1 else 0

def res3 (f : Y → X) (a : Co3 X) (x0 x1 x2 x3 : Y) := a (f x0) (f x1) (f x2) (f x3)
def onZero3 (s : Set X) (a : Co3 X) := ∀ x0 x1 x2 x3, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → a x0 x1 x2 x3 = 0
def insert3 (p : X) (a : Co3 X) : Co2 X := a p
def mask3 (p : X) (a : Co2 X) (x0 x1 x2 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p ∧ x2 ≠ p then a x0 x1 x2 else 0

def res4 (f : Y → X) (a : Co4 X) (x0 x1 x2 x3 x4 : Y) := a (f x0) (f x1) (f x2) (f x3) (f x4)
def onZero4 (s : Set X) (a : Co4 X) := ∀ x0 x1 x2 x3 x4, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → a x0 x1 x2 x3 x4 = 0
def insert4 (p : X) (a : Co4 X) : Co3 X := a p
def mask4 (p : X) (a : Co3 X) (x0 x1 x2 x3 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p ∧ x2 ≠ p ∧ x3 ≠ p then a x0 x1 x2 x3 else 0

def res5 (f : Y → X) (a : Co5 X) (x0 x1 x2 x3 x4 x5 : Y) := a (f x0) (f x1) (f x2) (f x3) (f x4) (f x5)
def onZero5 (s : Set X) (a : Co5 X) := ∀ x0 x1 x2 x3 x4 x5, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → a x0 x1 x2 x3 x4 x5 = 0
def insert5 (p : X) (a : Co5 X) : Co4 X := a p
def mask5 (p : X) (a : Co4 X) (x0 x1 x2 x3 x4 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p ∧ x2 ≠ p ∧ x3 ≠ p ∧ x4 ≠ p then a x0 x1 x2 x3 x4 else 0

def res6 (f : Y → X) (a : Co6 X) (x0 x1 x2 x3 x4 x5 x6 : Y) := a (f x0) (f x1) (f x2) (f x3) (f x4) (f x5) (f x6)
def onZero6 (s : Set X) (a : Co6 X) := ∀ x0 x1 x2 x3 x4 x5 x6, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → x6 ∈ s → a x0 x1 x2 x3 x4 x5 x6 = 0
def insert6 (p : X) (a : Co6 X) : Co5 X := a p
def mask6 (p : X) (a : Co5 X) (x0 x1 x2 x3 x4 x5 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p ∧ x2 ≠ p ∧ x3 ≠ p ∧ x4 ≠ p ∧ x5 ≠ p then a x0 x1 x2 x3 x4 x5 else 0

def res7 (f : Y → X) (a : Co7 X) (x0 x1 x2 x3 x4 x5 x6 x7 : Y) := a (f x0) (f x1) (f x2) (f x3) (f x4) (f x5) (f x6) (f x7)
def onZero7 (s : Set X) (a : Co7 X) := ∀ x0 x1 x2 x3 x4 x5 x6 x7, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → x6 ∈ s → x7 ∈ s → a x0 x1 x2 x3 x4 x5 x6 x7 = 0
def insert7 (p : X) (a : Co7 X) : Co6 X := a p
def mask7 (p : X) (a : Co6 X) (x0 x1 x2 x3 x4 x5 x6 : X) : F := by
  classical
  exact if x0 ≠ p ∧ x1 ≠ p ∧ x2 ≠ p ∧ x3 ≠ p ∧ x4 ≠ p ∧ x5 ≠ p ∧ x6 ≠ p then a x0 x1 x2 x3 x4 x5 x6 else 0
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d1_ins (p : X) (a : Co1 X) (s : Set X) (hp : p ∈ s)
    (h : onZero2 s (d1 a)) (x0 : X) (x1 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) :
    d0 (insert1 p a) x0 x1 = a x0 x1 := by
  have hz := h p x0 x1 hp h0 h1
  simp only [d1,d0,insert1] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d2_ins (p : X) (a : Co2 X) (s : Set X) (hp : p ∈ s)
    (h : onZero3 s (d2 a)) (x0 : X) (x1 : X) (x2 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) (h2 : x2 ∈ s) :
    d1 (insert2 p a) x0 x1 x2 = a x0 x1 x2 := by
  have hz := h p x0 x1 x2 hp h0 h1 h2
  simp only [d2,d1,insert2] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma dd2 (a : Co0 X) : d1 (d0 a) = 0 := by
  funext x0 x1 x2
  simp only [d1,d0,Pi.zero_apply]
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d3_ins (p : X) (a : Co3 X) (s : Set X) (hp : p ∈ s)
    (h : onZero4 s (d3 a)) (x0 : X) (x1 : X) (x2 : X) (x3 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) (h2 : x2 ∈ s) (h3 : x3 ∈ s) :
    d2 (insert3 p a) x0 x1 x2 x3 = a x0 x1 x2 x3 := by
  have hz := h p x0 x1 x2 x3 hp h0 h1 h2 h3
  simp only [d3,d2,insert3] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma dd3 (a : Co1 X) : d2 (d1 a) = 0 := by
  funext x0 x1 x2 x3
  simp only [d2,d1,Pi.zero_apply]
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d4_ins (p : X) (a : Co4 X) (s : Set X) (hp : p ∈ s)
    (h : onZero5 s (d4 a)) (x0 : X) (x1 : X) (x2 : X) (x3 : X) (x4 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) (h2 : x2 ∈ s) (h3 : x3 ∈ s) (h4 : x4 ∈ s) :
    d3 (insert4 p a) x0 x1 x2 x3 x4 = a x0 x1 x2 x3 x4 := by
  have hz := h p x0 x1 x2 x3 x4 hp h0 h1 h2 h3 h4
  simp only [d4,d3,insert4] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma dd4 (a : Co2 X) : d3 (d2 a) = 0 := by
  funext x0 x1 x2 x3 x4
  simp only [d3,d2,Pi.zero_apply]
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d5_ins (p : X) (a : Co5 X) (s : Set X) (hp : p ∈ s)
    (h : onZero6 s (d5 a)) (x0 : X) (x1 : X) (x2 : X) (x3 : X) (x4 : X) (x5 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) (h2 : x2 ∈ s) (h3 : x3 ∈ s) (h4 : x4 ∈ s) (h5 : x5 ∈ s) :
    d4 (insert5 p a) x0 x1 x2 x3 x4 x5 = a x0 x1 x2 x3 x4 x5 := by
  have hz := h p x0 x1 x2 x3 x4 x5 hp h0 h1 h2 h3 h4 h5
  simp only [d5,d4,insert5] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma dd5 (a : Co3 X) : d4 (d3 a) = 0 := by
  funext x0 x1 x2 x3 x4 x5
  simp only [d4,d3,Pi.zero_apply]
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in

lemma d6_ins (p : X) (a : Co6 X) (s : Set X) (hp : p ∈ s)
    (h : onZero7 s (boundary6 a)) (x0 : X) (x1 : X) (x2 : X) (x3 : X) (x4 : X) (x5 : X) (x6 : X)
    (h0 : x0 ∈ s) (h1 : x1 ∈ s) (h2 : x2 ∈ s) (h3 : x3 ∈ s) (h4 : x4 ∈ s) (h5 : x5 ∈ s) (h6 : x6 ∈ s) :
    d5 (insert6 p a) x0 x1 x2 x3 x4 x5 x6 = a x0 x1 x2 x3 x4 x5 x6 := by
  have hz := h p x0 x1 x2 x3 x4 x5 x6 hp h0 h1 h2 h3 h4 h5 h6
  simp only [boundary6,d5,insert6] at hz ⊢
  grind only

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma dd6 (a : Co4 X) : d5 (d4 a) = 0 := by
  funext x0 x1 x2 x3 x4 x5 x6
  simp only [d5,d4,Pi.zero_apply]
  grind only

end ReLU53Work.ModTwo
end

namespace ReLU53Work.ModTwo
variable {X : Type}
def Supported0 (s : Set X) (a : Co0 X) := ∀ p ∈ s, onZero0 (s \ {p}) a
def Supported1 (s : Set X) (a : Co1 X) := ∀ p ∈ s, onZero1 (s \ {p}) a
def Supported2 (s : Set X) (a : Co2 X) := ∀ p ∈ s, onZero2 (s \ {p}) a
def Supported3 (s : Set X) (a : Co3 X) := ∀ p ∈ s, onZero3 (s \ {p}) a
def Supported4 (s : Set X) (a : Co4 X) := ∀ p ∈ s, onZero4 (s \ {p}) a
def Supported5 (s : Set X) (a : Co5 X) := ∀ p ∈ s, onZero5 (s \ {p}) a
def Supported6 (s : Set X) (a : Co6 X) := ∀ p ∈ s, onZero6 (s \ {p}) a
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol1 (s : Set X) := ∀ a : Co1 X, onZero2 s (d1 a) → Supported1 s a →
  ∃ b : Co0 X, (∀ x0 x1, x0 ∈ s → x1 ∈ s → d0 b x0 x1 = a x0 x1) ∧ Supported0 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol2 (s : Set X) := ∀ a : Co2 X, onZero3 s (d2 a) → Supported2 s a →
  ∃ b : Co1 X, (∀ x0 x1 x2, x0 ∈ s → x1 ∈ s → x2 ∈ s → d1 b x0 x1 x2 = a x0 x1 x2) ∧ Supported1 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol3 (s : Set X) := ∀ a : Co3 X, onZero4 s (d3 a) → Supported3 s a →
  ∃ b : Co2 X, (∀ x0 x1 x2 x3, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → d2 b x0 x1 x2 x3 = a x0 x1 x2 x3) ∧ Supported2 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol4 (s : Set X) := ∀ a : Co4 X, onZero5 s (d4 a) → Supported4 s a →
  ∃ b : Co3 X, (∀ x0 x1 x2 x3 x4, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → d3 b x0 x1 x2 x3 x4 = a x0 x1 x2 x3 x4) ∧ Supported3 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol5 (s : Set X) := ∀ a : Co5 X, onZero6 s (d5 a) → Supported5 s a →
  ∃ b : Co4 X, (∀ x0 x1 x2 x3 x4 x5, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → d4 b x0 x1 x2 x3 x4 x5 = a x0 x1 x2 x3 x4 x5) ∧ Supported4 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def Sol6 (s : Set X) := ∀ a : Co6 X, onZero7 s (boundary6 a) → Supported6 s a →
  ∃ b : Co5 X, (∀ x0 x1 x2 x3 x4 x5 x6, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → x6 ∈ s → d5 b x0 x1 x2 x3 x4 x5 x6 = a x0 x1 x2 x3 x4 x5 x6) ∧ Supported5 s b

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol1_one (p : X) : Sol1 ({p} : Set X) := by
  intro a ha _
  refine ⟨insert1 p a, d1_ins p a _ (Set.mem_singleton p) ha,?_⟩
  rintro q hq x0 h0
  exact False.elim (h0.2 (show x0 = q from (Set.mem_singleton_iff.mp h0.1).trans
    (Set.mem_singleton_iff.mp hq).symm))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol2_one (p : X) : Sol2 ({p} : Set X) := by
  intro a ha _
  refine ⟨insert2 p a, d2_ins p a _ (Set.mem_singleton p) ha,?_⟩
  rintro q hq x0 x1 h0 h1
  exact False.elim (h0.2 (show x0 = q from (Set.mem_singleton_iff.mp h0.1).trans
    (Set.mem_singleton_iff.mp hq).symm))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol3_one (p : X) : Sol3 ({p} : Set X) := by
  intro a ha _
  refine ⟨insert3 p a, d3_ins p a _ (Set.mem_singleton p) ha,?_⟩
  rintro q hq x0 x1 x2 h0 h1 h2
  exact False.elim (h0.2 (show x0 = q from (Set.mem_singleton_iff.mp h0.1).trans
    (Set.mem_singleton_iff.mp hq).symm))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol2_step (s : Set X) (p : X) (hp : p ∈ s) (hs : Sol1 (s \ {p})) : Sol2 s := by
  intro a ha sa
  let b := insert2 p a
  have db := d2_ins p a s hp ha
  have hb : onZero2 (s \ {p}) (d1 b) := by
    intro x0 x1 x2 h0 h1 h2
    exact (db x0 x1 x2 (h0.1) (h1.1) (h2.1)).trans (sa p hp x0 x1 x2 h0 h1 h2)
  have sb : Supported1 (s \ {p}) b := by
    intro q hq x0 x1 h0 h1
    have hpq : p ≠ q := Ne.symm (show q ≠ p from hq.2)
    exact sa q hq.1 p x0 x1 ⟨hp,hpq⟩ ⟨h0.1.1,h0.2⟩ ⟨h1.1.1,h1.2⟩
  obtain ⟨c,dc,sc⟩ := hs b hb sb
  let u := mask1 p c
  refine ⟨b + d0 u, ?_, ?_⟩
  · intro x0 x1 x2 h0 h1 h2
    have h : d1 (b + d0 u) x0 x1 x2 =
        d1 b x0 x1 x2 + d1 (d0 u) x0 x1 x2 := by
      simp only [d1,Pi.add_apply]
      ac_rfl
    rw [h,dd2]
    simp only [Pi.zero_apply,add_zero]
    exact db x0 x1 x2 h0 h1 h2
  · intro q hq x0 x1 h0 h1
    simp only [Pi.add_apply]
    by_cases e : q = p
    · subst q
      have h : d0 u x0 x1 = d0 c x0 x1 := by
        simp only [d0,u,mask1]
        have e0 : x0 ≠ p := h0.2
        have e1 : x1 ≠ p := h1.2
        simp [e0,e1]
      rw [h,dc x0 x1 h0 h1]
      exact twice _
    · have z : onZero0 (s \ {q}) u := by
        intro y0 g0
        unfold u mask1
        split
        · rename_i he
          have k0 := he
          exact sc q ⟨hq,e⟩ y0 ⟨⟨g0.1,k0⟩,g0.2⟩
        · rfl
      have h : b x0 x1 = 0 :=
        sa q hq p x0 x1 ⟨hp,Ne.symm e⟩ h0 h1
      rw [h,zero_add]
      simp only [d0,z x0 h0,z x1 h1,zero_add]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol3_step (s : Set X) (p : X) (hp : p ∈ s) (hs : Sol2 (s \ {p})) : Sol3 s := by
  intro a ha sa
  let b := insert3 p a
  have db := d3_ins p a s hp ha
  have hb : onZero3 (s \ {p}) (d2 b) := by
    intro x0 x1 x2 x3 h0 h1 h2 h3
    exact (db x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)).trans (sa p hp x0 x1 x2 x3 h0 h1 h2 h3)
  have sb : Supported2 (s \ {p}) b := by
    intro q hq x0 x1 x2 h0 h1 h2
    have hpq : p ≠ q := Ne.symm (show q ≠ p from hq.2)
    exact sa q hq.1 p x0 x1 x2 ⟨hp,hpq⟩ ⟨h0.1.1,h0.2⟩ ⟨h1.1.1,h1.2⟩ ⟨h2.1.1,h2.2⟩
  obtain ⟨c,dc,sc⟩ := hs b hb sb
  let u := mask2 p c
  refine ⟨b + d1 u, ?_, ?_⟩
  · intro x0 x1 x2 x3 h0 h1 h2 h3
    have h : d2 (b + d1 u) x0 x1 x2 x3 =
        d2 b x0 x1 x2 x3 + d2 (d1 u) x0 x1 x2 x3 := by
      simp only [d2,Pi.add_apply]
      ac_rfl
    rw [h,dd3]
    simp only [Pi.zero_apply,add_zero]
    exact db x0 x1 x2 x3 h0 h1 h2 h3
  · intro q hq x0 x1 x2 h0 h1 h2
    simp only [Pi.add_apply]
    by_cases e : q = p
    · subst q
      have h : d1 u x0 x1 x2 = d1 c x0 x1 x2 := by
        simp only [d1,u,mask2]
        have e0 : x0 ≠ p := h0.2
        have e1 : x1 ≠ p := h1.2
        have e2 : x2 ≠ p := h2.2
        simp [e0,e1,e2]
      rw [h,dc x0 x1 x2 h0 h1 h2]
      exact twice _
    · have z : onZero1 (s \ {q}) u := by
        intro y0 y1 g0 g1
        unfold u mask2
        split
        · rename_i he
          obtain ⟨k0,k1⟩ := he
          exact sc q ⟨hq,e⟩ y0 y1 ⟨⟨g0.1,k0⟩,g0.2⟩ ⟨⟨g1.1,k1⟩,g1.2⟩
        · rfl
      have h : b x0 x1 x2 = 0 :=
        sa q hq p x0 x1 x2 ⟨hp,Ne.symm e⟩ h0 h1 h2
      rw [h,zero_add]
      simp only [d1,z x0 x1 h0 h1,z x0 x2 h0 h2,z x1 x2 h1 h2,zero_add]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol4_step (s : Set X) (p : X) (hp : p ∈ s) (hs : Sol3 (s \ {p})) : Sol4 s := by
  intro a ha sa
  let b := insert4 p a
  have db := d4_ins p a s hp ha
  have hb : onZero4 (s \ {p}) (d3 b) := by
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    exact (db x0 x1 x2 x3 x4 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1)).trans (sa p hp x0 x1 x2 x3 x4 h0 h1 h2 h3 h4)
  have sb : Supported3 (s \ {p}) b := by
    intro q hq x0 x1 x2 x3 h0 h1 h2 h3
    have hpq : p ≠ q := Ne.symm (show q ≠ p from hq.2)
    exact sa q hq.1 p x0 x1 x2 x3 ⟨hp,hpq⟩ ⟨h0.1.1,h0.2⟩ ⟨h1.1.1,h1.2⟩ ⟨h2.1.1,h2.2⟩ ⟨h3.1.1,h3.2⟩
  obtain ⟨c,dc,sc⟩ := hs b hb sb
  let u := mask3 p c
  refine ⟨b + d2 u, ?_, ?_⟩
  · intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    have h : d3 (b + d2 u) x0 x1 x2 x3 x4 =
        d3 b x0 x1 x2 x3 x4 + d3 (d2 u) x0 x1 x2 x3 x4 := by
      simp only [d3,Pi.add_apply]
      ac_rfl
    rw [h,dd4]
    simp only [Pi.zero_apply,add_zero]
    exact db x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  · intro q hq x0 x1 x2 x3 h0 h1 h2 h3
    simp only [Pi.add_apply]
    by_cases e : q = p
    · subst q
      have h : d2 u x0 x1 x2 x3 = d2 c x0 x1 x2 x3 := by
        simp only [d2,u,mask3]
        have e0 : x0 ≠ p := h0.2
        have e1 : x1 ≠ p := h1.2
        have e2 : x2 ≠ p := h2.2
        have e3 : x3 ≠ p := h3.2
        simp [e0,e1,e2,e3]
      rw [h,dc x0 x1 x2 x3 h0 h1 h2 h3]
      exact twice _
    · have z : onZero2 (s \ {q}) u := by
        intro y0 y1 y2 g0 g1 g2
        unfold u mask3
        split
        · rename_i he
          obtain ⟨k0,k1,k2⟩ := he
          exact sc q ⟨hq,e⟩ y0 y1 y2 ⟨⟨g0.1,k0⟩,g0.2⟩ ⟨⟨g1.1,k1⟩,g1.2⟩ ⟨⟨g2.1,k2⟩,g2.2⟩
        · rfl
      have h : b x0 x1 x2 x3 = 0 :=
        sa q hq p x0 x1 x2 x3 ⟨hp,Ne.symm e⟩ h0 h1 h2 h3
      rw [h,zero_add]
      simp only [d2,z x0 x1 x2 h0 h1 h2,z x0 x1 x3 h0 h1 h3,z x0 x2 x3 h0 h2 h3,z x1 x2 x3 h1 h2 h3,zero_add]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol5_step (s : Set X) (p : X) (hp : p ∈ s) (hs : Sol4 (s \ {p})) : Sol5 s := by
  intro a ha sa
  let b := insert5 p a
  have db := d5_ins p a s hp ha
  have hb : onZero5 (s \ {p}) (d4 b) := by
    intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    exact (db x0 x1 x2 x3 x4 x5 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1) (h5.1)).trans (sa p hp x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5)
  have sb : Supported4 (s \ {p}) b := by
    intro q hq x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    have hpq : p ≠ q := Ne.symm (show q ≠ p from hq.2)
    exact sa q hq.1 p x0 x1 x2 x3 x4 ⟨hp,hpq⟩ ⟨h0.1.1,h0.2⟩ ⟨h1.1.1,h1.2⟩ ⟨h2.1.1,h2.2⟩ ⟨h3.1.1,h3.2⟩ ⟨h4.1.1,h4.2⟩
  obtain ⟨c,dc,sc⟩ := hs b hb sb
  let u := mask4 p c
  refine ⟨b + d3 u, ?_, ?_⟩
  · intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have h : d4 (b + d3 u) x0 x1 x2 x3 x4 x5 =
        d4 b x0 x1 x2 x3 x4 x5 + d4 (d3 u) x0 x1 x2 x3 x4 x5 := by
      simp only [d4,Pi.add_apply]
      ac_rfl
    rw [h,dd5]
    simp only [Pi.zero_apply,add_zero]
    exact db x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  · intro q hq x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    simp only [Pi.add_apply]
    by_cases e : q = p
    · subst q
      have h : d3 u x0 x1 x2 x3 x4 = d3 c x0 x1 x2 x3 x4 := by
        simp only [d3,u,mask4]
        have e0 : x0 ≠ p := h0.2
        have e1 : x1 ≠ p := h1.2
        have e2 : x2 ≠ p := h2.2
        have e3 : x3 ≠ p := h3.2
        have e4 : x4 ≠ p := h4.2
        simp [e0,e1,e2,e3,e4]
      rw [h,dc x0 x1 x2 x3 x4 h0 h1 h2 h3 h4]
      exact twice _
    · have z : onZero3 (s \ {q}) u := by
        intro y0 y1 y2 y3 g0 g1 g2 g3
        unfold u mask4
        split
        · rename_i he
          obtain ⟨k0,k1,k2,k3⟩ := he
          exact sc q ⟨hq,e⟩ y0 y1 y2 y3 ⟨⟨g0.1,k0⟩,g0.2⟩ ⟨⟨g1.1,k1⟩,g1.2⟩ ⟨⟨g2.1,k2⟩,g2.2⟩ ⟨⟨g3.1,k3⟩,g3.2⟩
        · rfl
      have h : b x0 x1 x2 x3 x4 = 0 :=
        sa q hq p x0 x1 x2 x3 x4 ⟨hp,Ne.symm e⟩ h0 h1 h2 h3 h4
      rw [h,zero_add]
      simp only [d3,z x0 x1 x2 x3 h0 h1 h2 h3,z x0 x1 x2 x4 h0 h1 h2 h4,z x0 x1 x3 x4 h0 h1 h3 h4,z x0 x2 x3 x4 h0 h2 h3 h4,z x1 x2 x3 x4 h1 h2 h3 h4,zero_add]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma sol6_step (s : Set X) (p : X) (hp : p ∈ s) (hs : Sol5 (s \ {p})) : Sol6 s := by
  intro a ha sa
  let b := insert6 p a
  have db := d6_ins p a s hp ha
  have hb : onZero6 (s \ {p}) (d5 b) := by
    intro x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
    exact (db x0 x1 x2 x3 x4 x5 x6 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1) (h5.1) (h6.1)).trans (sa p hp x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6)
  have sb : Supported5 (s \ {p}) b := by
    intro q hq x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have hpq : p ≠ q := Ne.symm (show q ≠ p from hq.2)
    exact sa q hq.1 p x0 x1 x2 x3 x4 x5 ⟨hp,hpq⟩ ⟨h0.1.1,h0.2⟩ ⟨h1.1.1,h1.2⟩ ⟨h2.1.1,h2.2⟩ ⟨h3.1.1,h3.2⟩ ⟨h4.1.1,h4.2⟩ ⟨h5.1.1,h5.2⟩
  obtain ⟨c,dc,sc⟩ := hs b hb sb
  let u := mask5 p c
  refine ⟨b + d4 u, ?_, ?_⟩
  · intro x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
    have h : d5 (b + d4 u) x0 x1 x2 x3 x4 x5 x6 =
        d5 b x0 x1 x2 x3 x4 x5 x6 + d5 (d4 u) x0 x1 x2 x3 x4 x5 x6 := by
      simp only [d5,Pi.add_apply]
      ac_rfl
    rw [h,dd6]
    simp only [Pi.zero_apply,add_zero]
    exact db x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
  · intro q hq x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [Pi.add_apply]
    by_cases e : q = p
    · subst q
      have h : d4 u x0 x1 x2 x3 x4 x5 = d4 c x0 x1 x2 x3 x4 x5 := by
        simp only [d4,u,mask5]
        have e0 : x0 ≠ p := h0.2
        have e1 : x1 ≠ p := h1.2
        have e2 : x2 ≠ p := h2.2
        have e3 : x3 ≠ p := h3.2
        have e4 : x4 ≠ p := h4.2
        have e5 : x5 ≠ p := h5.2
        simp [e0,e1,e2,e3,e4,e5]
      rw [h,dc x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5]
      exact twice _
    · have z : onZero4 (s \ {q}) u := by
        intro y0 y1 y2 y3 y4 g0 g1 g2 g3 g4
        unfold u mask5
        split
        · rename_i he
          obtain ⟨k0,k1,k2,k3,k4⟩ := he
          exact sc q ⟨hq,e⟩ y0 y1 y2 y3 y4 ⟨⟨g0.1,k0⟩,g0.2⟩ ⟨⟨g1.1,k1⟩,g1.2⟩ ⟨⟨g2.1,k2⟩,g2.2⟩ ⟨⟨g3.1,k3⟩,g3.2⟩ ⟨⟨g4.1,k4⟩,g4.2⟩
        · rfl
      have h : b x0 x1 x2 x3 x4 x5 = 0 :=
        sa q hq p x0 x1 x2 x3 x4 x5 ⟨hp,Ne.symm e⟩ h0 h1 h2 h3 h4 h5
      rw [h,zero_add]
      simp only [d4,z x0 x1 x2 x3 x4 h0 h1 h2 h3 h4,z x0 x1 x2 x3 x5 h0 h1 h2 h3 h5,z x0 x1 x2 x4 x5 h0 h1 h2 h4 h5,z x0 x1 x3 x4 x5 h0 h1 h3 h4 h5,z x0 x2 x3 x4 x5 h0 h2 h3 h4 h5,z x1 x2 x3 x4 x5 h1 h2 h3 h4 h5,zero_add]

end ReLU53Work.ModTwo

/- Work relative to all proper faces of the four-colour simplex. -/
namespace ReLU53Work.ModTwo
abbrev Color := Fin 4

def corner (i j k : Color) : F :=
  if i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

def orient : Co3 Color := d2 corner

set_option maxHeartbeats 5000000 in
lemma orient_supported : Supported3 Set.univ orient := by
  simp only [Supported3,onZero3,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_univ,
    true_and,forall_const]
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma solve4 : Sol4 (Set.univ : Set Color) := by
  apply sol4_step _ 0 (Set.mem_univ _)
  apply sol3_step _ 1 (by decide)
  apply sol2_step _ 2 (by decide)
  have e : (((Set.univ : Set Color) \ {0}) \ {1}) \ {2} = {3} := by
    ext i
    fin_cases i <;> decide
  rw [e]
  exact sol1_one _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma fill4 (a : Co4 Color) (ha : d4 a = 0) (sa : Supported4 Set.univ a) :
    ∃ b : Co3 Color, d3 b = a ∧ Supported3 Set.univ b := by
  have hz : onZero5 Set.univ (d4 a) := by
    rw [ha]
    intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    rfl
  obtain ⟨b,hb,sb⟩ := solve4 a hz sa
  refine ⟨b,?_,sb⟩
  funext x0 x1 x2 x3 x4
  exact hb x0 x1 x2 x3 x4 (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma solve5 : Sol5 (Set.univ : Set Color) := by
  apply sol5_step _ 0 (Set.mem_univ _)
  apply sol4_step _ 1 (by decide)
  apply sol3_step _ 2 (by decide)
  have e : (((Set.univ : Set Color) \ {0}) \ {1}) \ {2} = {3} := by
    ext i
    fin_cases i <;> decide
  rw [e]
  exact sol2_one _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma fill5 (a : Co5 Color) (ha : d5 a = 0) (sa : Supported5 Set.univ a) :
    ∃ b : Co4 Color, d4 b = a ∧ Supported4 Set.univ b := by
  have hz : onZero6 Set.univ (d5 a) := by
    rw [ha]
    intro x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
    rfl
  obtain ⟨b,hb,sb⟩ := solve5 a hz sa
  refine ⟨b,?_,sb⟩
  funext x0 x1 x2 x3 x4 x5
  exact hb x0 x1 x2 x3 x4 x5 (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma solve6 : Sol6 (Set.univ : Set Color) := by
  apply sol6_step _ 0 (Set.mem_univ _)
  apply sol5_step _ 1 (by decide)
  apply sol4_step _ 2 (by decide)
  have e : (((Set.univ : Set Color) \ {0}) \ {1}) \ {2} = {3} := by
    ext i
    fin_cases i <;> decide
  rw [e]
  exact sol3_one _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma fill6 (a : Co6 Color) (ha : boundary6 a = 0) (sa : Supported6 Set.univ a) :
    ∃ b : Co5 Color, d5 b = a ∧ Supported5 Set.univ b := by
  have hz : onZero7 Set.univ (boundary6 a) := by
    rw [ha]
    intro x0 x1 x2 x3 x4 x5 x6 x7 h0 h1 h2 h3 h4 h5 h6 h7
    rfl
  obtain ⟨b,hb,sb⟩ := solve6 a hz sa
  refine ⟨b,?_,sb⟩
  funext x0 x1 x2 x3 x4 x5 x6
  exact hb x0 x1 x2 x3 x4 x5 x6 (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma supported3_iff (a : Co3 Color) :
    Supported3 Set.univ a ↔ ∀ p : Color,
      res3 (fun x : {y : Color // y ≠ p} => x.val) a = 0 := by
  constructor
  · intro h p
    funext x0 x1 x2 x3
    exact h p (Set.mem_univ _) x0.val x1.val x2.val x3.val
      ⟨Set.mem_univ _,x0.property⟩ ⟨Set.mem_univ _,x1.property⟩ ⟨Set.mem_univ _,x2.property⟩ ⟨Set.mem_univ _,x3.property⟩
  · intro h p _ x0 x1 x2 x3 h0 h1 h2 h3
    exact congrArg (fun f : Co3 {y : Color // y ≠ p} => f ⟨x0,h0.2⟩ ⟨x1,h1.2⟩ ⟨x2,h2.2⟩ ⟨x3,h3.2⟩) (h p)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma supported4_iff (a : Co4 Color) :
    Supported4 Set.univ a ↔ ∀ p : Color,
      res4 (fun x : {y : Color // y ≠ p} => x.val) a = 0 := by
  constructor
  · intro h p
    funext x0 x1 x2 x3 x4
    exact h p (Set.mem_univ _) x0.val x1.val x2.val x3.val x4.val
      ⟨Set.mem_univ _,x0.property⟩ ⟨Set.mem_univ _,x1.property⟩ ⟨Set.mem_univ _,x2.property⟩ ⟨Set.mem_univ _,x3.property⟩ ⟨Set.mem_univ _,x4.property⟩
  · intro h p _ x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    exact congrArg (fun f : Co4 {y : Color // y ≠ p} => f ⟨x0,h0.2⟩ ⟨x1,h1.2⟩ ⟨x2,h2.2⟩ ⟨x3,h3.2⟩ ⟨x4,h4.2⟩) (h p)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma supported5_iff (a : Co5 Color) :
    Supported5 Set.univ a ↔ ∀ p : Color,
      res5 (fun x : {y : Color // y ≠ p} => x.val) a = 0 := by
  constructor
  · intro h p
    funext x0 x1 x2 x3 x4 x5
    exact h p (Set.mem_univ _) x0.val x1.val x2.val x3.val x4.val x5.val
      ⟨Set.mem_univ _,x0.property⟩ ⟨Set.mem_univ _,x1.property⟩ ⟨Set.mem_univ _,x2.property⟩ ⟨Set.mem_univ _,x3.property⟩ ⟨Set.mem_univ _,x4.property⟩ ⟨Set.mem_univ _,x5.property⟩
  · intro h p _ x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    exact congrArg (fun f : Co5 {y : Color // y ≠ p} => f ⟨x0,h0.2⟩ ⟨x1,h1.2⟩ ⟨x2,h2.2⟩ ⟨x3,h3.2⟩ ⟨x4,h4.2⟩ ⟨x5,h5.2⟩) (h p)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma supported6_iff (a : Co6 Color) :
    Supported6 Set.univ a ↔ ∀ p : Color,
      res6 (fun x : {y : Color // y ≠ p} => x.val) a = 0 := by
  constructor
  · intro h p
    funext x0 x1 x2 x3 x4 x5 x6
    exact h p (Set.mem_univ _) x0.val x1.val x2.val x3.val x4.val x5.val x6.val
      ⟨Set.mem_univ _,x0.property⟩ ⟨Set.mem_univ _,x1.property⟩ ⟨Set.mem_univ _,x2.property⟩ ⟨Set.mem_univ _,x3.property⟩ ⟨Set.mem_univ _,x4.property⟩ ⟨Set.mem_univ _,x5.property⟩ ⟨Set.mem_univ _,x6.property⟩
  · intro h p _ x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
    exact congrArg (fun f : Co6 {y : Color // y ≠ p} => f ⟨x0,h0.2⟩ ⟨x1,h1.2⟩ ⟨x2,h2.2⟩ ⟨x3,h3.2⟩ ⟨x4,h4.2⟩ ⟨x5,h5.2⟩ ⟨x6,h6.2⟩) (h p)

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
variable {X : Type}

set_option synthInstance.maxSize 4096 in
lemma sq31_zero : sq31 (0 : Co3 X) = 0 := by
  funext i j k l m
  simp [sq31]

set_option synthInstance.maxSize 4096 in
lemma sq32_zero : sq32 (0 : Co3 X) = 0 := by
  funext i j k l m n
  simp [sq32]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
lemma second_zero : second (0 : Co3 X) 0 0 = 0 := by
  funext i j k l m n o
  simp [second,correction,tr42,tr33]

set_option synthInstance.maxSize 4096 in
lemma second_closed (a : Co3 X) (b : Co4 X) (c : Co3 X)
    (ha : d3 a = 0) (hb : d4 b = sq32 a) (hc : d3 c = sq31 a) :
    boundary6 (second a b c) = 0 := by
  funext i j k l m n o p
  let u : ℕ → X
    | 0 => i
    | 1 => j
    | 2 => k
    | 3 => l
    | 4 => m
    | 5 => n
    | 6 => o
    | _ => p
  have h := adem32 a u (by
    intro r s t v w
    have hz : d3 a (u r) (u s) (u t) (u v) (u w) = 0 := by rw [ha]; rfl
    simpa only [d3,cycle,add_assoc] using hz)
  change boundary6 (correction a) i j k l m n o p =
    sq52 (sq32 a) i j k l m n o p + sq43 (sq31 a) i j k l m n o p at h
  have eq : boundary6 (second a b c) i j k l m n o p =
      boundary6 (correction a) i j k l m n o p +
      boundary6 (tr42 b (d4 b)) i j k l m n o p +
      boundary6 (tr33 c (d3 c)) i j k l m n o p := by
    simp only [boundary6,second]
    ac_rfl
  rw [eq,h,trans42,trans33,hb,hc]
  simp only [Pi.zero_apply]
  grind only

structure Decoration where
  b : Co4 Color
  c : Co3 Color
  e : Co5 Color
  hb : d4 b = sq32 orient
  hc : d3 c = sq31 orient
  he : d5 e = second orient b c
  sb : Supported4 Set.univ b
  sc : Supported3 Set.univ c
  se : Supported5 Set.univ e

set_option synthInstance.maxSize 4096 in
theorem decoration_exists : Nonempty Decoration := by
  have so := (supported3_iff _).mp orient_supported
  have h5 : d5 (sq32 orient) = 0 := by
    rw [orient,← trans22,dd6]
  have h4 : d4 (sq31 orient) = 0 := by
    rw [orient,← trans21,dd5]
  obtain ⟨b,hb,sb⟩ := fill5 _ h5 (by
    rw [supported5_iff]
    intro p
    change sq32 (res3 (fun x : {y : Color // y ≠ p} => x.val) orient) = 0
    rw [so]
    exact sq32_zero)
  obtain ⟨c,hc,sc⟩ := fill4 _ h4 (by
    rw [supported4_iff]
    intro p
    change sq31 (res3 (fun x : {y : Color // y ≠ p} => x.val) orient) = 0
    rw [so]
    exact sq31_zero)
  have h6 := second_closed orient b c (dd4 corner) hb hc
  obtain ⟨e,he,se⟩ := fill6 _ h6 (by
    rw [supported6_iff]
    intro p
    let f (x : {y : Color // y ≠ p}) := x.val
    change second (res3 f orient) (res4 f b) (res3 f c) = 0
    rw [so p,(supported4_iff _).mp sb p,(supported3_iff _).mp sc p]
    exact second_zero)
  exact ⟨⟨b,c,e,hb,hc,he,sb,sc,se⟩⟩

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An Alexander–Spanier equation holds on all tuples sufficiently near
    each diagonal point. Using streams lets different degrees share a test. -/
def Near (P : (ℕ → X) → Prop) :=
  ∀ x : X, ∃ s ∈ 𝓝 x, ∀ u : ℕ → X, (∀ n, u n ∈ s) → P u

lemma Near.imp {P Q : (ℕ → X) → Prop} (hp : Near P) (h : ∀ u, P u → Q u) : Near Q := by
  intro x
  obtain ⟨s,hs,k⟩ := hp x
  exact ⟨s,hs,fun u hu => h u (k u hu)⟩

lemma Near.both {P Q : (ℕ → X) → Prop} (hp : Near P) (hq : Near Q) :
    Near (fun u => P u ∧ Q u) := by
  intro x
  obtain ⟨s,hs,k⟩ := hp x
  obtain ⟨t,ht,l⟩ := hq x
  exact ⟨s ∩ t,Filter.inter_mem hs ht,fun u hu =>
    ⟨k u (fun n => (hu n).1),l u (fun n => (hu n).2)⟩⟩

lemma Near.map {P : (ℕ → X) → Prop} (hp : Near P) (f : Y → X) (hf : Continuous f) :
    Near (fun u : ℕ → Y => P (f ∘ u)) := by
  intro y
  obtain ⟨s,hs,k⟩ := hp (f y)
  exact ⟨f ⁻¹' s,hf.continuousAt.preimage_mem_nhds hs,fun u hu => k _ hu⟩

def ClosedOn (a : Co3 X) (b : Co4 X) (c : Co3 X) (e : Co5 X) :=
  Near (fun u : ℕ → X =>
    d3 (res3 u a) = 0 ∧
    d4 (res4 u b) = sq32 (res3 u a) ∧
    d3 (res3 u c) = sq31 (res3 u a) ∧
    d5 (res5 u e) = second (res3 u a) (res4 u b) (res3 u c))

lemma ClosedOn.pull {a : Co3 X} {b : Co4 X} {c : Co3 X} {e : Co5 X}
    (h : ClosedOn a b c e) (f : Y → X) (hf : Continuous f) :
    ClosedOn (res3 f a) (res4 f b) (res3 f c) (res5 f e) := by
  unfold ClosedOn at *
  exact h.map f hf

def Z3 (a : Co3 X) := Near (fun u : ℕ → X => d3 (res3 u a) = 0)
def Z4 (b : Co4 X) := Near (fun u : ℕ → X => d4 (res4 u b) = 0)
def Anti3 (a : Co3 X) (x : Co2 X) :=
  Near (fun u : ℕ → X => d2 (res2 u x) = res3 u a)
def Exact4 (b : Co4 X) :=
  ∃ x : Co3 X, Near (fun u : ℕ → X => d3 (res3 u x) = res4 u b)
end ReLU53Work.ModTwo

/- At a coordinate tie the support condition makes the local equations independent of the choice. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped Quaternion
abbrev H := {q : ℍ // q ≠ 0}

def coord (q : H) : Color → ℝ := ![q.val.re,q.val.imI,q.val.imJ,q.val.imK]

lemma coord_cont (i : Color) : Continuous (fun q : H => coord q i) := by
  fin_cases i
  · exact Quaternion.continuous_re.comp continuous_subtype_val
  · exact Quaternion.continuous_imI.comp continuous_subtype_val
  · exact Quaternion.continuous_imJ.comp continuous_subtype_val
  · exact Quaternion.continuous_imK.comp continuous_subtype_val

lemma some_coord (q : H) : ∃ i, coord q i ≠ 0 := by
  by_contra! h
  exact q.property (Quaternion.ext _ _ (h 0) (h 1) (h 2) (h 3))

noncomputable section
def pick (q : H) : Color :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => |coord q i|) Finset.univ_nonempty)

lemma pick_ge (q : H) (i : Color) : |coord q i| ≤ |coord q (pick q)| :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun i => |coord q i|)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def bright (q : H) : Prop := 0 < coord q (pick q)

lemma local_colors (q : H) :
    (∃ s ∈ 𝓝 q, ∀ u ∈ s, bright u) ∨
      (∃ i : Color, ∃ s ∈ 𝓝 q, ∀ u ∈ s, bright u → pick u ≠ i) := by
  by_cases h : ∀ i, 0 < coord q i
  · left
    refine ⟨⋂ i, {u : H | 0 < coord u i},?_,fun u hu => mem_iInter.mp hu (pick u)⟩
    exact Filter.iInter_mem.mpr (fun i => (isOpen_lt continuous_const (coord_cont i)).mem_nhds (h i))
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := some_coord q
  right
  have hp := hi.trans_lt (abs_pos.mpr hj)
  refine ⟨i,{u : H | coord u i < |coord u j|},
    (isOpen_lt (coord_cont i) (coord_cont j).abs).mem_nhds hp,?_⟩
  intro u hu hb he
  change coord u i < |coord u j| at hu
  have h' := pick_ge u j
  rw [abs_of_pos hb,he] at h'
  exact (not_lt.mpr h') hu

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def paint3 (a : Co3 Color) (x0 x1 x2 x3 : H) : F := by
  classical
  exact if bright x0 ∧ bright x1 ∧ bright x2 ∧ bright x3
    then a (pick x0) (pick x1) (pick x2) (pick x3) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma full3 (a : Co3 Color) (u : ℕ → H) (h : ∀ n, bright (u n)) :
    res3 u (paint3 a) = res3 (pick ∘ u) a := by
  funext x0 x1 x2 x3
  simp [res3,paint3,h]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma miss3 (a : Co3 Color) (ha : Supported3 Set.univ a)
    (u : ℕ → H) (p : Color) (h : ∀ n, bright (u n) → pick (u n) ≠ p) :
    res3 u (paint3 a) = 0 := by
  funext x0 x1 x2 x3
  unfold res3 paint3
  split
  · rename_i he
    obtain ⟨h0,h1,h2,h3⟩ := he
    exact ha p (Set.mem_univ _) (pick (u x0)) (pick (u x1)) (pick (u x2)) (pick (u x3))
      ⟨Set.mem_univ _,h x0 h0⟩ ⟨Set.mem_univ _,h x1 h1⟩ ⟨Set.mem_univ _,h x2 h2⟩ ⟨Set.mem_univ _,h x3 h3⟩
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def paint4 (a : Co4 Color) (x0 x1 x2 x3 x4 : H) : F := by
  classical
  exact if bright x0 ∧ bright x1 ∧ bright x2 ∧ bright x3 ∧ bright x4
    then a (pick x0) (pick x1) (pick x2) (pick x3) (pick x4) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma full4 (a : Co4 Color) (u : ℕ → H) (h : ∀ n, bright (u n)) :
    res4 u (paint4 a) = res4 (pick ∘ u) a := by
  funext x0 x1 x2 x3 x4
  simp [res4,paint4,h]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma miss4 (a : Co4 Color) (ha : Supported4 Set.univ a)
    (u : ℕ → H) (p : Color) (h : ∀ n, bright (u n) → pick (u n) ≠ p) :
    res4 u (paint4 a) = 0 := by
  funext x0 x1 x2 x3 x4
  unfold res4 paint4
  split
  · rename_i he
    obtain ⟨h0,h1,h2,h3,h4⟩ := he
    exact ha p (Set.mem_univ _) (pick (u x0)) (pick (u x1)) (pick (u x2)) (pick (u x3)) (pick (u x4))
      ⟨Set.mem_univ _,h x0 h0⟩ ⟨Set.mem_univ _,h x1 h1⟩ ⟨Set.mem_univ _,h x2 h2⟩ ⟨Set.mem_univ _,h x3 h3⟩ ⟨Set.mem_univ _,h x4 h4⟩
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
def paint5 (a : Co5 Color) (x0 x1 x2 x3 x4 x5 : H) : F := by
  classical
  exact if bright x0 ∧ bright x1 ∧ bright x2 ∧ bright x3 ∧ bright x4 ∧ bright x5
    then a (pick x0) (pick x1) (pick x2) (pick x3) (pick x4) (pick x5) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma full5 (a : Co5 Color) (u : ℕ → H) (h : ∀ n, bright (u n)) :
    res5 u (paint5 a) = res5 (pick ∘ u) a := by
  funext x0 x1 x2 x3 x4 x5
  simp [res5,paint5,h]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
lemma miss5 (a : Co5 Color) (ha : Supported5 Set.univ a)
    (u : ℕ → H) (p : Color) (h : ∀ n, bright (u n) → pick (u n) ≠ p) :
    res5 u (paint5 a) = 0 := by
  funext x0 x1 x2 x3 x4 x5
  unfold res5 paint5
  split
  · rename_i he
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := he
    exact ha p (Set.mem_univ _) (pick (u x0)) (pick (u x1)) (pick (u x2)) (pick (u x3)) (pick (u x4)) (pick (u x5))
      ⟨Set.mem_univ _,h x0 h0⟩ ⟨Set.mem_univ _,h x1 h1⟩ ⟨Set.mem_univ _,h x2 h2⟩ ⟨Set.mem_univ _,h x3 h3⟩ ⟨Set.mem_univ _,h x4 h4⟩ ⟨Set.mem_univ _,h x5 h5⟩
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
theorem painted (D : Decoration) :
    ClosedOn (paint3 orient) (paint4 D.b) (paint3 D.c) (paint5 D.e) := by
  intro q
  rcases local_colors q with ⟨s,hs,h⟩ | ⟨p,s,hs,h⟩
  · refine ⟨s,hs,fun u hu => ?_⟩
    have hh (n : ℕ) := h _ (hu n)
    dsimp only
    rw [full3 _ u hh,full4 _ u hh,full3 _ u hh,full5 _ u hh]
    let t := pick ∘ u
    have ha : d3 orient = 0 := dd4 corner
    refine ⟨?_,?_,?_,?_⟩
    · change res4 t (d3 orient) = 0
      rw [ha]; rfl
    · exact congrArg (res5 t) D.hb
    · exact congrArg (res4 t) D.hc
    · exact congrArg (res6 t) D.he
  · refine ⟨s,hs,fun u hu => ?_⟩
    have hh (n : ℕ) := h _ (hu n)
    dsimp only
    rw [miss3 _ orient_supported u p hh,miss4 _ D.sb u p hh,miss3 _ D.sc u p hh,
      miss5 _ D.se u p hh,sq32_zero,sq31_zero,second_zero]
    refine ⟨?_,?_,?_,?_⟩
    · funext i j k l m; simp [d3]
    · funext i j k l m n; simp [d4]
    · funext i j k l m; simp [d3]
    · funext i j k l m n o; simp [d5]

end
end ReLU53Work.ModTwo

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair

abbrev Mid := {w : Y × ℝ × ℝ // w ≠ 0}

def first (x : X) : Y :=
  ![2 * (x 1 * x 2 - x 0 * x 3),2 * (x 0 * x 2 + x 1 * x 3),
    x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]

def lastHopf (y : Y) (t : ℝ) : Y :=
  ![2*(y 0*y 1-t*y 2), 2*(t*y 1+y 0*y 2), t^2+y 0^2-y 1^2-y 2^2]

lemma lastHopf_ne (y : Y) (t : ℝ) (h : lastHopf y t = 0) : y = 0 ∧ t = 0 := by
  have iden : (lastHopf y t 0)^2 + (lastHopf y t 1)^2 + (lastHopf y t 2)^2 =
      (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + t^2)^2 := by
    simp [lastHopf]
    ring
  rw [h] at iden
  simp only [Pi.zero_apply,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at iden
  have hh := sq_eq_zero_iff.mp iden.symm
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg t]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 2),sq_nonneg t]
  have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg t]
  exact ⟨by funext i; fin_cases i <;> assumption, by simpa [h0,h1,h2] using hh⟩

def g (z : Equator) : Mid :=
  ⟨(first z.val.1,z.val.1 4,z.val.2),by
    intro h
    have hy : first z.val.1 = 0 := congrArg Prod.fst h
    have ht : z.val.1 4 = 0 := congrArg (fun w => w.2.1) h
    have hs : z.val.2 = 0 := congrArg (fun w => w.2.2) h
    have hp : P z.val.1 = 0 := by
      change lastHopf (first z.val.1) (z.val.1 4) = 0
      rw [hy,ht]
      funext i
      fin_cases i <;> simp [lastHopf]
    have hx : z.val.1 = 0 := by by_contra hn; exact P_ne hn hp
    have hz := z.property
    rw [Metric.mem_sphere,show z.val = 0 from Prod.ext hx hs,dist_self] at hz
    exact zero_ne_one hz⟩

def f (w : Mid) : H :=
  ⟨pack (lastHopf w.val.1 w.val.2.1) w.val.2.2,by
    intro h
    have hs : w.val.2.2 = 0 := congrArg QuaternionAlgebra.re h
    have hy : lastHopf w.val.1 w.val.2.1 = 0 := by
      funext i
      fin_cases i
      · exact congrArg QuaternionAlgebra.imI h
      · exact congrArg QuaternionAlgebra.imJ h
      · exact congrArg QuaternionAlgebra.imK h
    obtain ⟨e,t⟩ := lastHopf_ne _ _ hy
    exact w.property (Prod.ext e (Prod.ext t hs))⟩

lemma composite (z : Equator) : (f (g z)).val = Q z.val := rfl

lemma continuous_g : Continuous g := by
  have h : Continuous first := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [first] <;> fun_prop
  unfold g
  fun_prop

lemma continuous_f : Continuous f := by
  have h : Continuous (fun w : Mid => lastHopf w.val.1 w.val.2.1) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [lastHopf] <;> fun_prop
  exact (pack_cont.comp (h.prodMk continuous_subtype_val.snd.snd)).subtype_mk _

end HopfPair
end ReLU53Work
end

/- Compactness gives the subdivisions used in the cochain homotopy formula. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Along (s : Set X) (P : Set X → Prop) := ∀ x ∈ s, ∃ u ∈ 𝓝 x, P u

lemma subdivide {s : Set X} (hs : IsCompact s) {P : Set Y → Prop}
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), P w)
    (R : I → I → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k)
    (step : ∀ i j, Along s (fun v => ∃ w, P w ∧
      (∀ y ∈ v, H (i,y) ∈ w) ∧ (∀ y ∈ v, H (j,y) ∈ w)) → R i j) : R 0 1 := by
  have localStep (t : I) : ∃ u ∈ 𝓝 t, ∀ x ∈ s, ∃ v ∈ 𝓝 x,
      ∃ w, P w ∧ ∀ i ∈ u, ∀ y ∈ v, H (i,y) ∈ w := by
    refine hs.induction_on (p := fun a => ∃ u ∈ 𝓝 t, ∀ x ∈ a, ∃ v ∈ 𝓝 x,
        ∃ w, P w ∧ ∀ i ∈ u, ∀ y ∈ v, H (i,y) ∈ w) ?_ ?_ ?_ ?_
    · exact ⟨univ,Filter.univ_mem,fun _ h => False.elim h⟩
    · rintro a b h ⟨u,hu,k⟩
      exact ⟨u,hu,fun x hx => k x (h hx)⟩
    · rintro a b ⟨u,hu,k⟩ ⟨u',hu',k'⟩
      refine ⟨u ∩ u',Filter.inter_mem hu hu',?_⟩
      rintro x (hx|hx)
      · obtain ⟨v,hv,w,hw,e⟩ := k _ hx
        exact ⟨v,hv,w,hw,fun i hi => e i hi.1⟩
      · obtain ⟨v,hv,w,hw,e⟩ := k' _ hx
        exact ⟨v,hv,w,hw,fun i hi => e i hi.2⟩
    · intro x hx
      obtain ⟨w,hw,e⟩ := hP t x hx
      obtain ⟨u,hu,v,hv,k⟩ := mem_nhds_prod_iff.mp
        ((cH t x hx).preimage_mem_nhds hw)
      refine ⟨interior v,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hv),u,hu,?_⟩
      exact fun y hy => ⟨v,mem_interior_iff_mem_nhds.mp hy,w,e,
        fun i hi z hz => k (show (i,z) ∈ u ×ˢ v from ⟨hi,hz⟩)⟩
  choose U hU h using localStep
  obtain ⟨t,ht,mono,⟨N,hN⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => isOpen_interior (s := U i))
      (fun i _ => mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (hU i)⟩)
  have aux (n : ℕ) : R 0 (t n) := by
    induction n with
    | zero => rw [ht]; exact refl _
    | succ n ih =>
      apply trans _ _ _ ih
      obtain ⟨i,hi⟩ := sub n
      apply step
      intro x hx
      obtain ⟨v,hv,w,hw,e⟩ := h i x hx
      have le := mono (Nat.le_succ n)
      exact ⟨v,hv,w,hw,e _ (interior_subset (hi ⟨le_rfl,le⟩)),
        e _ (interior_subset (hi ⟨le,le_rfl⟩))⟩
  simpa only [hN N le_rfl] using aux N

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def P1 (f g : X → Y) (a : Co1 Y) (x0 : X) : F :=
  a (f x0) (g x0)

def Eq1 (s : Set X) (a b : Co1 X) :=
  ∀ x0 x1, x0 ∈ s → x1 ∈ s → a x0 x1 = b x0 x1

def R1 (s : Set X) (a b : Co1 X) :=
  ∃ c : Co0 X, Along s (fun v => Eq1 v (d0 c) (a+b))

def V1 (s : Set X) :=
  ∀ a : Co1 X, Along s (fun v => onZero2 v (d1 a)) →
    ∃ c : Co0 X, Along s (fun v => Eq1 v (d0 c) a)

lemma refl1 (s : Set X) (a : Co1 X) : R1 s a a := by
  refine ⟨0,fun _ _ => ⟨univ,Filter.univ_mem,?_⟩⟩
  intro x0 x1 h0 h1
  simp only [Pi.add_apply,twice,d0,Pi.zero_apply,zero_add]

lemma join1 (s : Set X) (a b c : Co1 X) (hab : R1 s a b)
    (hbc : R1 s b c) : R1 s a c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  refine ⟨u+v,?_⟩
  intro x hx
  obtain ⟨r,hr,kr⟩ := hu x hx
  obtain ⟨t,ht,kt⟩ := hv x hx
  refine ⟨r ∩ t,Filter.inter_mem hr ht,?_⟩
  intro x0 x1 h0 h1
  have e := kr x0 x1 (h0.1) (h1.1)
  have e' := kt x0 x1 (h0.2) (h1.2)
  simp only [d0,Pi.add_apply] at e e' ⊢
  grind only

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma prism1 (a : Co1 Y) (w : Set Y) (hw : onZero2 w (d1 a))
    (f g : X → Y) (v : Set X) (hf : ∀ y ∈ v, f y ∈ w) (hg : ∀ y ∈ v, g y ∈ w) :
    Eq1 v (d0 (P1 f g a)) (res1 f a + res1 g a) := by
  intro x0 x1 h0 h1
  have e0 := hw (f x0) (g x0) (g x1) (hf _ h0) (hg _ h0) (hg _ h1)
  have e1 := hw (f x0) (f x1) (g x1) (hf _ h0) (hf _ h1) (hg _ h1)
  simp only [d1,d0,P1,res1,Pi.add_apply] at e0 e1 ⊢
  grind only

lemma motion1 {s : Set X} (hs : IsCompact s)
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (a : Co1 Y) (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), onZero2 w (d1 a)) :
    R1 s (res1 (fun x => H (0,x)) a) (res1 (fun x => H (1,x)) a) := by
  apply subdivide hs H cH hP
    (fun i j => R1 s (res1 (fun x => H (i,x)) a) (res1 (fun x => H (j,x)) a))
    (fun _ => refl1 _ _) (fun _ _ _ => join1 _ _ _ _)
  intro i j k
  refine ⟨P1 (fun x => H (i,x)) (fun x => H (j,x)) a,?_⟩
  intro x hx
  obtain ⟨v,hv,w,hw,hi,hj⟩ := k x hx
  exact ⟨v,hv,prism1 _ _ hw _ _ _ hi hj⟩


def P2 (f g : X → Y) (a : Co2 Y) (x0 x1 : X) : F :=
  (a (f x0) (g x0) (g x1) +
    a (f x0) (f x1) (g x1))

def Eq2 (s : Set X) (a b : Co2 X) :=
  ∀ x0 x1 x2, x0 ∈ s → x1 ∈ s → x2 ∈ s → a x0 x1 x2 = b x0 x1 x2

def R2 (s : Set X) (a b : Co2 X) :=
  ∃ c : Co1 X, Along s (fun v => Eq2 v (d1 c) (a+b))

def V2 (s : Set X) :=
  ∀ a : Co2 X, Along s (fun v => onZero3 v (d2 a)) →
    ∃ c : Co1 X, Along s (fun v => Eq2 v (d1 c) a)

lemma refl2 (s : Set X) (a : Co2 X) : R2 s a a := by
  refine ⟨0,fun _ _ => ⟨univ,Filter.univ_mem,?_⟩⟩
  intro x0 x1 x2 h0 h1 h2
  simp only [Pi.add_apply,twice,d1,Pi.zero_apply,zero_add]

lemma join2 (s : Set X) (a b c : Co2 X) (hab : R2 s a b)
    (hbc : R2 s b c) : R2 s a c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  refine ⟨u+v,?_⟩
  intro x hx
  obtain ⟨r,hr,kr⟩ := hu x hx
  obtain ⟨t,ht,kt⟩ := hv x hx
  refine ⟨r ∩ t,Filter.inter_mem hr ht,?_⟩
  intro x0 x1 x2 h0 h1 h2
  have e := kr x0 x1 x2 (h0.1) (h1.1) (h2.1)
  have e' := kt x0 x1 x2 (h0.2) (h1.2) (h2.2)
  simp only [d1,Pi.add_apply] at e e' ⊢
  grind only

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma prism2 (a : Co2 Y) (w : Set Y) (hw : onZero3 w (d2 a))
    (f g : X → Y) (v : Set X) (hf : ∀ y ∈ v, f y ∈ w) (hg : ∀ y ∈ v, g y ∈ w) :
    Eq2 v (d1 (P2 f g a)) (res2 f a + res2 g a) := by
  intro x0 x1 x2 h0 h1 h2
  have e0 := hw (f x0) (g x0) (g x1) (g x2) (hf _ h0) (hg _ h0) (hg _ h1) (hg _ h2)
  have e1 := hw (f x0) (f x1) (g x1) (g x2) (hf _ h0) (hf _ h1) (hg _ h1) (hg _ h2)
  have e2 := hw (f x0) (f x1) (f x2) (g x2) (hf _ h0) (hf _ h1) (hf _ h2) (hg _ h2)
  simp only [d2,d1,P2,res2,Pi.add_apply] at e0 e1 e2 ⊢
  grind only

lemma motion2 {s : Set X} (hs : IsCompact s)
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (a : Co2 Y) (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), onZero3 w (d2 a)) :
    R2 s (res2 (fun x => H (0,x)) a) (res2 (fun x => H (1,x)) a) := by
  apply subdivide hs H cH hP
    (fun i j => R2 s (res2 (fun x => H (i,x)) a) (res2 (fun x => H (j,x)) a))
    (fun _ => refl2 _ _) (fun _ _ _ => join2 _ _ _ _)
  intro i j k
  refine ⟨P2 (fun x => H (i,x)) (fun x => H (j,x)) a,?_⟩
  intro x hx
  obtain ⟨v,hv,w,hw,hi,hj⟩ := k x hx
  exact ⟨v,hv,prism2 _ _ hw _ _ _ hi hj⟩


def P3 (f g : X → Y) (a : Co3 Y) (x0 x1 x2 : X) : F :=
  (a (f x0) (g x0) (g x1) (g x2) +
    (a (f x0) (f x1) (g x1) (g x2) +
    a (f x0) (f x1) (f x2) (g x2)))

def Eq3 (s : Set X) (a b : Co3 X) :=
  ∀ x0 x1 x2 x3, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → a x0 x1 x2 x3 = b x0 x1 x2 x3

def R3 (s : Set X) (a b : Co3 X) :=
  ∃ c : Co2 X, Along s (fun v => Eq3 v (d2 c) (a+b))

def V3 (s : Set X) :=
  ∀ a : Co3 X, Along s (fun v => onZero4 v (d3 a)) →
    ∃ c : Co2 X, Along s (fun v => Eq3 v (d2 c) a)

lemma refl3 (s : Set X) (a : Co3 X) : R3 s a a := by
  refine ⟨0,fun _ _ => ⟨univ,Filter.univ_mem,?_⟩⟩
  intro x0 x1 x2 x3 h0 h1 h2 h3
  simp only [Pi.add_apply,twice,d2,Pi.zero_apply,zero_add]

lemma join3 (s : Set X) (a b c : Co3 X) (hab : R3 s a b)
    (hbc : R3 s b c) : R3 s a c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  refine ⟨u+v,?_⟩
  intro x hx
  obtain ⟨r,hr,kr⟩ := hu x hx
  obtain ⟨t,ht,kt⟩ := hv x hx
  refine ⟨r ∩ t,Filter.inter_mem hr ht,?_⟩
  intro x0 x1 x2 x3 h0 h1 h2 h3
  have e := kr x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
  have e' := kt x0 x1 x2 x3 (h0.2) (h1.2) (h2.2) (h3.2)
  simp only [d2,Pi.add_apply] at e e' ⊢
  grind only

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma prism3 (a : Co3 Y) (w : Set Y) (hw : onZero4 w (d3 a))
    (f g : X → Y) (v : Set X) (hf : ∀ y ∈ v, f y ∈ w) (hg : ∀ y ∈ v, g y ∈ w) :
    Eq3 v (d2 (P3 f g a)) (res3 f a + res3 g a) := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  have e0 := hw (f x0) (g x0) (g x1) (g x2) (g x3) (hf _ h0) (hg _ h0) (hg _ h1) (hg _ h2) (hg _ h3)
  have e1 := hw (f x0) (f x1) (g x1) (g x2) (g x3) (hf _ h0) (hf _ h1) (hg _ h1) (hg _ h2) (hg _ h3)
  have e2 := hw (f x0) (f x1) (f x2) (g x2) (g x3) (hf _ h0) (hf _ h1) (hf _ h2) (hg _ h2) (hg _ h3)
  have e3 := hw (f x0) (f x1) (f x2) (f x3) (g x3) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hg _ h3)
  simp only [d3,d2,P3,res3,Pi.add_apply] at e0 e1 e2 e3 ⊢
  grind only

lemma motion3 {s : Set X} (hs : IsCompact s)
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (a : Co3 Y) (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), onZero4 w (d3 a)) :
    R3 s (res3 (fun x => H (0,x)) a) (res3 (fun x => H (1,x)) a) := by
  apply subdivide hs H cH hP
    (fun i j => R3 s (res3 (fun x => H (i,x)) a) (res3 (fun x => H (j,x)) a))
    (fun _ => refl3 _ _) (fun _ _ _ => join3 _ _ _ _)
  intro i j k
  refine ⟨P3 (fun x => H (i,x)) (fun x => H (j,x)) a,?_⟩
  intro x hx
  obtain ⟨v,hv,w,hw,hi,hj⟩ := k x hx
  exact ⟨v,hv,prism3 _ _ hw _ _ _ hi hj⟩

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def V0 (s : Set X) := ∀ a : Co0 X, Along s (fun v => onZero1 v (d0 a)) →
  ∃ c : F, Along s (fun v => ∀ x ∈ v, a x = c)

def Collapses (t s : Set X) := ∃ (H : I × X → X) (p : X), p ∈ s ∧
  (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = p) ∧
  (∀ i x, x ∈ t → H (i,x) ∈ s) ∧ (∀ i x, x ∈ t → ContinuousAt H (i,x))

lemma on_cap0 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co0 X) (ha : Along s (fun v => onZero1 v (d0 a))) :
    ∃ c : F, Along t (fun v => ∀ x ∈ v, a x = c) := by
  obtain ⟨H,p,_,h0,h1,he,cc⟩ := h
  have k : Along t (fun v => ∀ x ∈ v, a (H (0,x)) = a (H (1,x))) := by
    apply subdivide ht H cc (fun i x hx => ha _ (he i x hx))
      (fun i j => Along t (fun v => ∀ x ∈ v, a (H (i,x)) = a (H (j,x))))
    · exact fun _ _ _ => ⟨univ,Filter.univ_mem,fun _ _ => rfl⟩
    · intro i j l e f x hx
      obtain ⟨r,hr,er⟩ := e _ hx
      obtain ⟨v,hv,ev⟩ := f _ hx
      exact ⟨r ∩ v,Filter.inter_mem hr hv,fun y hy => (er y hy.1).trans (ev y hy.2)⟩
    · intro i j e x hx
      obtain ⟨v,hv,w,hw,e1,e2⟩ := e _ hx
      refine ⟨v,hv,fun y hy => ?_⟩
      have f := hw _ _ (e2 _ hy) (e1 _ hy)
      exact add_right_cancel (f.trans (twice _).symm)
  exact ⟨a p,by simpa only [h0,h1] using k⟩

def lower (s : Set X) (r : X → ℝ) := s ∩ {x | r x ≤ 0}
def upper (s : Set X) (r : X → ℝ) := s ∩ {x | 0 ≤ r x}
def belt (s : Set X) (r : X → ℝ) := s ∩ {x | r x = 0}

structure Cut (s : Set X) (r : X → ℝ) : Prop where
  compact : IsCompact s
  cont : Continuous r
  neg : Collapses (lower s r) s
  pos : Collapses (upper s r) s

lemma Cut.lo {s : Set X} {r : X → ℝ} (h : Cut s r) : IsCompact (lower s r) :=
  h.compact.inter_right (isClosed_le h.cont continuous_const)

lemma Cut.hi {s : Set X} {r : X → ℝ} (h : Cut s r) : IsCompact (upper s r) :=
  h.compact.inter_right (isClosed_le continuous_const h.cont)

lemma cut0 {s : Set X} {r : X → ℝ} (h : Cut s r) (hn : (belt s r).Nonempty) :
    V0 s := by
  intro a ha
  obtain ⟨c,hc⟩ := on_cap0 h.lo h.neg a ha
  obtain ⟨e,he⟩ := on_cap0 h.hi h.pos a ha
  obtain ⟨x,hx,eq⟩ := hn
  obtain ⟨u,hu,eu⟩ := hc x ⟨hx,le_of_eq eq⟩
  obtain ⟨v,hv,ev⟩ := he x ⟨hx,ge_of_eq eq⟩
  have ec := (eu x (mem_of_mem_nhds hu)).symm.trans (ev x (mem_of_mem_nhds hv))
  subst e
  refine ⟨c,fun y hy => ?_⟩
  rcases le_total (r y) 0 with h'|h'
  · exact hc _ ⟨hy,h'⟩
  · exact he _ ⟨hy,h'⟩

lemma on_cap1 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co1 X) (ha : Along s (fun v => onZero2 v (d1 a))) :
    ∃ b : Co0 X, Along t (fun v => Eq1 v (d0 b) a) := by
  obtain ⟨H,p,hp,i0,i1,he,cc⟩ := h
  obtain ⟨b,hb⟩ := motion1 ht H cc a (fun i x hx => ha _ (he i x hx))
  obtain ⟨w,hw,ew⟩ := ha _ hp
  have h' : p ∈ w := mem_of_mem_nhds hw
  have ze := ew p p p h' h' h'
  simp only [d1] at ze
  refine ⟨b,?_⟩
  intro x hx
  obtain ⟨v,hv,ev⟩ := hb x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 h0 h1
  have ee := ev x0 x1 h0 h1
  simp only [res1,i0,i1,Pi.add_apply,d0] at ee ⊢
  grind only

lemma cut1 {s : Set X} {r : X → ℝ} (h : Cut s r) (hv : V0 (belt s r)) :
    V1 s := by
  classical
  intro a ha
  obtain ⟨b,hb⟩ := on_cap1 h.lo h.neg a ha
  obtain ⟨c,hc⟩ := on_cap1 h.hi h.pos a ha
  have hz : Along (belt s r) (fun v => onZero1 v (d0 (b+c))) := by
    rintro x ⟨hx,he⟩
    obtain ⟨u,hu,eu⟩ := hb x ⟨hx,le_of_eq he⟩
    obtain ⟨w,hw,ew⟩ := hc x ⟨hx,ge_of_eq he⟩
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    have e' := ew x0 x1 (h0.2) (h1.2)
    simp only [d0,Pi.add_apply] at e e' ⊢
    grind only
  obtain ⟨v,ev⟩ := hv (b+c) hz
  let q : Co0 X := c + (fun _ => v)
  have dq : d0 q = d0 c := by
    funext x0 x1
    simp only [q,d0,Pi.add_apply]
    grind only
  let l : Co0 X := fun x0 => if r x0 ≤ 0 then b x0 else q x0
  refine ⟨l,?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    simpa only [d0,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0, x0 ∈ w → l x0 = b x0 := by
      intro x0 h0
      have e := ew x0 h0
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    simp only [d0,hl x0 h0.2,hl x1 h1.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    rw [← dq] at e
    simpa only [d0,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

lemma on_cap2 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co2 X) (ha : Along s (fun v => onZero3 v (d2 a))) :
    ∃ b : Co1 X, Along t (fun v => Eq2 v (d1 b) a) := by
  obtain ⟨H,p,hp,i0,i1,he,cc⟩ := h
  obtain ⟨b,hb⟩ := motion2 ht H cc a (fun i x hx => ha _ (he i x hx))
  refine ⟨b + (fun _ _ => a p p p),?_⟩
  intro x hx
  obtain ⟨v,hv,ev⟩ := hb x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 h0 h1 h2
  have ee := ev x0 x1 x2 h0 h1 h2
  simp only [res2,i0,i1,Pi.add_apply,d1] at ee ⊢
  grind only

lemma cut2 {s : Set X} {r : X → ℝ} (h : Cut s r) (hv : V1 (belt s r)) :
    V2 s := by
  classical
  intro a ha
  obtain ⟨b,hb⟩ := on_cap2 h.lo h.neg a ha
  obtain ⟨c,hc⟩ := on_cap2 h.hi h.pos a ha
  have hz : Along (belt s r) (fun v => onZero2 v (d1 (b+c))) := by
    rintro x ⟨hx,he⟩
    obtain ⟨u,hu,eu⟩ := hb x ⟨hx,le_of_eq he⟩
    obtain ⟨w,hw,ew⟩ := hc x ⟨hx,ge_of_eq he⟩
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    have e' := ew x0 x1 x2 (h0.2) (h1.2) (h2.2)
    simp only [d1,Pi.add_apply] at e e' ⊢
    grind only
  obtain ⟨v,ev⟩ := hv (b+c) hz
  let q : Co1 X := c + d0 v
  have dq : d1 q = d1 c := by
    funext x0 x1 x2
    have he : d1 (d0 v) x0 x1 x2 = 0 := by rw [dd2]; rfl
    simp only [d1,q,Pi.add_apply] at he ⊢
    grind only
  let l : Co1 X := fun x0 x1 => if r x0 ≤ 0 then b x0 x1 else q x0 x1
  refine ⟨l,?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    simpa only [d1,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0 x1, x0 ∈ w → x1 ∈ w → l x0 x1 = b x0 x1 := by
      intro x0 x1 h0 h1
      have e := ew x0 x1 h0 h1
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    simp only [d1,hl x0 x1 h0.2 h1.2,hl x0 x2 h0.2 h2.2,hl x1 x2 h1.2 h2.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    rw [← dq] at e
    simpa only [d1,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

lemma on_cap3 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co3 X) (ha : Along s (fun v => onZero4 v (d3 a))) :
    ∃ b : Co2 X, Along t (fun v => Eq3 v (d2 b) a) := by
  obtain ⟨H,p,hp,i0,i1,he,cc⟩ := h
  obtain ⟨b,hb⟩ := motion3 ht H cc a (fun i x hx => ha _ (he i x hx))
  obtain ⟨w,hw,ew⟩ := ha _ hp
  have h' : p ∈ w := mem_of_mem_nhds hw
  have ze := ew p p p p p h' h' h' h' h'
  simp only [d3] at ze
  refine ⟨b,?_⟩
  intro x hx
  obtain ⟨v,hv,ev⟩ := hb x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 h0 h1 h2 h3
  have ee := ev x0 x1 x2 x3 h0 h1 h2 h3
  simp only [res3,i0,i1,Pi.add_apply,d2] at ee ⊢
  grind only

lemma cut3 {s : Set X} {r : X → ℝ} (h : Cut s r) (hv : V2 (belt s r)) :
    V3 s := by
  classical
  intro a ha
  obtain ⟨b,hb⟩ := on_cap3 h.lo h.neg a ha
  obtain ⟨c,hc⟩ := on_cap3 h.hi h.pos a ha
  have hz : Along (belt s r) (fun v => onZero3 v (d2 (b+c))) := by
    rintro x ⟨hx,he⟩
    obtain ⟨u,hu,eu⟩ := hb x ⟨hx,le_of_eq he⟩
    obtain ⟨w,hw,ew⟩ := hc x ⟨hx,ge_of_eq he⟩
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    have e' := ew x0 x1 x2 x3 (h0.2) (h1.2) (h2.2) (h3.2)
    simp only [d2,Pi.add_apply] at e e' ⊢
    grind only
  obtain ⟨v,ev⟩ := hv (b+c) hz
  let q : Co2 X := c + d1 v
  have dq : d2 q = d2 c := by
    funext x0 x1 x2 x3
    have he : d2 (d1 v) x0 x1 x2 x3 = 0 := by rw [dd3]; rfl
    simp only [d2,q,Pi.add_apply] at he ⊢
    grind only
  let l : Co2 X := fun x0 x1 x2 => if r x0 ≤ 0 then b x0 x1 x2 else q x0 x1 x2
  refine ⟨l,?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    simpa only [d2,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0 x1 x2, x0 ∈ w → x1 ∈ w → x2 ∈ w → l x0 x1 x2 = b x0 x1 x2 := by
      intro x0 x1 x2 h0 h1 h2
      have e := ew x0 x1 x2 h0 h1 h2
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    simp only [d2,hl x0 x1 x2 h0.2 h1.2 h2.2,hl x0 x1 x3 h0.2 h1.2 h3.2,hl x0 x2 x3 h0.2 h2.2 h3.2,hl x1 x2 x3 h1.2 h2.2 h3.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    rw [← dq] at e
    simpa only [d2,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
noncomputable section
open Set Topology Module
open scoped unitInterval Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev U (E : Type) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

omit [NormedSpace ℝ E] in
lemma length_one (x : U E) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

omit [NormedSpace ℝ E] in
lemma point_ne (x : U E) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [length_one]; exact one_ne_zero)

def unitize (z : E) (hz : z ≠ 0) : U E :=
  ⟨‖z‖⁻¹ • z,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

def stretch (p : U E) (q : I × U E) : E :=
  (1-q.1.val) • q.2.val + q.1.val • p.val

def pullPole (p : U E) (q : I × U E) : U E :=
  if h : stretch p q = 0 then p else unitize (stretch p q) h

lemma pole0 (p x : U E) : pullPole p (0,x) = x := by
  have h : stretch p (0,x) = x.val := by simp [stretch]
  rw [pullPole,dif_neg (show stretch p (0,x) ≠ 0 by rw [h]; exact point_ne x)]
  apply Subtype.ext
  simp only [unitize,h,length_one,inv_one,one_smul]

lemma pole1 (p x : U E) : pullPole p (1,x) = p := by
  have h : stretch p (1,x) = p.val := by simp [stretch]
  rw [pullPole,dif_neg (show stretch p (1,x) ≠ 0 by rw [h]; exact point_ne p)]
  apply Subtype.ext
  simp only [unitize,h,length_one,inv_one,one_smul]

lemma pole_cont (p : U E) (q : I × U E) (hq : stretch p q ≠ 0) :
    ContinuousAt (pullPole p) q := by
  have hh : Continuous (stretch p) := by unfold stretch; fun_prop
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  apply ((hh.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq)).smul
    hh.continuousAt).congr_of_eventuallyEq
  filter_upwards [hh.continuousAt.eventually_ne hq] with u hu
  simp only [Function.comp_apply,pullPole,dif_neg hu,unitize]
  rfl

def slice (s : Submodule ℝ E) := {x : U E | x.val ∈ s}

lemma toward (s : Submodule ℝ E) (p : U E) (hp : p ∈ slice s)
    (l : E →L[ℝ] ℝ) (hl : 0 < l p.val)
    (a : Set (U E)) (ha : a ⊆ slice s) (hl' : ∀ x ∈ a, 0 ≤ l x.val) :
    Collapses a (slice s) := by
  have hn (t : I) (x : U E) (hx : x ∈ a) : stretch p (t,x) ≠ 0 := by
    rcases t.property.1.eq_or_lt with ht|ht
    · simp [stretch,← ht,point_ne]
    intro e
    have h := congrArg l e
    simp only [stretch,map_add,map_smul,smul_eq_mul,map_zero] at h
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (hl' x hx)) (mul_pos ht hl)).ne' h
  refine ⟨pullPole p,p,hp,pole0 p,pole1 p,?_,fun i x hx => pole_cont _ _ (hn i x hx)⟩
  intro i x hx
  change (pullPole p (i,x)).val ∈ s
  rw [pullPole,dif_neg (hn _ _ hx)]
  exact s.smul_mem _ (s.add_mem (s.smul_mem _ (ha hx)) (s.smul_mem _ hp))

variable [FiniteDimensional ℝ E]

lemma slice_point (s : Submodule ℝ E) (hs : 0 < finrank ℝ s) : (slice s).Nonempty := by
  let _ : Nontrivial s := finrank_pos_iff.mp hs
  obtain ⟨p,hp⟩ := exists_norm_eq s (zero_le_one' ℝ)
  exact ⟨⟨p,by rw [Metric.mem_sphere,dist_zero_right]; exact hp⟩,p.property⟩

lemma split_slice (s : Submodule ℝ E) (hs : 0 < finrank ℝ s) :
    ∃ r : U E → ℝ, Cut (slice s) r ∧ ∃ t : Submodule ℝ E,
      belt (slice s) r = slice t ∧ finrank ℝ s ≤ finrank ℝ t + 1 := by
  obtain ⟨p,hp⟩ := slice_point s hs
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ p.val (norm_ne_zero_iff.mpr (point_ne p))
  have hpos : 0 < l p.val := by simp [hl]
  let r (x : U E) := l x.val
  let q : U E := ⟨-p.val,by rw [Metric.mem_sphere,dist_zero_right,norm_neg,length_one]⟩
  have hq : q ∈ slice s := s.neg_mem hp
  have hneg : 0 < (-l) q.val := by simpa [q] using hpos
  refine ⟨r,⟨?_,l.continuous.comp continuous_subtype_val,?_,?_⟩,
    s ⊓ LinearMap.ker l.toLinearMap,rfl,?_⟩
  · exact (s.closed_of_finiteDimensional.preimage continuous_subtype_val).isCompact
  · exact toward s q hq (-l) hneg _ (fun _ h => h.1)
      (fun _ h => neg_nonneg.mpr h.2)
  · exact toward s p hp l hpos _ (fun _ h => h.1) (fun _ h => h.2)
  · have e := s.finrank_sup_add_finrank_inf_eq (LinearMap.ker l.toLinearMap)
    have e' := l.toLinearMap.finrank_range_add_finrank_ker
    have le := (s ⊔ LinearMap.ker l.toLinearMap).finrank_le
    have le' := l.toLinearMap.range.finrank_le
    rw [finrank_self] at le'
    omega

theorem sphere_v2 (h : 4 ≤ finrank ℝ E) : V2 (Set.univ : Set (U E)) := by
  let s : Submodule ℝ E := ⊤
  have he : (Set.univ : Set (U E)) = slice s := by ext x; simp [s,slice]
  have h0 : 4 ≤ finrank ℝ s := by simpa [s] using h
  rw [he]
  obtain ⟨r,c,t,e,ht⟩ := split_slice s (by omega)
  apply cut2 c
  rw [e]
  obtain ⟨r',c',t',e',ht'⟩ := split_slice t (by omega)
  apply cut1 c'
  rw [e']
  obtain ⟨r'',c'',t'',e'',ht''⟩ := split_slice t' (by omega)
  apply cut0 c''
  rw [e'']
  exact slice_point _ (by omega)

theorem sphere_v3 (h : 5 ≤ finrank ℝ E) : V3 (Set.univ : Set (U E)) := by
  let s : Submodule ℝ E := ⊤
  have he : (Set.univ : Set (U E)) = slice s := by ext x; simp [s,slice]
  have h0 : 5 ≤ finrank ℝ s := by simpa [s] using h
  rw [he]
  obtain ⟨r,c,t,e,ht⟩ := split_slice s (by omega)
  apply cut3 c
  rw [e]
  obtain ⟨r₁,c₁,t₁,e₁,ht₁⟩ := split_slice t (by omega)
  apply cut2 c₁
  rw [e₁]
  obtain ⟨r',c',t',e',ht'⟩ := split_slice t₁ (by omega)
  apply cut1 c'
  rw [e']
  obtain ⟨r'',c'',t'',e'',ht''⟩ := split_slice t' (by omega)
  apply cut0 c''
  rw [e'']
  exact slice_point _ (by omega)

end
end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval

variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]

lemma near_d3 {a : Co3 B} (h : Z3 a) : Along univ (fun s => onZero4 s (d3 a)) := by
  intro x _
  obtain ⟨s,hs,es⟩ := h x
  refine ⟨s,hs,?_⟩
  intro i j k l m hi hj hk hl hm
  let u : ℕ → B
    | 0 => i
    | 1 => j
    | 2 => k
    | 3 => l
    | _ => m
  have eu : d3 (res3 u a) = 0 := es u (by rintro (_|_|_|_|n) <;> assumption)
  exact congrArg (fun f : Co4 ℕ => f 0 1 2 3 4) eu

lemma near_d2 {a : Co2 B} (h : Near (fun u : ℕ → B => d2 (res2 u a) = 0)) :
    Along univ (fun s => onZero3 s (d2 a)) := by
  intro x _
  obtain ⟨s,hs,es⟩ := h x
  refine ⟨s,hs,?_⟩
  intro i j k l hi hj hk hl
  let u : ℕ → B
    | 0 => i
    | 1 => j
    | 2 => k
    | _ => l
  have eu : d2 (res2 u a) = 0 := es u (by rintro (_|_|_|n) <;> assumption)
  exact congrArg (fun f : Co3 ℕ => f 0 1 2 3) eu

lemma solve3 (h : V3 (Set.univ : Set B)) {a : Co3 B} (ha : Z3 a) :
    ∃ x, Anti3 a x := by
  obtain ⟨x,hx⟩ := h a (near_d3 ha)
  refine ⟨x,?_⟩
  intro p
  obtain ⟨s,hs,es⟩ := hx p (mem_univ _)
  refine ⟨s,hs,fun u hu => ?_⟩
  funext i j k l
  exact es _ _ _ _ (hu i) (hu j) (hu k) (hu l)

lemma solve2 (h : V2 (Set.univ : Set B)) {a : Co2 B}
    (ha : Near (fun u : ℕ → B => d2 (res2 u a) = 0)) :
    ∃ x, Near (fun u : ℕ → B => d1 (res1 u x) = res2 u a) := by
  obtain ⟨x,hx⟩ := h a (near_d2 ha)
  refine ⟨x,?_⟩
  intro p
  obtain ⟨s,hs,es⟩ := hx p (mem_univ _)
  refine ⟨s,hs,fun u hu => ?_⟩
  funext i j k
  exact es _ _ _ (hu i) (hu j) (hu k)

abbrev Cyl (Z : Type) := I × Z
def face (t : I) (x : Z) : Cyl Z := (t,x)
lemma cont_face (t : I) : Continuous (face t : Z → Cyl Z) := continuous_const.prodMk continuous_id

def relative3 (g : Z → B) (a : Co3 B) (A : Co3 (Cyl Z)) :=
  Near (fun u : ℕ → Z => res3 (face 0 ∘ u) A = res3 (g ∘ u) a ∧ res3 (face 1 ∘ u) A = 0)

def relative2 (g : Z → B) (a : Co2 B) (A : Co2 (Cyl Z)) :=
  Near (fun u : ℕ → Z => res2 (face 0 ∘ u) A = res2 (g ∘ u) a ∧ res2 (face 1 ∘ u) A = 0)

variable [CompactSpace Z]

lemma cyl3 (A : Co3 (Cyl Z)) (ha : Z3 A) (he : Near (fun u : ℕ → Z =>
    res3 (face 1 ∘ u) A = 0)) : ∃ v, Anti3 A v := by
  let H (p : I × Cyl Z) : Cyl Z := (max p.1 p.2.1,p.2.2)
  have cc : Continuous H := by unfold H; fun_prop
  obtain ⟨v,hv⟩ := motion3 isCompact_univ H (fun _ _ _ => cc.continuousAt)
    A (fun _ _ _ => near_d3 ha _ (mem_univ _))
  have h0 : (fun x => H (0,x)) = id := by funext x; simp [H]
  have h1 : (fun x => H (1,x)) = face (Z := Z) 1 ∘ Prod.snd := by funext x; simp only [H,face,Function.comp_apply,max_eq_left (show x.1 ≤ 1 from x.1.property.2)]
  rw [h0,h1] at hv
  refine ⟨v,?_⟩
  have hh : Near (fun u : ℕ → Cyl Z =>
      d2 (res2 u v) = res3 u A + res3 (face 1 ∘ Prod.snd ∘ u) A) := by
    intro p
    obtain ⟨s,hs,es⟩ := hv p (mem_univ _)
    refine ⟨s,hs,fun u hu => ?_⟩
    funext i j k l
    exact es _ _ _ _ (hu i) (hu j) (hu k) (hu l)
  apply (hh.both (he.map Prod.snd continuous_snd)).imp
  intro u h
  exact h.1.trans (by rw [h.2,add_zero])

end ReLU53Work.ModTwo

/- Primitives on a mapping cylinder, with both endpoint constraints. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]

omit [TopologicalSpace B] in
lemma d2sum (a b : Co2 B) : d2 (a+b) = d2 a + d2 b := by
  funext i j k l
  simp only [d2,Pi.add_apply]
  ac_rfl

lemma Anti3.adjust {a : Co3 B} {x : Co2 B} (h : Anti3 a x) (u : Co1 B) :
    Anti3 a (x + d1 u) := by
  unfold Anti3 at *
  apply h.imp
  intro t ht
  change d2 (res2 t x + d1 (res1 t u)) = _
  rw [d2sum,dd3,add_zero]
  exact ht

variable [CompactSpace Z]

/-- The two end corrections are independent. No condition on cochains
    away from the diagonal is needed. -/
theorem relative_lift (g : Z → B) (cg : Continuous g)
    (hb : V3 (univ : Set B)) (hz : V2 (univ : Set Z))
    (a : Co3 B) (A : Co3 (Cyl Z)) (ha : Z3 a) (hA : Z3 A) (h : relative3 g a A) :
    ∃ x y, Anti3 a x ∧ Anti3 A y ∧ relative2 g x y := by
  obtain ⟨x,hx⟩ := solve3 hb ha
  unfold relative3 at h
  obtain ⟨y,hy⟩ := cyl3 A hA (h.imp (fun _ hu => hu.2))
  unfold Anti3 at hx hy
  let w := res2 (face 0) y + res2 g x
  have hw : Near (fun u : ℕ → Z => d2 (res2 u w) = 0) := by
    apply ((h.both (hy.map (face 0) (cont_face _))).both (hx.map g cg)).imp
    intro u hu
    change d2 (res2 (face 0 ∘ u) y + res2 (g ∘ u) x) = 0
    rw [d2sum,hu.1.2,hu.2,hu.1.1.1]
    funext i j k l
    exact twice _
  have ht : Near (fun u : ℕ → Z => d2 (res2 u (res2 (face 1) y)) = 0) := by
    apply (h.both (hy.map (face 1) (cont_face _))).imp
    intro u hu
    exact hu.2.trans hu.1.2
  obtain ⟨v,hv⟩ := solve2 hz hw
  obtain ⟨r,hr⟩ := solve2 hz ht
  let k : Co1 (Cyl Z) := fun i j => if i.1 = 0 then v i.2 j.2 else r i.2 j.2
  refine ⟨x,y+d1 k,hx,Anti3.adjust hy k,?_⟩
  apply (hv.both hr).imp
  intro u hu
  have h0 : res1 (face 0 ∘ u) k = res1 u v := by
    funext i j
    simp [res1,face,k]
  have h1 : res1 (face 1 ∘ u) k = res1 u r := by
    funext i j
    simp [res1,face,k]
  constructor
  · change res2 (face 0 ∘ u) y + d1 (res1 (face 0 ∘ u) k) = res2 (g ∘ u) x
    rw [h0,hu.1]
    change res2 (face 0 ∘ u) y + (res2 (face 0 ∘ u) y + res2 (g ∘ u) x) = _
    funext i j l
    simp only [Pi.add_apply,← add_assoc,twice,zero_add]
  · change res2 (face 1 ∘ u) y + d1 (res1 (face 1 ∘ u) k) = 0
    rw [h1,hu.2]
    funext i j l
    exact twice _

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]

set_option synthInstance.maxSize 4096 in
def relative4 (g : Z → B) (a : Co4 B) (A : Co4 (Cyl Z)) :=
  Near (fun u : ℕ → Z => res4 (face 0 ∘ u) A = res4 (g ∘ u) a ∧ res4 (face 1 ∘ u) A = 0)

set_option synthInstance.maxSize 4096 in
def relative5 (g : Z → B) (a : Co5 B) (A : Co5 (Cyl Z)) :=
  Near (fun u : ℕ → Z => res5 (face 0 ∘ u) A = res5 (g ∘ u) a ∧ res5 (face 1 ∘ u) A = 0)

def Cob (m : Co4 B) (v : Co5 B) :=
  Near (fun u : ℕ → B => d5 (res5 u v) = sq42 (res4 u m))

/-- If Sq² of the glued degree-four class vanishes, its base restriction is exact. -/
def Primary (g : Z → B) :=
  ∀ (m : Co4 B) (v : Co5 B) (M : Co4 (Cyl Z)) (V : Co5 (Cyl Z)),
    Z4 m → Z4 M → Cob m v → Cob M V → relative4 g m M → relative5 g v V → Exact4 m

lemma stage3local {a : Co3 B} {b : Co4 B} {c : Co3 B} {e : Co5 B} {x : Co2 B}
    (h : ClosedOn a b c e) (hx : Anti3 a x) : Z3 (stage3 x c) := by
  unfold ClosedOn at h
  unfold Anti3 at hx
  apply (h.both hx).imp
  intro u hu
  exact stage3_closed (res2 u x) (res3 u c) (by rw [hu.2]; exact hu.1.2.2.1)

lemma stage4local {a : Co3 B} {b : Co4 B} {c : Co3 B} {e : Co5 B} {x : Co2 B}
    (h : ClosedOn a b c e) (hx : Anti3 a x) : Z4 (stage4 x b) := by
  unfold ClosedOn at h
  unfold Anti3 at hx
  apply (h.both hx).imp
  intro u hu
  exact stage4_closed (res2 u x) (res4 u b) (by rw [hu.2]; exact hu.1.2.1)

lemma primlocal {a : Co3 B} {b : Co4 B} {c : Co3 B} {e : Co5 B} {x z : Co2 B}
    (h : ClosedOn a b c e) (hx : Anti3 a x) (hz : Anti3 (stage3 x c) z) :
    Cob (stage4 x b) (primitive x b c e z) := by
  unfold ClosedOn at h
  unfold Anti3 at hx hz
  apply ((h.both hx).both hz).imp
  intro u hu
  obtain ⟨⟨⟨_,hb,hc,he⟩,ex⟩,ez⟩ := hu
  exact primitive_eq (res2 u x) (res4 u b) (res3 u c) (res5 u e) (res2 u z)
    (by rw [ex]; exact hb) (by rw [ex]; exact hc) (by rw [ex]; exact he) ez

lemma zeroStage3 : stage3 (0 : Co2 ℕ) 0 = 0 := by
  funext i j k l
  simp [stage3,tr21,d2]

set_option synthInstance.maxSize 4096 in
lemma zeroStage4 : stage4 (0 : Co2 ℕ) 0 = 0 := by
  funext i j k l m
  simp [stage4,tr22,d2]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma zeroPrim : primitive (0 : Co2 ℕ) 0 0 0 0 = 0 := by
  have he : coneA (0 : Co2 ℕ) = 0 := by
    rw [coneA_eq]
    have h : filling (0 : Co2 ℕ) = 0 := by
      funext i j k
      cases i <;> cases j <;> cases k <;> rfl
    rw [h]
    funext i j k l
    simp [d2]
  funext i j k l m n
  simp only [primitive,transfer,coneCorrection,he,zeroStage3,zeroStage4]
  simp [correction,cup41,cup32]

set_option synthInstance.maxSize 4096 in
omit [TopologicalSpace B] in
lemma match3 (g : Z → B) {x : Co2 B} {y : Co2 (Cyl Z)}
    {c : Co3 B} {C : Co3 (Cyl Z)} (hx : relative2 g x y) (hc : relative3 g c C) :
    relative3 g (stage3 x c) (stage3 y C) := by
  unfold relative2 at hx
  unfold relative3 at *
  apply (hx.both hc).imp
  intro u h
  change stage3 (res2 (face 0 ∘ u) y) (res3 (face 0 ∘ u) C) =
    stage3 (res2 (g ∘ u) x) (res3 (g ∘ u) c) ∧
    stage3 (res2 (face 1 ∘ u) y) (res3 (face 1 ∘ u) C) = 0
  rw [h.1.1,h.2.1,h.1.2,h.2.2,zeroStage3]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
omit [TopologicalSpace B] in
lemma match4 (g : Z → B) {x : Co2 B} {y : Co2 (Cyl Z)}
    {b : Co4 B} {B' : Co4 (Cyl Z)} (hx : relative2 g x y) (hb : relative4 g b B') :
    relative4 g (stage4 x b) (stage4 y B') := by
  unfold relative2 at hx
  unfold relative4 at *
  apply (hx.both hb).imp
  intro u h
  change stage4 (res2 (face 0 ∘ u) y) (res4 (face 0 ∘ u) B') =
    stage4 (res2 (g ∘ u) x) (res4 (g ∘ u) b) ∧
    stage4 (res2 (face 1 ∘ u) y) (res4 (face 1 ∘ u) B') = 0
  rw [h.1.1,h.2.1,h.1.2,h.2.2,zeroStage4]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
omit [TopologicalSpace B] in
lemma match5 (g : Z → B) {x z : Co2 B} {y w : Co2 (Cyl Z)}
    {b : Co4 B} {B' : Co4 (Cyl Z)} {c : Co3 B} {C : Co3 (Cyl Z)} {e : Co5 B}
    {E : Co5 (Cyl Z)} (hx : relative2 g x y) (hb : relative4 g b B')
    (hc : relative3 g c C) (he : relative5 g e E) (hz : relative2 g z w) :
    relative5 g (primitive x b c e z) (primitive y B' C E w) := by
  unfold relative2 at hx hz
  unfold relative3 at hc
  unfold relative4 at hb
  unfold relative5 at *
  apply ((hx.both hb).both (hc.both (he.both hz))).imp
  intro u h
  obtain ⟨⟨⟨x0,x1⟩,b0,b1⟩,⟨c0,c1⟩,⟨e0,e1⟩,z0,z1⟩ := h
  change primitive (res2 (face 0 ∘ u) y) (res4 (face 0 ∘ u) B') (res3 (face 0 ∘ u) C)
    (res5 (face 0 ∘ u) E) (res2 (face 0 ∘ u) w) =
    primitive (res2 (g ∘ u) x) (res4 (g ∘ u) b) (res3 (g ∘ u) c)
      (res5 (g ∘ u) e) (res2 (g ∘ u) z) ∧
    primitive (res2 (face 1 ∘ u) y) (res4 (face 1 ∘ u) B') (res3 (face 1 ∘ u) C)
      (res5 (face 1 ∘ u) E) (res2 (face 1 ∘ u) w) = 0
  rw [x0,b0,c0,e0,z0,x1,b1,c1,e1,z1,zeroPrim]
  exact ⟨rfl,rfl⟩

end ReLU53Work.ModTwo

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
abbrev Shell := U (Y × ℝ × ℝ)

def embed (x : Shell) : Mid := ⟨x.val,point_ne x⟩

def firstMap : Shell → H := f ∘ embed
def secondMap (x : Equator) : Shell := unitize (g x).val (g x).property

lemma first_cont : Continuous firstMap :=
  continuous_f.comp (continuous_subtype_val.subtype_mk _)

lemma second_cont : Continuous secondMap := by
  have hc := continuous_subtype_val.comp continuous_g
  exact ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (g x).property)).smul hc).subtype_mk _

theorem base_exact : V3 (Set.univ : Set Shell) :=
  sphere_v3 (by simp [Y,OMA.S_g_relu_minimal_width_5_3.Vec,Module.finrank_prod,
    Module.finrank_self])

theorem source_exact : V2 (Set.univ : Set Equator) :=
  sphere_v2 (by simp [X,OMA.S_g_relu_minimal_width_5_3.Vec,Module.finrank_prod,
    Module.finrank_self])

lemma deformation_of_contracts (hc : Contracts (fun z : Equator => Q z.val)) :
    ∃ w : Cyl Equator → H, Continuous w ∧ w ∘ face 0 = firstMap ∘ secondMap ∧
      ∃ q, ∀ z, w (1,z) = q := by
  obtain ⟨p,cp,np,hp,c,hc⟩ := hc
  let w : C(Cyl Equator,H) := ⟨fun t => ⟨p t,np t⟩,cp.subtype_mk _⟩
  let u : C(Equator,H) := ⟨firstMap ∘ secondMap,first_cont.comp second_cont⟩
  let v : C(Equator,H) := ⟨f ∘ g,continuous_f.comp continuous_g⟩
  let l : C(Equator,H) := ⟨w ∘ face 1,w.continuous.comp (cont_face 1)⟩
  have hv : v.Homotopic l := by
    exact ⟨⟨w,fun x => Subtype.ext ((hp x).trans (composite x).symm),fun _ => rfl⟩⟩
  let k (q : Cyl Equator) := (1-q.1.val)*‖(g q.2).val‖⁻¹ + q.1.val
  have hk (q : Cyl Equator) : 0 < k q := by
    have hpos := inv_pos.mpr (norm_pos_iff.mpr (g q.2).property)
    rcases lt_or_eq_of_le q.1.property.2 with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hpos) q.1.property.1
    · simp [k,h]
  have hg := continuous_subtype_val.comp (continuous_g.comp
    (continuous_snd : Continuous (Prod.snd : Cyl Equator → Equator)))
  have ck : Continuous k :=
    ((continuous_const.sub continuous_fst.subtype_val).mul
      (hg.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (g q.2).property))).add
      continuous_fst.subtype_val
  let m (q : Cyl Equator) : Mid :=
    ⟨k q • (g q.2).val,smul_ne_zero (hk q).ne' (g q.2).property⟩
  have cm : Continuous m := (ck.smul hg).subtype_mk _
  have hu : u.Homotopic v := by
    refine ⟨⟨⟨f ∘ m,continuous_f.comp cm⟩,?_,?_⟩⟩
    · intro x
      change f (m (0,x)) = f (embed (secondMap x))
      apply congrArg f
      apply Subtype.ext
      simp [m,k,embed,secondMap,unitize]
    · intro x
      change f (m (1,x)) = f (g x)
      apply congrArg f
      apply Subtype.ext
      simp [m,k]
  obtain ⟨R⟩ := hu.trans hv
  have hc' : c ≠ 0 := by
    obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : X × ℝ))).mpr (zero_le_one' ℝ)
    exact (hc ⟨z,hz⟩) ▸ np (1,⟨z,hz⟩)
  refine ⟨R,R.continuous,funext (fun x => R.apply_zero x),⟨c,hc'⟩,fun x => ?_⟩
  rw [R.apply_one]
  exact Subtype.ext (hc x)

end HopfPair
end ReLU53Work
end

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]

lemma missPoint (p : H) : ∃ i : Color, bright p → pick p ≠ i := by
  obtain ⟨i,hi⟩ := exists_ne (pick p)
  exact ⟨i,fun _ => hi.symm⟩

lemma const3 (c : Co3 Color) (h : Supported3 Set.univ c)
    (w : ℕ → H) (p : H) (hw : ∀ i, w i = p) : res3 w (paint3 c) = 0 := by
  obtain ⟨i,hi⟩ := missPoint p
  exact miss3 _ h w i (by intro n; rw [hw]; exact hi)

set_option synthInstance.maxSize 4096 in
lemma const4 (c : Co4 Color) (h : Supported4 Set.univ c)
    (w : ℕ → H) (p : H) (hw : ∀ i, w i = p) : res4 w (paint4 c) = 0 := by
  obtain ⟨i,hi⟩ := missPoint p
  exact miss4 _ h w i (by intro n; rw [hw]; exact hi)

set_option synthInstance.maxSize 4096 in
lemma const5 (c : Co5 Color) (h : Supported5 Set.univ c)
    (w : ℕ → H) (p : H) (hw : ∀ i, w i = p) : res5 w (paint5 c) = 0 := by
  obtain ⟨i,hi⟩ := missPoint p
  exact miss5 _ h w i (by intro n; rw [hw]; exact hi)

/-- The two hypotheses used below involve only primary squares. -/
def Detect (f : B → H) :=
  ∀ (D : Decoration) (x : Co2 B), Anti3 (res3 f (paint3 orient)) x →
    ¬ Exact4 (stage4 x (res4 f (paint4 D.b)))

variable [CompactSpace Z]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
theorem nonextension (f : B → H) (g : Z → B) (cf : Continuous f)
    (cg : Continuous g) (hb : V3 (univ : Set B)) (hz : V2 (univ : Set Z))
    (hF : Detect f) (hG : Primary g) (w : Cyl Z → H) (cw : Continuous w)
    (h0 : w ∘ face 0 = f ∘ g) (p : H) (h1 : ∀ z, w (1,z) = p) : False := by
  obtain ⟨D⟩ := decoration_exists
  have h := (painted D).pull f cf
  have k := (painted D).pull w cw
  have hr3 (c : Co3 Color) (sc : Supported3 Set.univ c) :
      relative3 g (res3 f (paint3 c)) (res3 w (paint3 c)) := by
    intro z
    refine ⟨univ,Filter.univ_mem,fun u _ => ⟨?_,?_⟩⟩
    · exact congrArg (fun l : Z → H => res3 (l ∘ u) (paint3 c)) h0
    · exact const3 _ sc (w ∘ face 1 ∘ u) p (fun i => h1 (u i))
  have hr4 : relative4 g (res4 f (paint4 D.b)) (res4 w (paint4 D.b)) := by
    intro z
    refine ⟨univ,Filter.univ_mem,fun u _ => ⟨?_,?_⟩⟩
    · exact congrArg (fun l : Z → H => res4 (l ∘ u) (paint4 D.b)) h0
    · exact const4 _ D.sb (w ∘ face 1 ∘ u) p (fun i => h1 (u i))
  have hr5 : relative5 g (res5 f (paint5 D.e)) (res5 w (paint5 D.e)) := by
    intro z
    refine ⟨univ,Filter.univ_mem,fun u _ => ⟨?_,?_⟩⟩
    · exact congrArg (fun l : Z → H => res5 (l ∘ u) (paint5 D.e)) h0
    · exact const5 _ D.se (w ∘ face 1 ∘ u) p (fun i => h1 (u i))
  have zh : Z3 (res3 f (paint3 orient)) := by
    unfold ClosedOn at h
    exact h.imp (fun _ ht => ht.1)
  have zk : Z3 (res3 w (paint3 orient)) := by
    unfold ClosedOn at k
    exact k.imp (fun _ ht => ht.1)
  obtain ⟨x,y,hx,hy,hxy⟩ := relative_lift g cg hb hz _ _ zh zk (hr3 _ orient_supported)
  obtain ⟨u,v,hu,hv,huv⟩ := relative_lift g cg hb hz _ _
    (stage3local h hx) (stage3local k hy) (match3 g hxy (hr3 _ D.sc))
  exact hF D x hx (hG _ _ _ _ (stage4local h hx) (stage4local k hy)
    (primlocal h hx hu) (primlocal k hy hv)
    (match4 g hxy hr4) (match5 g hxy hr4 (hr3 _ D.sc) hr5 huv))

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def BySet (s : Set X) (p : (ℕ → X) → Prop) :=
  ∀ x ∈ s, ∃ v ∈ 𝓝 x, ∀ u : ℕ → X, (∀ i, u i ∈ v) → p u

lemma BySet.weaken {s t : Set X} {p : (ℕ → X) → Prop}
    (h : BySet s p) (e : t ⊆ s) : BySet t p := fun x hx => h x (e hx)

lemma BySet.imp {s : Set X} {p q : (ℕ → X) → Prop} (h : BySet s p)
    (e : ∀ u, p u → q u) : BySet s q := by
  intro x hx
  obtain ⟨v,hv,k⟩ := h x hx
  exact ⟨v,hv,fun u hu => e u (k u hu)⟩

lemma BySet.both {s : Set X} {p q : (ℕ → X) → Prop} (h : BySet s p)
    (e : BySet s q) : BySet s (fun u => p u ∧ q u) := by
  intro x hx
  obtain ⟨v,hv,k⟩ := h x hx
  obtain ⟨w,hw,j⟩ := e x hx
  exact ⟨v ∩ w,Filter.inter_mem hv hw,fun u hu =>
    ⟨k u (fun i => (hu i).1),j u (fun i => (hu i).2)⟩⟩

lemma BySet.pull {s : Set X} {p : (ℕ → X) → Prop} (h : BySet s p)
    {t : Set Y} (f : Y → X) (hf : Continuous f) (he : MapsTo f t s) :
    BySet t (fun u => p (f ∘ u)) := by
  intro x hx
  obtain ⟨v,hv,k⟩ := h (f x) (he hx)
  exact ⟨f ⁻¹' v,hf.continuousAt.preimage_mem_nhds hv,fun u hu => k _ hu⟩

lemma bySet_all (p : (ℕ → X) → Prop) : BySet univ p ↔ Near p :=
  ⟨fun h x => h _ (mem_univ x),fun h x _ => h x⟩

def tube (s : Set X) : Set (Cyl X) := univ ×ˢ s

lemma tube_cap {s t : Set X} (h : Collapses t s) : Collapses (tube t) (tube s) := by
  obtain ⟨H,p,hp,h0,h1,ht,hc⟩ := h
  let K (q : I × Cyl X) : Cyl X := (max q.1 q.2.1,H (q.1,q.2.2))
  refine ⟨K,(1,p),⟨mem_univ _,hp⟩,?_,?_,?_,?_⟩
  · intro x; simp [K,h0]
  · intro x; simp only [K,h1,max_eq_left (show x.1 ≤ 1 from x.1.property.2)]
  · intro i x hx
    exact ⟨mem_univ _,ht _ _ hx.2⟩
  · intro i x hx
    have cc : Continuous (fun p : I × Cyl X => (p.1,p.2.2)) := by fun_prop
    have e : ContinuousAt (fun p : I × Cyl X => H (p.1,p.2.2)) (i,x) :=
      ContinuousAt.comp (f := fun p : I × Cyl X => (p.1,p.2.2)) (x := (i,x))
        (hc i x.2 hx.2) cc.continuousAt
    exact (continuous_fst.max continuous_snd.fst).continuousAt.prodMk_nhds e

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def P4 (f g : X → Y) (a : Co4 Y) (x0 x1 x2 x3 : X) : F :=
  ((a (f x0) (g x0) (g x1) (g x2) (g x3) +
    a (f x0) (f x1) (g x1) (g x2) (g x3)) +
    (a (f x0) (f x1) (f x2) (g x2) (g x3) +
    a (f x0) (f x1) (f x2) (f x3) (g x3)))

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Eq4 (s : Set X) (a b : Co4 X) :=
  ∀ x0 x1 x2 x3 x4, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → a x0 x1 x2 x3 x4 = b x0 x1 x2 x3 x4

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def R4 (s : Set X) (a b : Co4 X) :=
  ∃ c : Co3 X, Along s (fun v => Eq4 v (d3 c) (a+b))

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def V4 (s : Set X) :=
  ∀ a : Co4 X, Along s (fun v => onZero5 v (d4 a)) →
    ∃ c : Co3 X, Along s (fun v => Eq4 v (d3 c) a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma refl4 (s : Set X) (a : Co4 X) : R4 s a a := by
  refine ⟨0,fun _ _ => ⟨univ,Filter.univ_mem,?_⟩⟩
  intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  simp only [Pi.add_apply,twice,d3,Pi.zero_apply,zero_add]

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma join4 (s : Set X) (a b c : Co4 X) (hab : R4 s a b)
    (hbc : R4 s b c) : R4 s a c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  refine ⟨u+v,?_⟩
  intro x hx
  obtain ⟨r,hr,kr⟩ := hu x hx
  obtain ⟨t,ht,kt⟩ := hv x hx
  refine ⟨r ∩ t,Filter.inter_mem hr ht,?_⟩
  intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  have e := kr x0 x1 x2 x3 x4 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1)
  have e' := kt x0 x1 x2 x3 x4 (h0.2) (h1.2) (h2.2) (h3.2) (h4.2)
  simp only [d3,Pi.add_apply] at e e' ⊢
  grind only

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma prism4 (a : Co4 Y) (w : Set Y) (hw : onZero5 w (d4 a))
    (f g : X → Y) (v : Set X) (hf : ∀ y ∈ v, f y ∈ w) (hg : ∀ y ∈ v, g y ∈ w) :
    Eq4 v (d3 (P4 f g a)) (res4 f a + res4 g a) := by
  intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  have e0 := hw (f x0) (g x0) (g x1) (g x2) (g x3) (g x4) (hf _ h0) (hg _ h0) (hg _ h1) (hg _ h2) (hg _ h3) (hg _ h4)
  have e1 := hw (f x0) (f x1) (g x1) (g x2) (g x3) (g x4) (hf _ h0) (hf _ h1) (hg _ h1) (hg _ h2) (hg _ h3) (hg _ h4)
  have e2 := hw (f x0) (f x1) (f x2) (g x2) (g x3) (g x4) (hf _ h0) (hf _ h1) (hf _ h2) (hg _ h2) (hg _ h3) (hg _ h4)
  have e3 := hw (f x0) (f x1) (f x2) (f x3) (g x3) (g x4) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hg _ h3) (hg _ h4)
  have e4 := hw (f x0) (f x1) (f x2) (f x3) (f x4) (g x4) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hf _ h4) (hg _ h4)
  simp only [d4,d3,P4,res4,Pi.add_apply] at e0 e1 e2 e3 e4 ⊢
  grind only

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma motion4 {s : Set X} (hs : IsCompact s)
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (a : Co4 Y) (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), onZero5 w (d4 a)) :
    R4 s (res4 (fun x => H (0,x)) a) (res4 (fun x => H (1,x)) a) := by
  apply subdivide hs H cH hP
    (fun i j => R4 s (res4 (fun x => H (i,x)) a) (res4 (fun x => H (j,x)) a))
    (fun _ => refl4 _ _) (fun _ _ _ => join4 _ _ _ _)
  intro i j k
  refine ⟨P4 (fun x => H (i,x)) (fun x => H (j,x)) a,?_⟩
  intro x hx
  obtain ⟨v,hv,w,hw,hi,hj⟩ := k x hx
  exact ⟨v,hv,prism4 _ _ hw _ _ _ hi hj⟩

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma on_cap4 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co4 X) (ha : Along s (fun v => onZero5 v (d4 a))) :
    ∃ b : Co3 X, Along t (fun v => Eq4 v (d3 b) a) := by
  obtain ⟨H,p,hp,i0,i1,he,cc⟩ := h
  obtain ⟨b,hb⟩ := motion4 ht H cc a (fun i x hx => ha _ (he i x hx))
  refine ⟨b + (fun _ _ _ _ => a p p p p p),?_⟩
  intro x hx
  obtain ⟨v,hv,ev⟩ := hb x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  have ee := ev x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  simp only [res4,i0,i1,Pi.add_apply,d3] at ee ⊢
  grind only


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def P5 (f g : X → Y) (a : Co5 Y) (x0 x1 x2 x3 x4 : X) : F :=
  ((a (f x0) (g x0) (g x1) (g x2) (g x3) (g x4) +
    a (f x0) (f x1) (g x1) (g x2) (g x3) (g x4)) +
    (a (f x0) (f x1) (f x2) (g x2) (g x3) (g x4) +
    (a (f x0) (f x1) (f x2) (f x3) (g x3) (g x4) +
    a (f x0) (f x1) (f x2) (f x3) (f x4) (g x4))))

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Eq5 (s : Set X) (a b : Co5 X) :=
  ∀ x0 x1 x2 x3 x4 x5, x0 ∈ s → x1 ∈ s → x2 ∈ s → x3 ∈ s → x4 ∈ s → x5 ∈ s → a x0 x1 x2 x3 x4 x5 = b x0 x1 x2 x3 x4 x5

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def R5 (s : Set X) (a b : Co5 X) :=
  ∃ c : Co4 X, Along s (fun v => Eq5 v (d4 c) (a+b))

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def V5 (s : Set X) :=
  ∀ a : Co5 X, Along s (fun v => onZero6 v (d5 a)) →
    ∃ c : Co4 X, Along s (fun v => Eq5 v (d4 c) a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma refl5 (s : Set X) (a : Co5 X) : R5 s a a := by
  refine ⟨0,fun _ _ => ⟨univ,Filter.univ_mem,?_⟩⟩
  intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  simp only [Pi.add_apply,twice,d4,Pi.zero_apply,zero_add]

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma join5 (s : Set X) (a b c : Co5 X) (hab : R5 s a b)
    (hbc : R5 s b c) : R5 s a c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  refine ⟨u+v,?_⟩
  intro x hx
  obtain ⟨r,hr,kr⟩ := hu x hx
  obtain ⟨t,ht,kt⟩ := hv x hx
  refine ⟨r ∩ t,Filter.inter_mem hr ht,?_⟩
  intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  have e := kr x0 x1 x2 x3 x4 x5 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1) (h5.1)
  have e' := kt x0 x1 x2 x3 x4 x5 (h0.2) (h1.2) (h2.2) (h3.2) (h4.2) (h5.2)
  simp only [d4,Pi.add_apply] at e e' ⊢
  grind only

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma prism5 (a : Co5 Y) (w : Set Y) (hw : onZero6 w (d5 a))
    (f g : X → Y) (v : Set X) (hf : ∀ y ∈ v, f y ∈ w) (hg : ∀ y ∈ v, g y ∈ w) :
    Eq5 v (d4 (P5 f g a)) (res5 f a + res5 g a) := by
  intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  have e0 := hw (f x0) (g x0) (g x1) (g x2) (g x3) (g x4) (g x5) (hf _ h0) (hg _ h0) (hg _ h1) (hg _ h2) (hg _ h3) (hg _ h4) (hg _ h5)
  have e1 := hw (f x0) (f x1) (g x1) (g x2) (g x3) (g x4) (g x5) (hf _ h0) (hf _ h1) (hg _ h1) (hg _ h2) (hg _ h3) (hg _ h4) (hg _ h5)
  have e2 := hw (f x0) (f x1) (f x2) (g x2) (g x3) (g x4) (g x5) (hf _ h0) (hf _ h1) (hf _ h2) (hg _ h2) (hg _ h3) (hg _ h4) (hg _ h5)
  have e3 := hw (f x0) (f x1) (f x2) (f x3) (g x3) (g x4) (g x5) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hg _ h3) (hg _ h4) (hg _ h5)
  have e4 := hw (f x0) (f x1) (f x2) (f x3) (f x4) (g x4) (g x5) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hf _ h4) (hg _ h4) (hg _ h5)
  have e5 := hw (f x0) (f x1) (f x2) (f x3) (f x4) (f x5) (g x5) (hf _ h0) (hf _ h1) (hf _ h2) (hf _ h3) (hf _ h4) (hf _ h5) (hg _ h5)
  simp only [d5,d4,P5,res5,Pi.add_apply] at e0 e1 e2 e3 e4 e5 ⊢
  grind only

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma motion5 {s : Set X} (hs : IsCompact s)
    (H : I × X → Y) (cH : ∀ t x, x ∈ s → ContinuousAt H (t,x))
    (a : Co5 Y) (hP : ∀ t x, x ∈ s → ∃ w ∈ 𝓝 (H (t,x)), onZero6 w (d5 a)) :
    R5 s (res5 (fun x => H (0,x)) a) (res5 (fun x => H (1,x)) a) := by
  apply subdivide hs H cH hP
    (fun i j => R5 s (res5 (fun x => H (i,x)) a) (res5 (fun x => H (j,x)) a))
    (fun _ => refl5 _ _) (fun _ _ _ => join5 _ _ _ _)
  intro i j k
  refine ⟨P5 (fun x => H (i,x)) (fun x => H (j,x)) a,?_⟩
  intro x hx
  obtain ⟨v,hv,w,hw,hi,hj⟩ := k x hx
  exact ⟨v,hv,prism5 _ _ hw _ _ _ hi hj⟩

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma on_cap5 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    (a : Co5 X) (ha : Along s (fun v => onZero6 v (d5 a))) :
    ∃ b : Co4 X, Along t (fun v => Eq5 v (d4 b) a) := by
  obtain ⟨H,p,hp,i0,i1,he,cc⟩ := h
  obtain ⟨b,hb⟩ := motion5 ht H cc a (fun i x hx => ha _ (he i x hx))
  obtain ⟨w,hw,ew⟩ := ha _ hp
  have h' : p ∈ w := mem_of_mem_nhds hw
  have ze := ew p p p p p p p h' h' h' h' h' h' h'
  simp only [d5] at ze
  refine ⟨b,?_⟩
  intro x hx
  obtain ⟨v,hv,ev⟩ := hb x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  have ee := ev x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  simp only [res5,i0,i1,Pi.add_apply,d4] at ee ⊢
  grind only


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Prim1 (s : Set X) (a : Co1 X) (b : Co0 X) :=
  BySet s (fun u => d0 (res0 u b) = res1 u a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Clo1 (s : Set X) (a : Co1 X) := BySet s (fun u => d1 (res1 u a) = 0)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq1_from {s : Set X} {a : Co1 X} {b : Co0 X} (h : Prim1 s a b) :
    Along s (fun v => Eq1 v (d0 b) a) := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 h0 h1
  let u : ℕ → X
    | 0 => x0
    | _ => x1
  have he : d0 (res0 u b) = res1 u a := ev u (by rintro (_|z) <;> assumption)
  exact congrArg (fun w : Co1 ℕ => w 0 1) he

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq1_to {s : Set X} {a : Co1 X} {b : Co0 X}
    (h : Along s (fun v => Eq1 v (d0 b) a)) : Prim1 s a b := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,fun u hu => ?_⟩
  funext x0 x1
  exact ev _ _ (hu x0) (hu x1)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma cap1 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    {a : Co1 X} (ha : Clo1 s a) : ∃ b, Prim1 t a b := by
  have hz : Along s (fun v => onZero2 v (d1 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,?_⟩
    intro x0 x1 x2 h0 h1 h2
    let u : ℕ → X
      | 0 => x0
      | 1 => x1
      | _ => x2
    have he : d1 (res1 u a) = 0 := ev u (by rintro (_|_|z) <;> assumption)
    exact congrArg (fun w : Co2 ℕ => w 0 1 2) he
  obtain ⟨b,hb⟩ := on_cap1 ht h a hz
  exact ⟨b,eq1_to hb⟩


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Prim2 (s : Set X) (a : Co2 X) (b : Co1 X) :=
  BySet s (fun u => d1 (res1 u b) = res2 u a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Clo2 (s : Set X) (a : Co2 X) := BySet s (fun u => d2 (res2 u a) = 0)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq2_from {s : Set X} {a : Co2 X} {b : Co1 X} (h : Prim2 s a b) :
    Along s (fun v => Eq2 v (d1 b) a) := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 h0 h1 h2
  let u : ℕ → X
    | 0 => x0
    | 1 => x1
    | _ => x2
  have he : d1 (res1 u b) = res2 u a := ev u (by rintro (_|_|z) <;> assumption)
  exact congrArg (fun w : Co2 ℕ => w 0 1 2) he

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq2_to {s : Set X} {a : Co2 X} {b : Co1 X}
    (h : Along s (fun v => Eq2 v (d1 b) a)) : Prim2 s a b := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,fun u hu => ?_⟩
  funext x0 x1 x2
  exact ev _ _ _ (hu x0) (hu x1) (hu x2)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma cap2 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    {a : Co2 X} (ha : Clo2 s a) : ∃ b, Prim2 t a b := by
  have hz : Along s (fun v => onZero3 v (d2 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    let u : ℕ → X
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | _ => x3
    have he : d2 (res2 u a) = 0 := ev u (by rintro (_|_|_|z) <;> assumption)
    exact congrArg (fun w : Co3 ℕ => w 0 1 2 3) he
  obtain ⟨b,hb⟩ := on_cap2 ht h a hz
  exact ⟨b,eq2_to hb⟩


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Prim3 (s : Set X) (a : Co3 X) (b : Co2 X) :=
  BySet s (fun u => d2 (res2 u b) = res3 u a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Clo3 (s : Set X) (a : Co3 X) := BySet s (fun u => d3 (res3 u a) = 0)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq3_from {s : Set X} {a : Co3 X} {b : Co2 X} (h : Prim3 s a b) :
    Along s (fun v => Eq3 v (d2 b) a) := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 h0 h1 h2 h3
  let u : ℕ → X
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | _ => x3
  have he : d2 (res2 u b) = res3 u a := ev u (by rintro (_|_|_|z) <;> assumption)
  exact congrArg (fun w : Co3 ℕ => w 0 1 2 3) he

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq3_to {s : Set X} {a : Co3 X} {b : Co2 X}
    (h : Along s (fun v => Eq3 v (d2 b) a)) : Prim3 s a b := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,fun u hu => ?_⟩
  funext x0 x1 x2 x3
  exact ev _ _ _ _ (hu x0) (hu x1) (hu x2) (hu x3)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma cap3 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    {a : Co3 X} (ha : Clo3 s a) : ∃ b, Prim3 t a b := by
  have hz : Along s (fun v => onZero4 v (d3 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,?_⟩
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    let u : ℕ → X
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | _ => x4
    have he : d3 (res3 u a) = 0 := ev u (by rintro (_|_|_|_|z) <;> assumption)
    exact congrArg (fun w : Co4 ℕ => w 0 1 2 3 4) he
  obtain ⟨b,hb⟩ := on_cap3 ht h a hz
  exact ⟨b,eq3_to hb⟩


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Prim4 (s : Set X) (a : Co4 X) (b : Co3 X) :=
  BySet s (fun u => d3 (res3 u b) = res4 u a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Clo4 (s : Set X) (a : Co4 X) := BySet s (fun u => d4 (res4 u a) = 0)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq4_from {s : Set X} {a : Co4 X} {b : Co3 X} (h : Prim4 s a b) :
    Along s (fun v => Eq4 v (d3 b) a) := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
  let u : ℕ → X
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | _ => x4
  have he : d3 (res3 u b) = res4 u a := ev u (by rintro (_|_|_|_|z) <;> assumption)
  exact congrArg (fun w : Co4 ℕ => w 0 1 2 3 4) he

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq4_to {s : Set X} {a : Co4 X} {b : Co3 X}
    (h : Along s (fun v => Eq4 v (d3 b) a)) : Prim4 s a b := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,fun u hu => ?_⟩
  funext x0 x1 x2 x3 x4
  exact ev _ _ _ _ _ (hu x0) (hu x1) (hu x2) (hu x3) (hu x4)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma cap4 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    {a : Co4 X} (ha : Clo4 s a) : ∃ b, Prim4 t a b := by
  have hz : Along s (fun v => onZero5 v (d4 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,?_⟩
    intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    let u : ℕ → X
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | 4 => x4
      | _ => x5
    have he : d4 (res4 u a) = 0 := ev u (by rintro (_|_|_|_|_|z) <;> assumption)
    exact congrArg (fun w : Co5 ℕ => w 0 1 2 3 4 5) he
  obtain ⟨b,hb⟩ := on_cap4 ht h a hz
  exact ⟨b,eq4_to hb⟩


set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Prim5 (s : Set X) (a : Co5 X) (b : Co4 X) :=
  BySet s (fun u => d4 (res4 u b) = res5 u a)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Clo5 (s : Set X) (a : Co5 X) := BySet s (fun u => d5 (res5 u a) = 0)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq5_from {s : Set X} {a : Co5 X} {b : Co4 X} (h : Prim5 s a b) :
    Along s (fun v => Eq5 v (d4 b) a) := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,?_⟩
  intro x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
  let u : ℕ → X
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | 4 => x4
    | _ => x5
  have he : d4 (res4 u b) = res5 u a := ev u (by rintro (_|_|_|_|_|z) <;> assumption)
  exact congrArg (fun w : Co5 ℕ => w 0 1 2 3 4 5) he

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma eq5_to {s : Set X} {a : Co5 X} {b : Co4 X}
    (h : Along s (fun v => Eq5 v (d4 b) a)) : Prim5 s a b := by
  intro x hx
  obtain ⟨v,hv,ev⟩ := h x hx
  refine ⟨v,hv,fun u hu => ?_⟩
  funext x0 x1 x2 x3 x4 x5
  exact ev _ _ _ _ _ _ (hu x0) (hu x1) (hu x2) (hu x3) (hu x4) (hu x5)

set_option synthInstance.maxHeartbeats 350000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma cap5 {s t : Set X} (ht : IsCompact t) (h : Collapses t s)
    {a : Co5 X} (ha : Clo5 s a) : ∃ b, Prim5 t a b := by
  have hz : Along s (fun v => onZero6 v (d5 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,?_⟩
    intro x0 x1 x2 x3 x4 x5 x6 h0 h1 h2 h3 h4 h5 h6
    let u : ℕ → X
      | 0 => x0
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | 4 => x4
      | 5 => x5
      | _ => x6
    have he : d5 (res5 u a) = 0 := ev u (by rintro (_|_|_|_|_|_|z) <;> assumption)
    exact congrArg (fun w : Co6 ℕ => w 0 1 2 3 4 5 6) he
  obtain ⟨b,hb⟩ := on_cap5 ht h a hz
  exact ⟨b,eq5_to hb⟩

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Joint2 (g : X → Y) (s : Set X) (a : Co2 Y) (A : Co2 (Cyl X)) :=
  BySet s (fun u => res2 (face 0 ∘ u) A = res2 (g ∘ u) a ∧ res2 (face 1 ∘ u) A = 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma conj2 {g : X → Y} {s : Set X} {a : Co2 Y} {A : Co2 (Cyl X)}
    {b : Co2 Y} {B : Co2 (Cyl X)} (h : Joint2 g s a A) (k : Joint2 g s b B) :
    Joint2 g s (a+b) (A+B) := by
  unfold Joint2 at *
  apply (h.both k).imp
  intro u hu
  change res2 (face 0 ∘ u) A + res2 (face 0 ∘ u) B =
      res2 (g ∘ u) a + res2 (g ∘ u) b ∧
    res2 (face 1 ∘ u) A + res2 (face 1 ∘ u) B = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2,add_zero]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Joint3 (g : X → Y) (s : Set X) (a : Co3 Y) (A : Co3 (Cyl X)) :=
  BySet s (fun u => res3 (face 0 ∘ u) A = res3 (g ∘ u) a ∧ res3 (face 1 ∘ u) A = 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma conj3 {g : X → Y} {s : Set X} {a : Co3 Y} {A : Co3 (Cyl X)}
    {b : Co3 Y} {B : Co3 (Cyl X)} (h : Joint3 g s a A) (k : Joint3 g s b B) :
    Joint3 g s (a+b) (A+B) := by
  unfold Joint3 at *
  apply (h.both k).imp
  intro u hu
  change res3 (face 0 ∘ u) A + res3 (face 0 ∘ u) B =
      res3 (g ∘ u) a + res3 (g ∘ u) b ∧
    res3 (face 1 ∘ u) A + res3 (face 1 ∘ u) B = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2,add_zero]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Joint4 (g : X → Y) (s : Set X) (a : Co4 Y) (A : Co4 (Cyl X)) :=
  BySet s (fun u => res4 (face 0 ∘ u) A = res4 (g ∘ u) a ∧ res4 (face 1 ∘ u) A = 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma conj4 {g : X → Y} {s : Set X} {a : Co4 Y} {A : Co4 (Cyl X)}
    {b : Co4 Y} {B : Co4 (Cyl X)} (h : Joint4 g s a A) (k : Joint4 g s b B) :
    Joint4 g s (a+b) (A+B) := by
  unfold Joint4 at *
  apply (h.both k).imp
  intro u hu
  change res4 (face 0 ∘ u) A + res4 (face 0 ∘ u) B =
      res4 (g ∘ u) a + res4 (g ∘ u) b ∧
    res4 (face 1 ∘ u) A + res4 (face 1 ∘ u) B = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2,add_zero]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Joint5 (g : X → Y) (s : Set X) (a : Co5 Y) (A : Co5 (Cyl X)) :=
  BySet s (fun u => res5 (face 0 ∘ u) A = res5 (g ∘ u) a ∧ res5 (face 1 ∘ u) A = 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma conj5 {g : X → Y} {s : Set X} {a : Co5 Y} {A : Co5 (Cyl X)}
    {b : Co5 Y} {B : Co5 (Cyl X)} (h : Joint5 g s a A) (k : Joint5 g s b B) :
    Joint5 g s (a+b) (A+B) := by
  unfold Joint5 at *
  apply (h.both k).imp
  intro u hu
  change res5 (face 0 ∘ u) A + res5 (face 0 ∘ u) B =
      res5 (g ∘ u) a + res5 (g ∘ u) b ∧
    res5 (face 1 ∘ u) A + res5 (face 1 ∘ u) B = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2,add_zero]
  exact ⟨rfl,rfl⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma onPair3 (g : X → Y) (cg : Continuous g)
    {s t : Set X} {q r : Set Y} (hs : IsCompact s) (hq : IsCompact q)
    (hc : Collapses s t) (selfCap : Collapses s s) (hd : Collapses q r) (hsg : MapsTo g s q)
    {a : Co3 Y} {A : Co3 (Cyl X)} (ha : Clo3 r a) (hA : Clo3 (tube t) A)
    (h : Joint3 g t a A) :
    ∃ x y, Prim3 q a x ∧ Prim3 (tube s) A y ∧ Joint2 g s x y := by
  obtain ⟨x,hx⟩ := cap3 hq hd ha
  obtain ⟨y,hy⟩ := cap3 (isCompact_univ.prod hs) (tube_cap hc) hA
  unfold Prim3 at hx hy
  have sub : s ⊆ t := by
    obtain ⟨H,p,hp,h0,h1,k,cc⟩ := hc
    intro i hi
    simpa only [h0] using k 0 i hi
  have hw : Clo2 s (res2 (face 0) y + res2 g x) := by
    unfold Joint3 at h
    apply (((h.weaken sub).both (hx.pull g cg hsg)).both
      (hy.pull (face 0) (cont_face _) (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    change d2 (res2 (face 0 ∘ u) y + res2 (g ∘ u) x) = 0
    rw [d2sum,hh.2,hh.1.2,hh.1.1.1]
    funext x0 x1 x2 x3
    exact twice _
  have ht : Clo2 s (res2 (face 1) y) := by
    unfold Joint3 at h
    apply ((h.weaken sub).both (hy.pull (face 1) (cont_face _)
      (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    exact hh.2.trans hh.1.2
  obtain ⟨v,hv⟩ := cap2 hs selfCap hw
  obtain ⟨w,hw'⟩ := cap2 hs selfCap ht
  let k : Co1 (Cyl X) := fun x0 x1 => if x0.1 = 0 then v x0.2 x1.2 else w x0.2 x1.2
  refine ⟨x,y+d1 k,hx,?_,?_⟩
  · apply hy.imp
    intro u hu
    change d2 (res2 u y + d1 (res1 u k)) = _
    rw [d2sum,dd3,add_zero]
    exact hu
  · unfold Prim2 at hv hw'
    apply (hv.both hw').imp
    intro u hu
    have h0 : res1 (face 0 ∘ u) k = res1 u v := by
      funext x0 x1
      simp [res1,face,k]
    have h1 : res1 (face 1 ∘ u) k = res1 u w := by
      funext x0 x1
      simp [res1,face,k]
    constructor
    · change res2 (face 0 ∘ u) y + d1 (res1 (face 0 ∘ u) k) = res2 (g ∘ u) x
      rw [h0,hu.1]
      change res2 (face 0 ∘ u) y + (res2 (face 0 ∘ u) y + res2 (g ∘ u) x) = _
      funext x0 x1 x2
      simp only [Pi.add_apply,← add_assoc,twice,zero_add]
    · change res2 (face 1 ∘ u) y + d1 (res1 (face 1 ∘ u) k) = 0
      rw [h1,hu.2]
      funext x0 x1 x2
      exact twice _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma onPair4 (g : X → Y) (cg : Continuous g)
    {s t : Set X} {q r : Set Y} (hs : IsCompact s) (hq : IsCompact q)
    (hc : Collapses s t) (selfCap : Collapses s s) (hd : Collapses q r) (hsg : MapsTo g s q)
    {a : Co4 Y} {A : Co4 (Cyl X)} (ha : Clo4 r a) (hA : Clo4 (tube t) A)
    (h : Joint4 g t a A) :
    ∃ x y, Prim4 q a x ∧ Prim4 (tube s) A y ∧ Joint3 g s x y := by
  obtain ⟨x,hx⟩ := cap4 hq hd ha
  obtain ⟨y,hy⟩ := cap4 (isCompact_univ.prod hs) (tube_cap hc) hA
  unfold Prim4 at hx hy
  have sub : s ⊆ t := by
    obtain ⟨H,p,hp,h0,h1,k,cc⟩ := hc
    intro i hi
    simpa only [h0] using k 0 i hi
  have hw : Clo3 s (res3 (face 0) y + res3 g x) := by
    unfold Joint4 at h
    apply (((h.weaken sub).both (hx.pull g cg hsg)).both
      (hy.pull (face 0) (cont_face _) (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    change d3 (res3 (face 0 ∘ u) y + res3 (g ∘ u) x) = 0
    rw [d3sum,hh.2,hh.1.2,hh.1.1.1]
    funext x0 x1 x2 x3 x4
    exact twice _
  have ht : Clo3 s (res3 (face 1) y) := by
    unfold Joint4 at h
    apply ((h.weaken sub).both (hy.pull (face 1) (cont_face _)
      (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    exact hh.2.trans hh.1.2
  obtain ⟨v,hv⟩ := cap3 hs selfCap hw
  obtain ⟨w,hw'⟩ := cap3 hs selfCap ht
  let k : Co2 (Cyl X) := fun x0 x1 x2 => if x0.1 = 0 then v x0.2 x1.2 x2.2 else w x0.2 x1.2 x2.2
  refine ⟨x,y+d2 k,hx,?_,?_⟩
  · apply hy.imp
    intro u hu
    change d3 (res3 u y + d2 (res2 u k)) = _
    rw [d3sum,dd4,add_zero]
    exact hu
  · unfold Prim3 at hv hw'
    apply (hv.both hw').imp
    intro u hu
    have h0 : res2 (face 0 ∘ u) k = res2 u v := by
      funext x0 x1 x2
      simp [res2,face,k]
    have h1 : res2 (face 1 ∘ u) k = res2 u w := by
      funext x0 x1 x2
      simp [res2,face,k]
    constructor
    · change res3 (face 0 ∘ u) y + d2 (res2 (face 0 ∘ u) k) = res3 (g ∘ u) x
      rw [h0,hu.1]
      change res3 (face 0 ∘ u) y + (res3 (face 0 ∘ u) y + res3 (g ∘ u) x) = _
      funext x0 x1 x2 x3
      simp only [Pi.add_apply,← add_assoc,twice,zero_add]
    · change res3 (face 1 ∘ u) y + d2 (res2 (face 1 ∘ u) k) = 0
      rw [h1,hu.2]
      funext x0 x1 x2 x3
      exact twice _

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma onPair5 (g : X → Y) (cg : Continuous g)
    {s t : Set X} {q r : Set Y} (hs : IsCompact s) (hq : IsCompact q)
    (hc : Collapses s t) (selfCap : Collapses s s) (hd : Collapses q r) (hsg : MapsTo g s q)
    {a : Co5 Y} {A : Co5 (Cyl X)} (ha : Clo5 r a) (hA : Clo5 (tube t) A)
    (h : Joint5 g t a A) :
    ∃ x y, Prim5 q a x ∧ Prim5 (tube s) A y ∧ Joint4 g s x y := by
  obtain ⟨x,hx⟩ := cap5 hq hd ha
  obtain ⟨y,hy⟩ := cap5 (isCompact_univ.prod hs) (tube_cap hc) hA
  unfold Prim5 at hx hy
  have sub : s ⊆ t := by
    obtain ⟨H,p,hp,h0,h1,k,cc⟩ := hc
    intro i hi
    simpa only [h0] using k 0 i hi
  have hw : Clo4 s (res4 (face 0) y + res4 g x) := by
    unfold Joint5 at h
    apply (((h.weaken sub).both (hx.pull g cg hsg)).both
      (hy.pull (face 0) (cont_face _) (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    change d4 (res4 (face 0 ∘ u) y + res4 (g ∘ u) x) = 0
    rw [d4sum,hh.2,hh.1.2,hh.1.1.1]
    funext x0 x1 x2 x3 x4 x5
    exact twice _
  have ht : Clo4 s (res4 (face 1) y) := by
    unfold Joint5 at h
    apply ((h.weaken sub).both (hy.pull (face 1) (cont_face _)
      (fun _ hi => ⟨mem_univ _,hi⟩))).imp
    intro u hh
    exact hh.2.trans hh.1.2
  obtain ⟨v,hv⟩ := cap4 hs selfCap hw
  obtain ⟨w,hw'⟩ := cap4 hs selfCap ht
  let k : Co3 (Cyl X) := fun x0 x1 x2 x3 => if x0.1 = 0 then v x0.2 x1.2 x2.2 x3.2 else w x0.2 x1.2 x2.2 x3.2
  refine ⟨x,y+d3 k,hx,?_,?_⟩
  · apply hy.imp
    intro u hu
    change d4 (res4 u y + d3 (res3 u k)) = _
    rw [d4sum,dd5,add_zero]
    exact hu
  · unfold Prim4 at hv hw'
    apply (hv.both hw').imp
    intro u hu
    have h0 : res3 (face 0 ∘ u) k = res3 u v := by
      funext x0 x1 x2 x3
      simp [res3,face,k]
    have h1 : res3 (face 1 ∘ u) k = res3 u w := by
      funext x0 x1 x2 x3
      simp [res3,face,k]
    constructor
    · change res4 (face 0 ∘ u) y + d3 (res3 (face 0 ∘ u) k) = res4 (g ∘ u) x
      rw [h0,hu.1]
      change res4 (face 0 ∘ u) y + (res4 (face 0 ∘ u) y + res4 (g ∘ u) x) = _
      funext x0 x1 x2 x3 x4
      simp only [Pi.add_apply,← add_assoc,twice,zero_add]
    · change res4 (face 1 ∘ u) y + d3 (res3 (face 1 ∘ u) k) = 0
      rw [h1,hu.2]
      funext x0 x1 x2 x3 x4
      exact twice _

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def cup21 (a b : Co2 X) (x0 x1 x2 x3 : X) : F :=
  ((a x0 x1 x3 * b x1 x2 x3) +
    (a x0 x2 x3 * b x0 x1 x2))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def cup31 (a b : Co3 X) (x0 x1 x2 x3 x4 : X) : F :=
  (((a x0 x1 x3 x4 * b x1 x2 x3 x4) +
    (a x0 x1 x2 x3 * b x1 x2 x3 x4)) +
    ((a x0 x2 x3 x4 * b x0 x1 x2 x4) +
    (a x0 x1 x2 x3 * b x0 x1 x3 x4)))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def tr32 (x : Co3 X) (a : Co4 X) (x0 x1 x2 x3 x4 x5 : X) : F :=
  ((((x x0 x1 x4 x5 * a x1 x2 x3 x4 x5) +
    (x x0 x1 x3 x4 * a x1 x2 x3 x4 x5)) +
    ((x x0 x1 x2 x3 * a x1 x2 x3 x4 x5) +
    (x x0 x3 x4 x5 * a x0 x1 x2 x3 x5))) +
    (((x x0 x2 x3 x4 * a x0 x1 x2 x4 x5) +
    (x x0 x1 x2 x3 * a x0 x1 x3 x4 x5)) +
    ((x x2 x3 x4 x5 * x x0 x1 x2 x5) +
    ((x x1 x2 x3 x4 * x x0 x1 x4 x5) +
    (x x0 x1 x2 x3 * x x0 x3 x4 x5)))))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] in
lemma trans32 (x : Co3 X) :
    d5 (tr32 x (d3 x)) = sq42 (d3 x) := by
  funext i j k l m n o
  simp only [d5,tr32,d3,sq42]
  grind only

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] in
lemma cross22 (m b : Co2 X) (hm : d2 m = 0) :
    d3 (cup21 m b) = sq22 m + tr22 b (d2 b) + tr22 (m + b) (d2 b) := by
  funext x0 x1 x2 x3 x4
  have z0 := congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3
  have z1 := congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x4
  have z2 := congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x4
  have z3 := congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x4
  have z4 := congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x4
  clear hm
  simp only [d3,cup21,sq22,tr22,d2,Pi.add_apply, Pi.zero_apply] at *
  grind only

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] in
lemma cross32 (m b : Co3 X) (hm : d3 m = 0) :
    d4 (cup31 m b) = sq32 m + tr32 b (d3 b) + tr32 (m + b) (d3 b) := by
  funext x0 x1 x2 x3 x4 x5
  have z0 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x4
  have z1 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x3) x5
  have z2 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x2) x4) x5
  have z3 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x1) x3) x4) x5
  have z4 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x0) x2) x3) x4) x5
  have z5 := congrFun (congrFun (congrFun (congrFun (congrFun (hm) x1) x2) x3) x4) x5
  clear hm
  simp only [d4,cup31,sq32,tr32,d3,Pi.add_apply, Pi.zero_apply] at *
  grind only


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Square2 (s : Set X) (a : Co2 X) (b : Co3 X) :=
  BySet s (fun u => d3 (res3 u b) = sq22 (res2 u a))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Test2 (g : X → Y) (s : Set X) (r : Set Y) :=
  ∀ (a : Co2 Y) (b : Co3 Y) (A : Co2 (Cyl X)) (B : Co3 (Cyl X)),
    Clo2 r a → Clo2 (tube s) A → Square2 r a b → Square2 (tube s) A B →
      Joint2 g s a A → Joint3 g s b B → ∃ v, Prim2 r a v


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Square3 (s : Set X) (a : Co3 X) (b : Co4 X) :=
  BySet s (fun u => d4 (res4 u b) = sq32 (res3 u a))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Test3 (g : X → Y) (s : Set X) (r : Set Y) :=
  ∀ (a : Co3 Y) (b : Co4 Y) (A : Co3 (Cyl X)) (B : Co4 (Cyl X)),
    Clo3 r a → Clo3 (tube s) A → Square3 r a b → Square3 (tube s) A B →
      Joint3 g s a A → Joint4 g s b B → ∃ v, Prim3 r a v


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Square4 (s : Set X) (a : Co4 X) (b : Co5 X) :=
  BySet s (fun u => d5 (res5 u b) = sq42 (res4 u a))

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def Test4 (g : X → Y) (s : Set X) (r : Set Y) :=
  ∀ (a : Co4 Y) (b : Co5 Y) (A : Co4 (Cyl X)) (B : Co5 (Cyl X)),
    Clo4 r a → Clo4 (tube s) A → Square4 r a b → Square4 (tube s) A B →
      Joint4 g s a A → Joint5 g s b B → ∃ v, Prim4 r a v


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def shift2 (x : Co2 X) (b : Co4 X) := b + tr22 x (d2 x)

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma shift2_closed {s : Set X} {a : Co3 X} {b : Co4 X} {x : Co2 X}
    (h : Square3 s a b) (e : Prim3 s a x) : Clo4 s (shift2 x b) := by
  unfold Prim3 at e
  unfold Square3 at h
  apply (h.both e).imp
  intro u hu
  change d4 (res4 u b + tr22 (res2 u x) (d2 (res2 u x))) = 0
  rw [d4sum,trans22,hu.2,hu.1]
  funext x0 x1 x2 x3 x4 x5
  exact twice _

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma shift2_joint {g : X → Y} {s : Set X} {x : Co2 Y} {y : Co2 (Cyl X)}
    {b : Co4 Y} {B : Co4 (Cyl X)} (h : Joint2 g s x y) (e : Joint4 g s b B) :
    Joint4 g s (shift2 x b) (shift2 y B) := by
  unfold Joint4 at e
  unfold Joint2 at h
  apply (h.both e).imp
  intro u hu
  change shift2 (res2 (face 0 ∘ u) y) (res4 (face 0 ∘ u) B) =
    shift2 (res2 (g ∘ u) x) (res4 (g ∘ u) b) ∧
    shift2 (res2 (face 1 ∘ u) y) (res4 (face 1 ∘ u) B) = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2]
  refine ⟨rfl,?_⟩
  funext x0 x1 x2 x3 x4
  simp [shift2,tr22]

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def diff2 (x y : Co2 X) (v w : Co3 X) := v+w+cup21 (x+y) y

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] in
lemma diff2_alg {a : Co3 X} {b : Co4 X} {x y : Co2 X} {v w : Co3 X}
    (hx : d2 x = a) (hy : d2 y = a)
    (hv : d3 v = shift2 x b) (hw : d3 w = shift2 y b) :
    d2 (x+y) = 0 ∧ d3 (diff2 x y v w) = sq22 (x+y) := by
  have h : d2 (x+y) = 0 := by
    rw [d2sum,hx,hy]
    funext x0 x1 x2 x3
    exact twice _
  have eq : x+y+y=x := by
    funext x0 x1 x2
    simp only [Pi.add_apply,add_assoc,twice,add_zero]
  refine ⟨h,?_⟩
  rw [diff2,d3sum,d3sum,hv,hw,cross22 _ _ h,eq,shift2,shift2,hy,hx]
  funext x0 x1 x2 x3 x4
  simp only [Pi.add_apply]
  grind only

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma diff2_joint {g : X → Y} {s : Set X} {x y : Co2 Y} {X' Y' : Co2 (Cyl X)}
    {v w : Co3 Y} {V W : Co3 (Cyl X)} (hx : Joint2 g s x X') (hy : Joint2 g s y Y')
    (hv : Joint3 g s v V) (hw : Joint3 g s w W) :
    Joint3 g s (diff2 x y v w) (diff2 X' Y' V W) := by
  unfold Joint3 at hv hw
  unfold Joint2 at hx hy
  apply ((hx.both hy).both (hv.both hw)).imp
  intro u hu
  obtain ⟨⟨⟨h0,h1⟩,y0,y1⟩,⟨v0,v1⟩,w0,w1⟩ := hu
  change diff2 (res2 (face 0 ∘ u) X') (res2 (face 0 ∘ u) Y')
    (res3 (face 0 ∘ u) V) (res3 (face 0 ∘ u) W) =
    diff2 (res2 (g ∘ u) x) (res2 (g ∘ u) y)
    (res3 (g ∘ u) v) (res3 (g ∘ u) w) ∧
    diff2 (res2 (face 1 ∘ u) X') (res2 (face 1 ∘ u) Y')
      (res3 (face 1 ∘ u) V) (res3 (face 1 ∘ u) W) = 0
  rw [h0,h1,y0,y1,v0,v1,w0,w1]
  refine ⟨rfl,?_⟩
  funext x0 x1 x2 x3
  simp [diff2,cup21]


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def shift3 (x : Co3 X) (b : Co5 X) := b + tr32 x (d3 x)

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma shift3_closed {s : Set X} {a : Co4 X} {b : Co5 X} {x : Co3 X}
    (h : Square4 s a b) (e : Prim4 s a x) : Clo5 s (shift3 x b) := by
  unfold Prim4 at e
  unfold Square4 at h
  apply (h.both e).imp
  intro u hu
  change d5 (res5 u b + tr32 (res3 u x) (d3 (res3 u x))) = 0
  rw [d5sum,trans32,hu.2,hu.1]
  funext x0 x1 x2 x3 x4 x5 x6
  exact twice _

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma shift3_joint {g : X → Y} {s : Set X} {x : Co3 Y} {y : Co3 (Cyl X)}
    {b : Co5 Y} {B : Co5 (Cyl X)} (h : Joint3 g s x y) (e : Joint5 g s b B) :
    Joint5 g s (shift3 x b) (shift3 y B) := by
  unfold Joint5 at e
  unfold Joint3 at h
  apply (h.both e).imp
  intro u hu
  change shift3 (res3 (face 0 ∘ u) y) (res5 (face 0 ∘ u) B) =
    shift3 (res3 (g ∘ u) x) (res5 (g ∘ u) b) ∧
    shift3 (res3 (face 1 ∘ u) y) (res5 (face 1 ∘ u) B) = 0
  rw [hu.1.1,hu.2.1,hu.1.2,hu.2.2]
  refine ⟨rfl,?_⟩
  funext x0 x1 x2 x3 x4 x5
  simp [shift3,tr32]

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def diff3 (x y : Co3 X) (v w : Co4 X) := v+w+cup31 (x+y) y

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace X] in
lemma diff3_alg {a : Co4 X} {b : Co5 X} {x y : Co3 X} {v w : Co4 X}
    (hx : d3 x = a) (hy : d3 y = a)
    (hv : d4 v = shift3 x b) (hw : d4 w = shift3 y b) :
    d3 (x+y) = 0 ∧ d4 (diff3 x y v w) = sq32 (x+y) := by
  have h : d3 (x+y) = 0 := by
    rw [d3sum,hx,hy]
    funext x0 x1 x2 x3 x4
    exact twice _
  have eq : x+y+y=x := by
    funext x0 x1 x2 x3
    simp only [Pi.add_apply,add_assoc,twice,add_zero]
  refine ⟨h,?_⟩
  rw [diff3,d4sum,d4sum,hv,hw,cross32 _ _ h,eq,shift3,shift3,hy,hx]
  funext x0 x1 x2 x3 x4 x5
  simp only [Pi.add_apply]
  grind only

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
omit [TopologicalSpace Y] in
lemma diff3_joint {g : X → Y} {s : Set X} {x y : Co3 Y} {X' Y' : Co3 (Cyl X)}
    {v w : Co4 Y} {V W : Co4 (Cyl X)} (hx : Joint3 g s x X') (hy : Joint3 g s y Y')
    (hv : Joint4 g s v V) (hw : Joint4 g s w W) :
    Joint4 g s (diff3 x y v w) (diff3 X' Y' V W) := by
  unfold Joint4 at hv hw
  unfold Joint3 at hx hy
  apply ((hx.both hy).both (hv.both hw)).imp
  intro u hu
  obtain ⟨⟨⟨h0,h1⟩,y0,y1⟩,⟨v0,v1⟩,w0,w1⟩ := hu
  change diff3 (res3 (face 0 ∘ u) X') (res3 (face 0 ∘ u) Y')
    (res4 (face 0 ∘ u) V) (res4 (face 0 ∘ u) W) =
    diff3 (res3 (g ∘ u) x) (res3 (g ∘ u) y)
    (res4 (g ∘ u) v) (res4 (g ∘ u) w) ∧
    diff3 (res3 (face 1 ∘ u) X') (res3 (face 1 ∘ u) Y')
      (res4 (face 1 ∘ u) V) (res4 (face 1 ∘ u) W) = 0
  rw [h0,h1,y0,y1,v0,v1,w0,w1]
  refine ⟨rfl,?_⟩
  funext x0 x1 x2 x3 x4
  simp [diff3,cup31]

end ReLU53Work.ModTwo

/- Pass to the equator using the difference of two cap primitives. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
structure Sections (g : X → Y) (s : Set X) (t : Set Y) (r : X → ℝ) (p : Y → ℝ) : Prop where
  cg : Continuous g
  u : Cut s r
  v : Cut t p
  lo : Collapses (lower s r) (lower s r)
  hi : Collapses (upper s r) (upper s r)
  vl : Collapses (lower t p) (lower t p)
  vu : Collapses (upper t p) (upper t p)
  gl : MapsTo g (lower s r) (lower t p)
  gu : MapsTo g (upper s r) (upper t p)

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma glue3 {s : Set X} {r : X → ℝ} (h : Cut s r) {a : Co3 X} {b c : Co2 X}
    (bl : Prim3 (lower s r) a b) (cr : Prim3 (upper s r) a c)
    (k : ∃ v, Prim2 (belt s r) (b+c) v) : ∃ v, Prim3 s a v := by
  classical
  have hb := eq3_from bl
  have hc := eq3_from cr
  obtain ⟨v,hv⟩ := k
  have ev := eq2_from hv
  let q : Co2 X := c + d1 v
  have dq : d2 q = d2 c := by
    funext x0 x1 x2 x3
    have he : d2 (d1 v) x0 x1 x2 x3 = 0 := by rw [dd3]; rfl
    simp only [d2,q,Pi.add_apply] at he ⊢
    grind only
  let l : Co2 X := fun x0 x1 x2 => if r x0 ≤ 0 then b x0 x1 x2 else q x0 x1 x2
  refine ⟨l,eq3_to ?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    simpa only [d2,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0 x1 x2, x0 ∈ w → x1 ∈ w → x2 ∈ w → l x0 x1 x2 = b x0 x1 x2 := by
      intro x0 x1 x2 h0 h1 h2
      have e := ew x0 x1 x2 h0 h1 h2
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    simp only [d2,hl x0 x1 x2 h0.2 h1.2 h2.2,hl x0 x1 x3 h0.2 h1.2 h3.2,hl x0 x2 x3 h0.2 h2.2 h3.2,hl x1 x2 x3 h1.2 h2.2 h3.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have e := eu x0 x1 x2 x3 (h0.1) (h1.1) (h2.1) (h3.1)
    rw [← dq] at e
    simpa only [d2,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma glue4 {s : Set X} {r : X → ℝ} (h : Cut s r) {a : Co4 X} {b c : Co3 X}
    (bl : Prim4 (lower s r) a b) (cr : Prim4 (upper s r) a c)
    (k : ∃ v, Prim3 (belt s r) (b+c) v) : ∃ v, Prim4 s a v := by
  classical
  have hb := eq4_from bl
  have hc := eq4_from cr
  obtain ⟨v,hv⟩ := k
  have ev := eq3_from hv
  let q : Co3 X := c + d2 v
  have dq : d3 q = d3 c := by
    funext x0 x1 x2 x3 x4
    have he : d3 (d2 v) x0 x1 x2 x3 x4 = 0 := by rw [dd4]; rfl
    simp only [d3,q,Pi.add_apply] at he ⊢
    grind only
  let l : Co3 X := fun x0 x1 x2 x3 => if r x0 ≤ 0 then b x0 x1 x2 x3 else q x0 x1 x2 x3
  refine ⟨l,eq4_to ?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    have e := eu x0 x1 x2 x3 x4 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1)
    simpa only [d3,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0 x1 x2 x3, x0 ∈ w → x1 ∈ w → x2 ∈ w → x3 ∈ w → l x0 x1 x2 x3 = b x0 x1 x2 x3 := by
      intro x0 x1 x2 x3 h0 h1 h2 h3
      have e := ew x0 x1 x2 x3 h0 h1 h2 h3
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    have e := eu x0 x1 x2 x3 x4 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1)
    simp only [d3,hl x0 x1 x2 x3 h0.2 h1.2 h2.2 h3.2,hl x0 x1 x2 x4 h0.2 h1.2 h2.2 h4.2,hl x0 x1 x3 x4 h0.2 h1.2 h3.2 h4.2,hl x0 x2 x3 x4 h0.2 h2.2 h3.2 h4.2,hl x1 x2 x3 x4 h1.2 h2.2 h3.2 h4.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 x2 x3 x4 h0 h1 h2 h3 h4
    have e := eu x0 x1 x2 x3 x4 (h0.1) (h1.1) (h2.1) (h3.1) (h4.1)
    rw [← dq] at e
    simpa only [d3,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma lower2 {s t r : Set X} (hs : s ⊆ t) (hr : s ⊆ r)
    {a : Co3 X} {b : Co4 X} {x y : Co2 X} {v w : Co3 X}
    (hx : Prim3 t a x) (hy : Prim3 r a y)
    (hv : Prim4 t (shift2 x b) v) (hw : Prim4 r (shift2 y b) w) :
    Clo2 s (x+y) ∧ Square2 s (x+y) (diff2 x y v w) := by
  unfold Prim3 at hx hy
  unfold Prim4 at hv hw
  have k := ((hx.both hv).weaken hs).both ((hy.both hw).weaken hr)
  constructor
  · apply k.imp
    intro u h
    exact (diff2_alg (x := res2 u x) (y := res2 u y)
      (v := res3 u v) (w := res3 u w) (b := res4 u b)
      h.1.1 h.2.1 h.1.2 h.2.2).1
  · apply k.imp
    intro u h
    exact (diff2_alg (x := res2 u x) (y := res2 u y)
      (v := res3 u v) (w := res3 u w) (b := res4 u b)
      h.1.1 h.2.1 h.1.2 h.2.2).2

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma descend3 {g : X → Y} {s : Set X} {t : Set Y} {r : X → ℝ} {p : Y → ℝ}
    (h : Sections g s t r p) (prev : Test2 g (belt s r) (belt t p)) : Test3 g s t := by
  intro a b A B ha hA hb hB ja jb
  obtain ⟨x,x',hx,hx',jx⟩ := onPair3 g h.cg h.u.lo h.v.lo
    h.u.neg h.lo h.v.neg h.gl ha hA ja
  obtain ⟨y,y',hy,hy',jy⟩ := onPair3 g h.cg h.u.hi h.v.hi
    h.u.pos h.hi h.v.pos h.gu ha hA ja
  have l : lower s r ⊆ s := fun _ z => z.1
  have u : upper s r ⊆ s := fun _ z => z.1
  have tl : tube (lower s r) ⊆ tube s := fun _ z => ⟨z.1,z.2.1⟩
  have tu : tube (upper s r) ⊆ tube s := fun _ z => ⟨z.1,z.2.1⟩
  unfold Square3 at hb hB
  unfold Joint4 at jb
  obtain ⟨v,v',hv,hv',jv⟩ := onPair4 g h.cg h.u.lo h.v.lo h.lo h.lo h.vl h.gl
    (shift2_closed (b := b) (hb.weaken (show lower t p ⊆ t from fun _ z => z.1)) hx)
    (shift2_closed (b := B) (hB.weaken tl) hx') (shift2_joint jx (jb.weaken l))
  obtain ⟨w,w',hw,hw',jw⟩ := onPair4 g h.cg h.u.hi h.v.hi h.hi h.hi h.vu h.gu
    (shift2_closed (b := b) (hb.weaken (show upper t p ⊆ t from fun _ z => z.1)) hy)
    (shift2_closed (b := B) (hB.weaken tu) hy') (shift2_joint jy (jb.weaken u))
  have l' : belt s r ⊆ lower s r := fun _ z => ⟨z.1,le_of_eq z.2⟩
  have u' : belt s r ⊆ upper s r := fun _ z => ⟨z.1,ge_of_eq z.2⟩
  obtain ⟨da,db⟩ := lower2 (s := belt t p) (t := lower t p) (r := upper t p)
    (fun _ z => ⟨z.1,le_of_eq z.2⟩) (fun _ z => ⟨z.1,ge_of_eq z.2⟩) hx hy hv hw
  obtain ⟨dA,dB⟩ := lower2 (s := tube (belt s r)) (t := tube (lower s r)) (r := tube (upper s r))
    (fun _ z => ⟨z.1,l' z.2⟩) (fun _ z => ⟨z.1,u' z.2⟩) hx' hy' hv' hw'
  unfold Joint2 at jx jy
  unfold Joint3 at jv jw
  apply glue3 h.v hx hy
  exact prev _ _ _ _ da dA db dB
    (conj2 (BySet.weaken jx l') (BySet.weaken jy u'))
    (diff2_joint (BySet.weaken jx l') (BySet.weaken jy u')
      (BySet.weaken jv l') (BySet.weaken jw u'))


set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma lower3 {s t r : Set X} (hs : s ⊆ t) (hr : s ⊆ r)
    {a : Co4 X} {b : Co5 X} {x y : Co3 X} {v w : Co4 X}
    (hx : Prim4 t a x) (hy : Prim4 r a y)
    (hv : Prim5 t (shift3 x b) v) (hw : Prim5 r (shift3 y b) w) :
    Clo3 s (x+y) ∧ Square3 s (x+y) (diff3 x y v w) := by
  unfold Prim4 at hx hy
  unfold Prim5 at hv hw
  have k := ((hx.both hv).weaken hs).both ((hy.both hw).weaken hr)
  constructor
  · apply k.imp
    intro u h
    exact (diff3_alg (x := res3 u x) (y := res3 u y)
      (v := res4 u v) (w := res4 u w) (b := res5 u b)
      h.1.1 h.2.1 h.1.2 h.2.2).1
  · apply k.imp
    intro u h
    exact (diff3_alg (x := res3 u x) (y := res3 u y)
      (v := res4 u v) (w := res4 u w) (b := res5 u b)
      h.1.1 h.2.1 h.1.2 h.2.2).2

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma descend4 {g : X → Y} {s : Set X} {t : Set Y} {r : X → ℝ} {p : Y → ℝ}
    (h : Sections g s t r p) (prev : Test3 g (belt s r) (belt t p)) : Test4 g s t := by
  intro a b A B ha hA hb hB ja jb
  obtain ⟨x,x',hx,hx',jx⟩ := onPair4 g h.cg h.u.lo h.v.lo
    h.u.neg h.lo h.v.neg h.gl ha hA ja
  obtain ⟨y,y',hy,hy',jy⟩ := onPair4 g h.cg h.u.hi h.v.hi
    h.u.pos h.hi h.v.pos h.gu ha hA ja
  have l : lower s r ⊆ s := fun _ z => z.1
  have u : upper s r ⊆ s := fun _ z => z.1
  have tl : tube (lower s r) ⊆ tube s := fun _ z => ⟨z.1,z.2.1⟩
  have tu : tube (upper s r) ⊆ tube s := fun _ z => ⟨z.1,z.2.1⟩
  unfold Square4 at hb hB
  unfold Joint5 at jb
  obtain ⟨v,v',hv,hv',jv⟩ := onPair5 g h.cg h.u.lo h.v.lo h.lo h.lo h.vl h.gl
    (shift3_closed (b := b) (hb.weaken (show lower t p ⊆ t from fun _ z => z.1)) hx)
    (shift3_closed (b := B) (hB.weaken tl) hx') (shift3_joint jx (jb.weaken l))
  obtain ⟨w,w',hw,hw',jw⟩ := onPair5 g h.cg h.u.hi h.v.hi h.hi h.hi h.vu h.gu
    (shift3_closed (b := b) (hb.weaken (show upper t p ⊆ t from fun _ z => z.1)) hy)
    (shift3_closed (b := B) (hB.weaken tu) hy') (shift3_joint jy (jb.weaken u))
  have l' : belt s r ⊆ lower s r := fun _ z => ⟨z.1,le_of_eq z.2⟩
  have u' : belt s r ⊆ upper s r := fun _ z => ⟨z.1,ge_of_eq z.2⟩
  obtain ⟨da,db⟩ := lower3 (s := belt t p) (t := lower t p) (r := upper t p)
    (fun _ z => ⟨z.1,le_of_eq z.2⟩) (fun _ z => ⟨z.1,ge_of_eq z.2⟩) hx hy hv hw
  obtain ⟨dA,dB⟩ := lower3 (s := tube (belt s r)) (t := tube (lower s r)) (r := tube (upper s r))
    (fun _ z => ⟨z.1,l' z.2⟩) (fun _ z => ⟨z.1,u' z.2⟩) hx' hy' hv' hw'
  unfold Joint3 at jx jy
  unfold Joint4 at jv jw
  apply glue4 h.v hx hy
  exact prev _ _ _ _ da dA db dB
    (conj3 (BySet.weaken jx l') (BySet.weaken jy u'))
    (diff3_joint (BySet.weaken jx l') (BySet.weaken jy u')
      (BySet.weaken jv l') (BySet.weaken jw u'))

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Round {X : Type} [TopologicalSpace X] (s : Set X) (r : X → ℝ) : Prop where
  cut : Cut s r
  lo : Collapses (lower s r) (lower s r)
  hi : Collapses (upper s r) (upper s r)

lemma toward_self (s : Submodule ℝ E) (p : U E) (hp : p ∈ slice s)
    (l : E →L[ℝ] ℝ) (hl : 0 < l p.val) :
    let a := upper (slice s) (fun x => l x.val)
    Collapses a a := by
  intro a
  have pos (t : I) (x : U E) (hx : x ∈ a) : 0 ≤ l (stretch p (t,x)) := by
    simp only [stretch,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hx.2)
      (mul_nonneg t.property.1 hl.le)
  have hn (t : I) (x : U E) (hx : x ∈ a) : stretch p (t,x) ≠ 0 := by
    rcases t.property.1.eq_or_lt with ht|ht
    · simp [stretch,← ht,point_ne]
    intro e
    have h := congrArg l e
    simp only [stretch,map_add,map_smul,smul_eq_mul,map_zero] at h
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) hx.2) (mul_pos ht hl)).ne' h
  refine ⟨pullPole p,p,⟨hp,hl.le⟩,pole0 p,pole1 p,?_,fun i x hx => pole_cont _ _ (hn i x hx)⟩
  intro i x hx
  rw [pullPole,dif_neg (hn _ _ hx)]
  refine ⟨s.smul_mem _ (s.add_mem (s.smul_mem _ hx.1) (s.smul_mem _ hp)),?_⟩
  change 0 ≤ l (‖stretch p (i,x)‖⁻¹ • stretch p (i,x))
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (pos i x hx)

variable [FiniteDimensional ℝ E]

lemma makeRound (s : Submodule ℝ E) (l : E →L[ℝ] ℝ) (v : E) (hv : v ∈ s)
    (hl : 0 < l v) : Round (slice s) (fun x => l x.val) := by
  have hn : v ≠ 0 := fun e => hl.ne' (by rw [e,map_zero])
  let p := unitize v hn
  let q := unitize (-v) (neg_ne_zero.mpr hn)
  have hp : p ∈ slice s := s.smul_mem _ hv
  have hq : q ∈ slice s := s.smul_mem _ (s.neg_mem hv)
  have ep : 0 < l p.val := by
    simp only [p,unitize,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hl
  have eq : 0 < (-l) q.val := by
    simp only [q,unitize,neg_apply,map_smul,map_neg,smul_eq_mul,
      neg_neg,norm_neg]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hl
  refine ⟨⟨(s.closed_of_finiteDimensional.preimage continuous_subtype_val).isCompact,
    l.continuous.comp continuous_subtype_val,?_,?_⟩,?_,toward_self s p hp l ep⟩
  · exact toward s q hq (-l) eq _ (fun _ h => h.1) (fun _ h => neg_nonneg.mpr h.2)
  · exact toward s p hp l ep _ (fun _ h => h.1) (fun _ h => h.2)
  · have e : lower (slice s) (fun x => l x.val) = upper (slice s) (fun x => (-l) x.val) := by
      ext x
      simp [lower,upper]
    rw [e]
    exact toward_self s q hq (-l) eq

lemma round_top (l : E →L[ℝ] ℝ) (v : E) (hl : 0 < l v) :
    Round (univ : Set (U E)) (fun x => l x.val) := by
  have h : (Set.univ : Set (U E)) = slice (⊤ : Submodule ℝ E) := by ext x; simp [slice]
  rw [h]
  exact makeRound ⊤ l v (Submodule.mem_top) hl

lemma round_belt (l m : E →L[ℝ] ℝ) (v : E) (hv : l v = 0) (hm : 0 < m v) :
    Round (belt univ (fun x : U E => l x.val)) (fun x => m x.val) := by
  have h : belt univ (fun x : U E => l x.val) = slice (LinearMap.ker l.toLinearMap) := by
    ext x
    simp [belt,slice]
  rw [h]
  exact makeRound _ m v hv hm

end
end ReLU53Work.ModTwo

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
abbrev S3 := U ℍ
def incl3 (x : S3) : H := ⟨x.val,point_ne x⟩
def norm3 (x : H) : S3 := unitize x.val x.property
lemma inc3c : Continuous incl3 := continuous_subtype_val.subtype_mk _
lemma norm3c : Continuous norm3 := by
  have h : Continuous (fun x : H => x.val) := continuous_subtype_val
  exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul h).subtype_mk _

def f₃ : Shell → S3 := norm3 ∘ firstMap
lemma cf₃ : Continuous f₃ := norm3c.comp first_cont

def reL : ℍ →L[ℝ] ℝ :=
  ⟨⟨⟨fun q => q.re,fun _ _ => rfl⟩,fun _ _ => rfl⟩,Quaternion.continuous_re⟩

def capZ : (X × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ
def baseZ : (X × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 4).comp
    (ContinuousLinearMap.fst ℝ X ℝ)
def capB : (Y × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Y (ℝ × ℝ))
def baseB : (Y × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Y (ℝ × ℝ))

def z₁ (x : Equator) := capZ x.val
def z₂ (x : Equator) := baseZ x.val
def y₁ (x : Shell) := capB x.val
def y₂ (x : Shell) := baseB x.val
def h₁ (x : S3) := reL x.val

lemma axes {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {s : Set A} {t : Set B}
    {g : A → B} {r : A → ℝ} {p : B → ℝ} (h : Round s r) (k : Round t p)
    (cg : Continuous g) (hgt : MapsTo g s t)
    (e : ∀ x, ∃ u : ℝ, 0 ≤ u ∧ p (g x) = u * r x) :
    Sections g s t r p := by
  refine ⟨cg,h.cut,k.cut,h.lo,h.hi,k.lo,k.hi,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,he⟩ := e x
    exact ⟨hgt hx.1,he.trans_le (mul_nonpos_of_nonneg_of_nonpos hu hx.2)⟩
  · intro x hx
    obtain ⟨u,hu,he⟩ := e x
    exact ⟨hgt hx.1,(mul_nonneg hu (show 0 ≤ r x from hx.2)).trans_eq he.symm⟩

lemma y_round : Round univ y₁ := round_top capB (0,0,1) (show (0:ℝ) < 1 from zero_lt_one)
lemma z_round : Round univ z₁ := round_top capZ (0,1) (show (0:ℝ) < 1 from zero_lt_one)
lemma h_round : Round univ h₁ := round_top reL 1 (show (0:ℝ) < 1 from zero_lt_one)

lemma sliceF : Sections f₃ univ univ y₁ h₁ := by
  refine axes y_round h_round cf₃ (fun _ _ => mem_univ _) ?_
  intro x
  exact ⟨‖(firstMap x).val‖⁻¹,inv_nonneg.mpr (norm_nonneg _),rfl⟩

lemma g_cap (x : Equator) : y₁ (secondMap x) = ‖(g x).val‖⁻¹ * z₁ x := rfl

lemma sliceG : Sections secondMap univ univ z₁ y₁ :=
  axes z_round y_round second_cont (fun _ _ => mem_univ _)
    (fun x => ⟨_,inv_nonneg.mpr (norm_nonneg _),g_cap x⟩)

lemma sliceG' : Sections secondMap (belt univ z₁) (belt univ y₁) z₂ y₂ := by
  have r : Round (belt univ z₁) z₂ :=
    round_belt capZ baseZ (fun _ => 1,0) rfl (show (0:ℝ) < 1 from zero_lt_one)
  have p : Round (belt univ y₁) y₂ :=
    round_belt capB baseB (0,1,0) rfl (show (0:ℝ) < 1 from zero_lt_one)
  apply axes r p second_cont
  · intro x hx
    exact ⟨mem_univ _,(g_cap x).trans (by rw [show z₁ x = 0 from hx.2,mul_zero])⟩
  · intro x
    exact ⟨‖(g x).val‖⁻¹,inv_nonneg.mpr (norm_nonneg _),rfl⟩

def BaseF := Test2 f₃ (belt univ y₁) (belt univ h₁)
def BaseG := Test2 secondMap (belt (belt univ z₁) z₂) (belt (belt univ y₁) y₂)

theorem recover_g (hg : BaseG) : Primary secondMap := by
  have t := descend4 sliceG (descend3 sliceG' hg)
  intro a b A B ha hA hb hB ja jb
  have e : tube (Set.univ : Set Equator) = univ := Set.univ_prod_univ
  obtain ⟨v,hv⟩ := t a b A B ((bySet_all _).mpr ha)
    (by rw [e]; exact (bySet_all _).mpr hA)
    ((bySet_all _).mpr hb) (by rw [e]; exact (bySet_all _).mpr hB)
    ((bySet_all _).mpr ja) ((bySet_all _).mpr jb)
  exact ⟨v,(bySet_all _).mp hv⟩

end HopfPair
end ReLU53Work
end

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
def EssentialColor : Prop :=
  ¬ ∃ x : Co2 S3, Anti3 (res3 incl3 (paint3 orient)) x

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
lemma recover_f (he : EssentialColor) (hf : BaseF) : Detect (incl3 ∘ f₃) := by
  intro D x hx hex
  obtain ⟨v,hv⟩ := hex
  have T := descend3 sliceF hf
  let a := res3 incl3 (paint3 orient)
  let b := res4 incl3 (paint4 D.b)
  let X' : Co2 (Cyl Shell) := fun i j k => if i.1 = 0 then x i.2 j.2 k.2 else 0
  let V : Co3 (Cyl Shell) := fun i j k l => if i.1 = 0 then v i.2 j.2 k.2 l.2 else 0
  let A := d2 X'
  let B := shift2 X' (d3 V)
  have h := (painted D).pull incl3 inc3c
  unfold ClosedOn at h
  have hb : Square3 univ a b := (bySet_all _).mpr (h.imp (fun _ hh => hh.2.1))
  have ha : Clo3 univ a := (bySet_all _).mpr (h.imp (fun _ hh => hh.1))
  have hA : Clo3 (tube univ) A := by
    intro p _
    exact ⟨univ,Filter.univ_mem,fun u _ => dd4 (res2 u X')⟩
  have hB : Square3 (tube univ) A B := by
    intro p _
    refine ⟨univ,Filter.univ_mem,fun u _ => ?_⟩
    change d4 (d3 (res3 u V) + tr22 (res2 u X') (d2 (res2 u X'))) = sq32 (d2 (res2 u X'))
    rw [d4sum,dd5,zero_add,trans22]
  have x0 (u : ℕ → Shell) : res2 (face 0 ∘ u) X' = res2 u x := by
    funext i j k
    simp [X',res2,face]
  have x1 (u : ℕ → Shell) : res2 (face 1 ∘ u) X' = 0 := by
    funext i j k
    simp [X',res2,face]
  have v0 (u : ℕ → Shell) : res3 (face 0 ∘ u) V = res3 u v := by
    funext i j k l
    simp [V,res3,face]
  have v1 (u : ℕ → Shell) : res3 (face 1 ∘ u) V = 0 := by
    funext i j k l
    simp [V,res3,face]
  have ja : Joint3 f₃ univ a A := by
    unfold Anti3 at hx
    apply ((bySet_all _).mpr hx).imp
    intro u h
    change d2 (res2 (face 0 ∘ u) X') = res3 (f₃ ∘ u) a ∧ d2 (res2 (face 1 ∘ u) X') = 0
    rw [x0,x1]
    refine ⟨h,?_⟩
    funext i j k l
    simp [d2]
  have jb : Joint4 f₃ univ b B := by
    apply ((bySet_all _).mpr hv).imp
    intro u h
    change shift2 (res2 (face 0 ∘ u) X') (d3 (res3 (face 0 ∘ u) V)) =
      res4 (f₃ ∘ u) b ∧ shift2 (res2 (face 1 ∘ u) X') (d3 (res3 (face 1 ∘ u) V)) = 0
    rw [x0,x1,v0,v1]
    change d3 (res3 u v) = res4 (f₃ ∘ u) b + tr22 (res2 u x) (d2 (res2 u x)) at h
    constructor
    · rw [shift2,h]
      funext i j k l m
      simp only [Pi.add_apply,add_assoc,twice,add_zero]
    · funext i j k l m
      simp [shift2,tr22,d3,d2]
  obtain ⟨w,hw⟩ := T a b A B ha hA hb hB ja jb
  exact he ⟨w,(bySet_all _).mp hw⟩

lemma single_of_base (he : EssentialColor) (hf : BaseF) (hg : BaseG) :
    SingleObstruction := by
  intro h
  obtain ⟨w,cw,e,p,hp⟩ := deformation_of_contracts h
  let L := incl3 ∘ norm3
  have cL : Continuous L := inc3c.comp norm3c
  exact nonextension _ _ (inc3c.comp cf₃) second_cont base_exact source_exact
    (recover_f he hf) (recover_g hg) (L ∘ w) (cL.comp cw)
    (congrArg (fun k => L ∘ k) e) (L p) (fun z => congrArg L (hp z))

end HopfPair
end ReLU53Work
end

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma rise1 {s : Set X} {r : X → ℝ} (h : Round s r)
    {a : Co1 X} {b x : Co0 X} (eq : Prim1 s a x)
    (neg : BySet (lower s r) (fun u => res1 u a = 0))
    (pos : Prim1 (upper s r) a b) :
    ∃ c : F, Along (belt s r) (fun v => ∀ x ∈ v, b x = c) := by
  unfold Prim1 at eq pos
  have left : Along (lower s r) (fun v => onZero1 v (d0 x)) := by
    have e := eq.weaken (show lower s r ⊆ s from fun _ z => z.1)
    have h' := (e.both neg).imp (fun u hu => hu.1.trans hu.2)
    intro p hp
    obtain ⟨v,hv,ev⟩ := h' p hp
    refine ⟨v,hv,fun i j hi hj => ?_⟩
    let u : ℕ → X := fun n => if n = 0 then i else j
    have he := ev u (by intro n; unfold u; split <;> assumption)
    exact congrArg (fun w : Co1 ℕ => w 0 1) he
  have right : Along (upper s r) (fun v => onZero1 v (d0 (x+b))) := by
    have e := eq.weaken (show upper s r ⊆ s from fun _ z => z.1)
    have h' : BySet (upper s r) (fun u => d0 (res0 u (x+b)) = 0) := by
      apply (e.both pos).imp
      intro u hu
      change d0 (res0 u x + res0 u b) = 0
      have ed : d0 (res0 u x + res0 u b) = d0 (res0 u x) + d0 (res0 u b) := by
        funext x0 x1
        simp only [d0,Pi.add_apply]
        ac_rfl
      rw [ed,hu.1,hu.2]
      funext x0 x1
      exact twice _
    intro p hp
    obtain ⟨v,hv,ev⟩ := h' p hp
    refine ⟨v,hv,fun i j hi hj => ?_⟩
    let u : ℕ → X := fun n => if n = 0 then i else j
    have he := ev u (by intro n; unfold u; split <;> assumption)
    exact congrArg (fun w : Co1 ℕ => w 0 1) he
  obtain ⟨v,hv⟩ := on_cap0 h.cut.lo h.lo _ left
  obtain ⟨w,hw⟩ := on_cap0 h.cut.hi h.hi _ right
  refine ⟨v+w,?_⟩
  rintro p ⟨hp,ep⟩
  obtain ⟨l,hl,el⟩ := hv p ⟨hp,le_of_eq ep⟩
  obtain ⟨t,ht,et⟩ := hw p ⟨hp,ge_of_eq ep⟩
  refine ⟨l ∩ t,Filter.inter_mem hl ht,?_⟩
  intro z hz
  have e := el z hz.1
  have f := et z hz.2
  change x z + b z = w at f
  grind only

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma rise2 {s : Set X} {r : X → ℝ} (h : Round s r)
    {a : Co2 X} {b x : Co1 X} (eq : Prim2 s a x)
    (neg : BySet (lower s r) (fun u => res2 u a = 0))
    (pos : Prim2 (upper s r) a b) :
    ∃ v, Prim1 (belt s r) b v := by
  unfold Prim2 at eq pos
  have left : Clo1 (lower s r) x := by
    have e := eq.weaken (show lower s r ⊆ s from fun _ z => z.1)
    have h' := (e.both neg).imp (fun u hu => hu.1.trans hu.2)
    exact h'
  have right : Clo1 (upper s r) (x+b) := by
    have e := eq.weaken (show upper s r ⊆ s from fun _ z => z.1)
    have h' : BySet (upper s r) (fun u => d1 (res1 u (x+b)) = 0) := by
      apply (e.both pos).imp
      intro u hu
      change d1 (res1 u x + res1 u b) = 0
      have ed : d1 (res1 u x + res1 u b) = d1 (res1 u x) + d1 (res1 u b) := by
        funext x0 x1 x2
        simp only [d1,Pi.add_apply]
        ac_rfl
      rw [ed,hu.1,hu.2]
      funext x0 x1 x2
      exact twice _
    exact h'
  obtain ⟨v,hv⟩ := cap1 h.cut.lo h.lo left
  obtain ⟨w,hw⟩ := cap1 h.cut.hi h.hi right
  refine ⟨v+w,?_⟩
  rintro p ⟨hp,ep⟩
  obtain ⟨l,hl,el⟩ := hv p ⟨hp,le_of_eq ep⟩
  obtain ⟨t,ht,et⟩ := hw p ⟨hp,ge_of_eq ep⟩
  refine ⟨l ∩ t,Filter.inter_mem hl ht,?_⟩
  intro u hu
  have e := el u (fun n => (hu n).1)
  have f := et u (fun n => (hu n).2)
  have ed : d0 (res0 u (v+w)) = d0 (res0 u v) + d0 (res0 u w) := by
    funext x0 x1
    simp only [d0,res0,Pi.add_apply]
    ac_rfl
  rw [ed,e,f]
  funext x0 x1
  simp only [res1,Pi.add_apply,← add_assoc,twice,zero_add]

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma rise3 {s : Set X} {r : X → ℝ} (h : Round s r)
    {a : Co3 X} {b x : Co2 X} (eq : Prim3 s a x)
    (neg : BySet (lower s r) (fun u => res3 u a = 0))
    (pos : Prim3 (upper s r) a b) :
    ∃ v, Prim2 (belt s r) b v := by
  unfold Prim3 at eq pos
  have left : Clo2 (lower s r) x := by
    have e := eq.weaken (show lower s r ⊆ s from fun _ z => z.1)
    have h' := (e.both neg).imp (fun u hu => hu.1.trans hu.2)
    exact h'
  have right : Clo2 (upper s r) (x+b) := by
    have e := eq.weaken (show upper s r ⊆ s from fun _ z => z.1)
    have h' : BySet (upper s r) (fun u => d2 (res2 u (x+b)) = 0) := by
      apply (e.both pos).imp
      intro u hu
      change d2 (res2 u x + res2 u b) = 0
      have ed : d2 (res2 u x + res2 u b) = d2 (res2 u x) + d2 (res2 u b) := by
        funext x0 x1 x2 x3
        simp only [d2,Pi.add_apply]
        ac_rfl
      rw [ed,hu.1,hu.2]
      funext x0 x1 x2 x3
      exact twice _
    exact h'
  obtain ⟨v,hv⟩ := cap2 h.cut.lo h.lo left
  obtain ⟨w,hw⟩ := cap2 h.cut.hi h.hi right
  refine ⟨v+w,?_⟩
  rintro p ⟨hp,ep⟩
  obtain ⟨l,hl,el⟩ := hv p ⟨hp,le_of_eq ep⟩
  obtain ⟨t,ht,et⟩ := hw p ⟨hp,ge_of_eq ep⟩
  refine ⟨l ∩ t,Filter.inter_mem hl ht,?_⟩
  intro u hu
  have e := el u (fun n => (hu n).1)
  have f := et u (fun n => (hu n).2)
  have ed : d1 (res1 u (v+w)) = d1 (res1 u v) + d1 (res1 u w) := by
    funext x0 x1 x2
    simp only [d1,res1,Pi.add_apply]
    ac_rfl
  rw [ed,e,f]
  funext x0 x1 x2
  simp only [res2,Pi.add_apply,← add_assoc,twice,zero_add]

end ReLU53Work.ModTwo

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
def k₀ : ℍ →L[ℝ] ℝ := reL
def k₁ : ℍ →L[ℝ] ℝ :=
  ⟨⟨⟨fun q => q.imI,fun _ _ => rfl⟩,fun _ _ => rfl⟩,Quaternion.continuous_imI⟩
def k₂ : ℍ →L[ℝ] ℝ :=
  ⟨⟨⟨fun q => q.imJ,fun _ _ => rfl⟩,fun _ _ => rfl⟩,Quaternion.continuous_imJ⟩
def k₃ : ℍ →L[ℝ] ℝ :=
  ⟨⟨⟨fun q => q.imK,fun _ _ => rfl⟩,fun _ _ => rfl⟩,Quaternion.continuous_imK⟩

def atC (i : Color) (x : S3) := coord (incl3 x) i
def T3 : Set S3 := univ
def T2 := belt T3 (atC 3)
def T1 := belt T2 (atC 2)
def T0 := belt T1 (atC 1)

lemma color3 : Round T3 (atC 3) := round_top k₃ (⟨0,0,0,1⟩ : ℍ) (show (0:ℝ) < 1 from zero_lt_one)
lemma color2 : Round T2 (atC 2) := round_belt k₃ k₂ (⟨0,0,1,0⟩ : ℍ) rfl
  (show (0:ℝ) < 1 from zero_lt_one)
lemma color1 : Round T1 (atC 1) := by
  have h : T1 = slice (LinearMap.ker k₃.toLinearMap ⊓ LinearMap.ker k₂.toLinearMap) := by
    ext x
    change ((x ∈ (univ : Set S3) ∧ k₃ x.val = 0) ∧ k₂ x.val = 0) ↔
      (k₃ x.val = 0 ∧ k₂ x.val = 0)
    simp
  rw [h]
  exact makeRound _ k₁ (⟨0,1,0,0⟩ : ℍ) ⟨rfl,rfl⟩ (show (0:ℝ) < 1 from zero_lt_one)

def tag (x : S3) := pick (incl3 x)
def lit (x : S3) := bright (incl3 x)

lemma fixed_sign (x : S3) : ∃ v ∈ 𝓝 x, ∀ y ∈ v,
    (lit y → 0 < atC (tag y) x) ∧ (¬ lit y → atC (tag y) x < 0) := by
  have c (j : Color) : Continuous (atC j) := (coord_cont j).comp inc3c
  obtain ⟨i,hi⟩ := some_coord (incl3 x)
  have hp : 0 < |atC i x| := abs_pos.mpr hi
  have h : ∀ᶠ y in 𝓝 x, ∀ j, tag y = j →
      (lit y → 0 < atC j x) ∧ (¬ lit y → atC j x < 0) := by
    rw [Filter.eventually_all]
    intro j
    rcases lt_trichotomy 0 (atC j x) with hj|hj|hj
    · filter_upwards [(isOpen_lt continuous_const (c j)).mem_nhds hj] with y hy ht
      have h' : lit y := by
        change 0 < atC (tag y) y
        rw [ht]
        exact hy
      exact ⟨fun _ => hj,fun hn => (hn h').elim⟩
    · have hh : |atC j x| < |atC i x| := by rwa [← hj,abs_zero]
      filter_upwards [(isOpen_lt (c j).abs (c i).abs).mem_nhds hh] with y hy ht
      have h' : |atC i y| ≤ |atC (tag y) y| := pick_ge _ _
      rw [ht] at h'
      exact False.elim (not_lt.mpr h' hy)
    · filter_upwards [(isOpen_lt (c j) continuous_const).mem_nhds hj] with y hy ht
      have h' : ¬ lit y := by
        change ¬ 0 < atC (tag y) y
        rw [ht]
        exact not_lt.mpr (le_of_lt hy)
      exact ⟨fun he => (h' he).elim,fun _ => hj⟩
  exact ⟨_,h,fun y hy => hy (tag y) rfl⟩
end HopfPair
end ReLU53Work
end

/- The colour cocycle has nonzero restriction to the unit quaternion sphere. -/
noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def ca0 (i : Color) : ModTwo.F := if i = 0 then 1 else 0
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def pa0 (x0 : S3) : ModTwo.F := by
  classical
  exact if lit x0 then ca0 (tag x0) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma sup0 : ∀ (k x0 : Color), k ≤ 0 → x0 ≠ k → ca0 x0 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma off0 (u : ℕ → S3) (k : Color) (hk : k ≤ 0)
    (h : ∀ i, lit (u i) → tag (u i) ≠ k) : res0 u pa0 = 0 := by
  funext x0
  unfold res0 pa0
  split
  · rename_i he
    have k0 := he
    exact sup0 k (tag (u x0)) hk
      (h x0 k0)
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma seen0 (u : ℕ → S3) (h : ∀ i, lit (u i)) :
    res0 u pa0 = res0 (tag ∘ u) ca0 := by
  funext x0
  unfold res0 pa0
  rw [if_pos (h x0)]
  rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def ca1 (i j : Color) : ModTwo.F := if i < 2 ∧ j < 2 ∧ i ≠ j then 1 else 0
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def pa1 (x0 x1 : S3) : ModTwo.F := by
  classical
  exact if lit x0 ∧ lit x1 then ca1 (tag x0) (tag x1) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma sup1 : ∀ (k x0 x1 : Color), k ≤ 1 → x0 ≠ k → x1 ≠ k → ca1 x0 x1 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma off1 (u : ℕ → S3) (k : Color) (hk : k ≤ 1)
    (h : ∀ i, lit (u i) → tag (u i) ≠ k) : res1 u pa1 = 0 := by
  funext x0 x1
  unfold res1 pa1
  split
  · rename_i he
    obtain ⟨k0,k1⟩ := he
    exact sup1 k (tag (u x0)) (tag (u x1)) hk
      (h x0 k0) (h x1 k1)
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma seen1 (u : ℕ → S3) (h : ∀ i, lit (u i)) :
    res1 u pa1 = res1 (tag ∘ u) ca1 := by
  funext x0 x1
  unfold res1 pa1
  rw [if_pos ⟨h x0,h x1⟩]
  rfl

abbrev ca2 := corner
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def pa2 (x0 x1 x2 : S3) : ModTwo.F := by
  classical
  exact if lit x0 ∧ lit x1 ∧ lit x2 then ca2 (tag x0) (tag x1) (tag x2) else 0

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma sup2 : ∀ (k x0 x1 x2 : Color), k ≤ 2 → x0 ≠ k → x1 ≠ k → x2 ≠ k → ca2 x0 x1 x2 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma off2 (u : ℕ → S3) (k : Color) (hk : k ≤ 2)
    (h : ∀ i, lit (u i) → tag (u i) ≠ k) : res2 u pa2 = 0 := by
  funext x0 x1 x2
  unfold res2 pa2
  split
  · rename_i he
    obtain ⟨k0,k1,k2⟩ := he
    exact sup2 k (tag (u x0)) (tag (u x1)) (tag (u x2)) hk
      (h x0 k0) (h x1 k1) (h x2 k2)
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma seen2 (u : ℕ → S3) (h : ∀ i, lit (u i)) :
    res2 u pa2 = res2 (tag ∘ u) ca2 := by
  funext x0 x1 x2
  unfold res2 pa2
  rw [if_pos ⟨h x0,h x1,h x2⟩]
  rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
def pa3 := res3 incl3 (paint3 orient)
abbrev ca3 := orient

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma sup3 : ∀ (k x0 x1 x2 x3 : Color), k ≤ 3 → x0 ≠ k → x1 ≠ k → x2 ≠ k → x3 ≠ k → ca3 x0 x1 x2 x3 = 0 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma off3 (u : ℕ → S3) (k : Color) (hk : k ≤ 3)
    (h : ∀ i, lit (u i) → tag (u i) ≠ k) : res3 u pa3 = 0 := by
  funext x0 x1 x2 x3
  unfold res3 pa3 res3 paint3
  split
  · rename_i he
    obtain ⟨k0,k1,k2,k3⟩ := he
    exact sup3 k (tag (u x0)) (tag (u x1)) (tag (u x2)) (tag (u x3)) hk
      (h x0 k0) (h x1 k1) (h x2 k2) (h x3 k3)
  · rfl

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma seen3 (u : ℕ → S3) (h : ∀ i, lit (u i)) :
    res3 u pa3 = res3 (tag ∘ u) ca3 := by
  funext x0 x1 x2 x3
  unfold res3 pa3 res3 paint3
  rw [if_pos ⟨h x0,h x1,h x2,h x3⟩]
  rfl


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma bd1 : ∀ (x0 x1 : Color), x0 ≤ 1 → x1 ≤ 1 →
    d0 ca0 x0 x1 = ca1 x0 x1 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma axis1 (x : S3) (hx : x ∈ T1) (k : Color) (hk : 1 < k) : atC k x = 0 := by
  fin_cases k <;> first | exact hx.2 | exact hx.1.2 | exact hx.1.1.2 | exact (by contradiction)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma void1 : BySet (lower T1 (atC 1)) (fun u => res1 u pa1 = 0) := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,fun u hu => off1 u 1 le_rfl ?_⟩
  intro i hi h
  exact (not_lt.mpr he) (h ▸ (e _ (hu i)).1 hi)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma pos1 : Prim1 (upper T1 (atC 1)) pa1 pa0 := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,?_⟩
  intro u hu
  by_cases h : ∀ i, lit (u i)
  · have hle (i : ℕ) : tag (u i) ≤ 1 := by
      by_contra! h'
      exact ((e _ (hu i)).1 (h i)).ne' (axis1 x hx _ h')
    rw [seen0 _ h,seen1 _ h]
    funext x0 x1
    exact bd1 _ _ (hle x0) (hle x1)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have en := (e _ (hu i)).2 hi
    have hl : tag (u i) ≤ 0 := by
      have h1 : tag (u i) ≤ 1 := by
        by_contra! h'
        exact en.ne (axis1 x hx _ h')
      have h2 : tag (u i) ≠ 1 := by
        intro hh
        rw [hh] at en
        exact (not_lt.mpr he) en
      exact (show ∀ j : Color, j ≤ 1 → j ≠ 1 → j ≤ 0 from by decide) _ h1 h2
    have h' : ∀ j, lit (u j) → tag (u j) ≠ tag (u i) := by
      intro j hj hh
      have ej := (e _ (hu j)).1 hj
      rw [hh] at ej
      exact (not_lt.mpr ej.le) en
    rw [off0 _ _ hl h',off1 _ _ (hl.trans (by decide)) h']
    funext x0 x1
    simp [d0]


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma bd2 : ∀ (x0 x1 x2 : Color), x0 ≤ 2 → x1 ≤ 2 → x2 ≤ 2 →
    d1 ca1 x0 x1 x2 = ca2 x0 x1 x2 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma axis2 (x : S3) (hx : x ∈ T2) (k : Color) (hk : 2 < k) : atC k x = 0 := by
  fin_cases k <;> first | exact hx.2 | exact hx.1.2 | exact hx.1.1.2 | exact (by contradiction)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma void2 : BySet (lower T2 (atC 2)) (fun u => res2 u pa2 = 0) := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,fun u hu => off2 u 2 le_rfl ?_⟩
  intro i hi h
  exact (not_lt.mpr he) (h ▸ (e _ (hu i)).1 hi)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma pos2 : Prim2 (upper T2 (atC 2)) pa2 pa1 := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,?_⟩
  intro u hu
  by_cases h : ∀ i, lit (u i)
  · have hle (i : ℕ) : tag (u i) ≤ 2 := by
      by_contra! h'
      exact ((e _ (hu i)).1 (h i)).ne' (axis2 x hx _ h')
    rw [seen1 _ h,seen2 _ h]
    funext x0 x1 x2
    exact bd2 _ _ _ (hle x0) (hle x1) (hle x2)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have en := (e _ (hu i)).2 hi
    have hl : tag (u i) ≤ 1 := by
      have h1 : tag (u i) ≤ 2 := by
        by_contra! h'
        exact en.ne (axis2 x hx _ h')
      have h2 : tag (u i) ≠ 2 := by
        intro hh
        rw [hh] at en
        exact (not_lt.mpr he) en
      exact (show ∀ j : Color, j ≤ 2 → j ≠ 2 → j ≤ 1 from by decide) _ h1 h2
    have h' : ∀ j, lit (u j) → tag (u j) ≠ tag (u i) := by
      intro j hj hh
      have ej := (e _ (hu j)).1 hj
      rw [hh] at ej
      exact (not_lt.mpr ej.le) en
    rw [off1 _ _ hl h',off2 _ _ (hl.trans (by decide)) h']
    funext x0 x1 x2
    simp [d1]


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma bd3 : ∀ (x0 x1 x2 x3 : Color), x0 ≤ 3 → x1 ≤ 3 → x2 ≤ 3 → x3 ≤ 3 →
    d2 ca2 x0 x1 x2 x3 = ca3 x0 x1 x2 x3 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma axis3 (x : S3) (_hx : x ∈ T3) (k : Color) (hk : 3 < k) : atC k x = 0 := by
  fin_cases k <;> first | exact hx.2 | exact hx.1.2 | exact hx.1.1.2 | exact (by contradiction)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma void3 : BySet (lower T3 (atC 3)) (fun u => res3 u pa3 = 0) := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,fun u hu => off3 u 3 le_rfl ?_⟩
  intro i hi h
  exact (not_lt.mpr he) (h ▸ (e _ (hu i)).1 hi)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma pos3 : Prim3 (upper T3 (atC 3)) pa3 pa2 := by
  rintro x ⟨hx,he⟩
  obtain ⟨v,hv,e⟩ := fixed_sign x
  refine ⟨v,hv,?_⟩
  intro u hu
  by_cases h : ∀ i, lit (u i)
  · have hle (i : ℕ) : tag (u i) ≤ 3 := by
      by_contra! h'
      exact ((e _ (hu i)).1 (h i)).ne' (axis3 x hx _ h')
    rw [seen2 _ h,seen3 _ h]
    funext x0 x1 x2 x3
    exact bd3 _ _ _ _ (hle x0) (hle x1) (hle x2) (hle x3)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have en := (e _ (hu i)).2 hi
    have hl : tag (u i) ≤ 2 := by
      have h1 : tag (u i) ≤ 3 := by
        by_contra! h'
        exact en.ne (axis3 x hx _ h')
      have h2 : tag (u i) ≠ 3 := by
        intro hh
        rw [hh] at en
        exact (not_lt.mpr he) en
      exact (show ∀ j : Color, j ≤ 3 → j ≠ 3 → j ≤ 2 from by decide) _ h1 h2
    have h' : ∀ j, lit (u j) → tag (u j) ≠ tag (u i) := by
      intro j hj hh
      have ej := (e _ (hu j)).1 hj
      rw [hh] at ej
      exact (not_lt.mpr ej.le) en
    rw [off2 _ _ hl h',off3 _ _ (hl.trans (by decide)) h']
    funext x0 x1 x2 x3
    simp [d2]

end HopfPair
end ReLU53Work
end

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
def plusP : S3 := ⟨1,by simp⟩
def minusP : S3 := ⟨-1,by simp⟩

lemma fixed_tag (p : S3) (h : |atC 0 p| = 1) (k : p ∈ T0) : tag p = 0 := by
  have e : |atC 0 p| ≤ |atC (tag p) p| := pick_ge _ _
  rw [h] at e
  by_contra h0
  have hz : atC (tag p) p = 0 := by
    have aux : ∀ i : Color, i ≠ 0 → atC i p = 0 := by
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact k.2
      · exact k.1.2
      · exact k.1.1.2
    exact aux _ h0
  rw [hz,abs_zero] at e
  exact (not_le.mpr zero_lt_one) e

lemma essential_color : EssentialColor := by
  rintro ⟨x,hx⟩
  have h : Prim3 T3 pa3 x := (bySet_all _).mpr hx
  obtain ⟨u,hu⟩ := rise3 color3 h void3 pos3
  obtain ⟨v,hv⟩ := rise2 color2 hu void2 pos2
  obtain ⟨c,hc⟩ := rise1 color1 hv void1 pos1
  have pp : plusP ∈ T0 := ⟨⟨⟨mem_univ _,rfl⟩,rfl⟩,rfl⟩
  have mm : minusP ∈ T0 := by
    refine ⟨⟨⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · change (-1 : ℍ).imK = 0
      simp
    · change (-1 : ℍ).imJ = 0
      simp
    · change (-1 : ℍ).imI = 0
      simp
  have p0 := fixed_tag plusP (show |(1:ℝ)| = 1 from abs_one) pp
  have m0 := fixed_tag minusP (show |(-1:ℝ)| = 1 by simp) mm
  have hp : lit plusP := by
    change 0 < atC (tag plusP) plusP
    rw [p0]
    exact zero_lt_one
  have hm : ¬ lit minusP := by
    change ¬ 0 < atC (tag minusP) minusP
    rw [m0]
    exact not_lt.mpr (neg_nonpos.mpr zero_le_one)
  obtain ⟨l,hl,el⟩ := hc _ pp
  obtain ⟨r,hr,er⟩ := hc _ mm
  have eq := (el _ (mem_of_mem_nhds hl)).trans (er _ (mem_of_mem_nhds hr)).symm
  simp [pa0,hp,hm,p0,ca0] at eq

theorem single_of_hopf (hf : BaseF) (hg : BaseG) : SingleObstruction :=
  single_of_base essential_color hf hg

theorem polynomial_of_hopf (hf : BaseF) (hg : BaseG) : PolynomialObstruction :=
  polynomial_of_single (single_of_hopf hf hg)

theorem h1_of_hopf (hf : BaseF) (hg : BaseG) : OMA.R_g_relu_minimal_width_5_3_R2.H1 :=
  h1_of_polynomial (polynomial_of_hopf hf hg)

end HopfPair
end ReLU53Work
end

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma tube_compact {s : Set X} (h : IsCompact s) : IsCompact (tube s) :=
  isCompact_univ.prod h

omit [TopologicalSpace X] in
lemma d0sum (a b : Co0 X) : d0 (a+b) = d0 a + d0 b := by
  funext i j
  simp only [d0,Pi.add_apply]
  ac_rfl

omit [TopologicalSpace X] in
lemma d1sum (a b : Co1 X) : d1 (a+b) = d1 a + d1 b := by
  funext i j k
  simp only [d1,Pi.add_apply]
  ac_rfl

def mul11 (p q : Co1 X) (i j k : X) := p i j * q j k
def mul12 (p : Co1 X) (a : Co2 X) (i j k l : X) := p i j * a j k l
def mul01 (f : Co0 X) (p : Co1 X) (i j : X) := f i * p i j
def mul02 (f : Co0 X) (a : Co2 X) (i j k : X) := f i * a i j k

omit [TopologicalSpace X] in
lemma ddLow (a : Co1 X) : d3 (mul12 a (d1 a)) = sq22 (d1 a) := by
  funext i j k l m
  simp only [d3,mul12,d1,sq22]
  grind only

omit [TopologicalSpace X] in
lemma ddMid (a b : Co1 X) (ha : d1 a = 0) :
    d2 (mul11 a b) = mul12 a (d1 b) := by
  funext i j k l
  have e := congrArg (fun v : Co2 X => v i j k) ha
  simp only [d2,mul11,d1,mul12,Pi.zero_apply] at e ⊢
  grind only

omit [TopologicalSpace X] in
lemma ddProd (f : Co0 X) (q : Co1 X) (hq : d1 q = 0) :
    d1 (mul01 f q) = mul11 (d0 f) q := by
  funext i j k
  have e := congrArg (fun v : Co2 X => v i j k) hq
  simp only [d0,mul11,d1,mul01,Pi.zero_apply] at e ⊢
  grind only

lemma Prim1.pull {s : Set X} {t : Set Y} {a : Co1 Y} {b : Co0 Y}
    (h : Prim1 t a b) (f : X → Y) (cf : Continuous f) (e : MapsTo f s t) :
    Prim1 s (res1 f a) (res0 f b) := by
  unfold Prim1 at *
  exact h.pull f cf e

lemma Prim2.pull {s : Set X} {t : Set Y} {a : Co2 Y} {b : Co1 Y}
    (h : Prim2 t a b) (f : X → Y) (cf : Continuous f) (e : MapsTo f s t) :
    Prim2 s (res2 f a) (res1 f b) := by
  unfold Prim2 at *
  exact h.pull f cf e

lemma Clo1.pull {s : Set X} {t : Set Y} {a : Co1 Y} (h : Clo1 t a)
    (f : X → Y) (cf : Continuous f) (e : MapsTo f s t) : Clo1 s (res1 f a) := by
  unfold Clo1 at *
  exact h.pull f cf e

lemma Clo2.pull {s : Set X} {t : Set Y} {a : Co2 Y} (h : Clo2 t a)
    (f : X → Y) (cf : Continuous f) (e : MapsTo f s t) : Clo2 s (res2 f a) := by
  unfold Clo2 at *
  exact h.pull f cf e

lemma Prim1.plus {s : Set X} {a b : Co1 X} {x y : Co0 X} (h : Prim1 s a x)
    (k : Prim1 s b y) : Prim1 s (a+b) (x+y) := by
  unfold Prim1 at *
  apply (h.both k).imp
  intro u hu
  change d0 (res0 u x + res0 u y) = res1 u a + res1 u b
  rw [d0sum,hu.1,hu.2]

lemma Prim2.plus {s : Set X} {a b : Co2 X} {x y : Co1 X} (h : Prim2 s a x)
    (k : Prim2 s b y) : Prim2 s (a+b) (x+y) := by
  unfold Prim2 at *
  apply (h.both k).imp
  intro u hu
  change d1 (res1 u x + res1 u y) = res2 u a + res2 u b
  rw [d1sum,hu.1,hu.2]

lemma Prim2.cancel {s : Set X} {a b : Co2 X} {x y : Co1 X} (h : Prim2 s (a+b) x)
    (k : Prim2 s b y) : Prim2 s a (x+y) := by
  have e : a+b+b=a := by funext i j l; simp only [Pi.add_apply,add_assoc,twice,add_zero]
  simpa only [e] using h.plus k

lemma primOne {s : Set X} (hs : IsCompact s) (H : I × X → Y)
    (hc : Continuous H) {t : Set Y} (hH : ∀ i x, x ∈ s → H (i,x) ∈ t)
    {a : Co1 Y} (ha : Clo1 t a) :
    ∃ v, Prim1 s (res1 (fun x => H (0,x)) a + res1 (fun x => H (1,x)) a) v := by
  have hz : Along t (fun w => onZero2 w (d1 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,fun i j k hi hj hk => ?_⟩
    let u : ℕ → Y | 0 => i | 1 => j | _ => k
    have e : d1 (res1 u a) = 0 := ev u (by rintro (_|_|n) <;> assumption)
    exact congrArg (fun f : Co2 ℕ => f 0 1 2) e
  obtain ⟨v,hv⟩ := motion1 hs H (fun _ _ _ => hc.continuousAt) a
    (fun i x hx => hz _ (hH i x hx))
  exact ⟨v,eq1_to hv⟩

lemma primTwo {s : Set X} (hs : IsCompact s) (H : I × X → Y)
    (hc : Continuous H) {t : Set Y} (hH : ∀ i x, x ∈ s → H (i,x) ∈ t)
    {a : Co2 Y} (ha : Clo2 t a) :
    ∃ v, Prim2 s (res2 (fun x => H (0,x)) a + res2 (fun x => H (1,x)) a) v := by
  have hz : Along t (fun w => onZero3 w (d2 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,fun i j k l hi hj hk hl => ?_⟩
    let u : ℕ → Y | 0 => i | 1 => j | 2 => k | _ => l
    have e : d2 (res2 u a) = 0 := ev u (by rintro (_|_|_|n) <;> assumption)
    exact congrArg (fun f : Co3 ℕ => f 0 1 2 3) e
  obtain ⟨v,hv⟩ := motion2 hs H (fun _ _ _ => hc.continuousAt) a
    (fun i x hx => hz _ (hH i x hx))
  exact ⟨v,eq2_to hv⟩

lemma primThree {s : Set X} (hs : IsCompact s) (H : I × X → Y)
    (hc : Continuous H) {t : Set Y} (hH : ∀ i x, x ∈ s → H (i,x) ∈ t)
    {a : Co3 Y} (ha : Clo3 t a) :
    ∃ v, Prim3 s (res3 (fun x => H (0,x)) a + res3 (fun x => H (1,x)) a) v := by
  have hz : Along t (fun w => onZero4 w (d3 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,fun i j k l m hi hj hk hl hm => ?_⟩
    let u : ℕ → Y | 0 => i | 1 => j | 2 => k | 3 => l | _ => m
    have e : d3 (res3 u a) = 0 := ev u (by rintro (_|_|_|_|n) <;> assumption)
    exact congrArg (fun f : Co4 ℕ => f 0 1 2 3 4) e
  obtain ⟨v,hv⟩ := motion3 hs H (fun _ _ _ => hc.continuousAt) a
    (fun i x hx => hz _ (hH i x hx))
  exact ⟨v,eq3_to hv⟩

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def hop (x : Co1 X) (b : Co3 X) := b + mul12 x (d1 x)

lemma hopClosed {s : Set X} {a : Co2 X} {b : Co3 X} {x : Co1 X}
    (h : Square2 s a b) (k : Prim2 s a x) : Clo3 s (hop x b) := by
  unfold Prim2 at k
  unfold Square2 at h
  apply (h.both k).imp
  intro u hu
  change d3 (res3 u b + mul12 (res1 u x) (d1 (res1 u x))) = 0
  rw [d3sum,ddLow,hu.2,hu.1]
  funext i j l m n
  exact twice _

omit [TopologicalSpace Y] in
lemma cyl_prims {s : Set X} (hs : IsCompact s) (g : X → Y)
    {a : Co2 Y} {b : Co3 Y} {A : Co2 (Cyl X)} {B : Co3 (Cyl X)}
    (hA : Clo2 (tube s) A) (hB : Square2 (tube s) A B)
    (ja : Joint2 g s a A) (jb : Joint3 g s b B) :
    ∃ x y, Prim2 s (res2 g a) x ∧ Prim3 s (hop x (res3 g b)) y := by
  let H (p : I × Cyl X) : Cyl X := (max p.1 p.2.1,p.2.2)
  have cc : Continuous H := by unfold H; fun_prop
  obtain ⟨u,hu⟩ := primTwo (tube_compact hs) H cc (t := tube s)
    (fun _ _ h => ⟨mem_univ _,h.2⟩) hA
  have h0 : (fun x => H (0,x)) = id := by funext x; simp [H]
  have h1 : (fun x => H (1,x)) = face (Z := X) 1 ∘ Prod.snd := by
    funext x
    simp only [H,face,Function.comp_apply,max_eq_left (show x.1 ≤ 1 from x.1.property.2)]
  rw [h0,h1] at hu
  unfold Joint2 at ja
  unfold Joint3 at jb
  have p : Prim2 (tube s) A u := by
    unfold Prim2 at hu
    apply (hu.both (ja.pull Prod.snd continuous_snd
      (show MapsTo Prod.snd (tube s) s from fun _ z => z.2))).imp
    intro z hz
    refine hz.1.trans ?_
    change res2 z A + res2 (face 1 ∘ Prod.snd ∘ z) A = _
    rw [hz.2.2,add_zero]
  have hh := hopClosed hB p
  obtain ⟨v,hv⟩ := primThree hs (fun q : I × X => q) continuous_id (t := tube s)
    (fun _ _ h => ⟨mem_univ _,h⟩) hh
  let x := res1 (face 0) u
  unfold Prim2 at p
  have k (t : I) := p.pull (face t) (cont_face _)
    (show MapsTo (face t) s (tube s) from fun _ h => ⟨mem_univ _,h⟩)
  refine ⟨x,v,?_,?_⟩
  · apply ((k 0).both ja).imp
    intro z hz
    exact hz.1.trans hz.2.1
  · unfold Prim3 at hv
    apply ((hv.both jb).both ((k 1).both ja)).imp
    intro z hz
    refine hz.1.1.trans ?_
    change hop (res1 (face 0 ∘ z) u) (res3 (face 0 ∘ z) B) +
      hop (res1 (face 1 ∘ z) u) (res3 (face 1 ∘ z) B) =
      hop (res1 (face 0 ∘ z) u) (res3 (g ∘ z) b)
    rw [hz.1.2.1,hz.1.2.2,hop,hop,hz.2.1,hz.2.2.2]
    funext i j l m
    simp [mul12]

end ReLU53Work.ModTwo

/- A primitive on the square forces the product of the two periods to vanish. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
abbrev Box := I × I

lemma int_contr : Collapses (univ : Set I) univ :=
  ⟨fun p => max p.1 p.2,1,mem_univ _,fun x => by simp,
    fun x => max_eq_left (show x ≤ 1 from x.property.2),
    fun _ _ _ => mem_univ _,fun _ _ _ => (continuous_fst.max continuous_snd).continuousAt⟩

lemma box_contr : Collapses (univ : Set Box) univ := by
  simpa only [tube,Set.univ_prod_univ] using tube_cap int_contr

lemma const_I (p : I → F) (h : BySet univ (fun u : ℕ → I => d0 (res0 u p) = 0))
    (i j : I) : p i = p j := by
  have he : Along univ (fun v => onZero1 v (d0 p)) := by
    intro t ht
    obtain ⟨v,hv,ev⟩ := h t ht
    refine ⟨v,hv,fun x y hx hy => ?_⟩
    let u : ℕ → I := fun n => if n=0 then x else y
    have e : d0 (res0 u p) = 0 := ev u (by intro n; unfold u; split <;> assumption)
    exact congrArg (fun w : Co1 ℕ => w 0 1) e
  obtain ⟨c,hc⟩ := on_cap0 isCompact_univ int_contr p he
  have k (x : I) : p x = c := by
    obtain ⟨v,hv,ev⟩ := hc _ (mem_univ x)
    exact ev x (mem_of_mem_nhds hv)
  exact (k i).trans (k j).symm

lemma same_derivative {p q : Co0 I} {a : Co1 I} (hp : Prim1 univ a p)
    (hq : Prim1 univ a q) (i j : I) : p i + q i = p j + q j := by
  apply const_I (p+q) _ i j
  unfold Prim1 at *
  apply (hp.both hq).imp
  intro u hu
  change d0 (res0 u p + res0 u q) = 0
  rw [d0sum,hu.1,hu.2]
  funext k l
  exact twice _

def left (t : I) : Box := (0,t)
def right (t : I) : Box := (1,t)
def bottom (t : I) : Box := (t,0)
def topEdge (t : I) : Box := (t,1)

lemma cleft : Continuous left := continuous_const.prodMk continuous_id
lemma cright : Continuous right := continuous_const.prodMk continuous_id
lemma cbottom : Continuous bottom := continuous_id.prodMk continuous_const
lemma ctop : Continuous topEdge := continuous_id.prodMk continuous_const

variable {X : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
lemma edge_period (w : Box → X) (f g : I → Box) (cf : Continuous f)
    (cg : Continuous g) (e : w ∘ f = w ∘ g)
    {p : Co0 Box} {a : Co1 X} (hp : Prim1 univ (res1 w a) p) :
    ∀ i : I, p (f i) + p (g i) = p (f 0) + p (g 0) := by
  have hf : Prim1 univ (res1 (w ∘ f) a) (res0 f p) :=
    hp.pull f cf (mapsTo_univ _ _)
  have hg : Prim1 univ (res1 (w ∘ g) a) (res0 g p) :=
    hp.pull g cg (mapsTo_univ _ _)
  rw [e] at hf
  exact fun i => same_derivative hf hg i 0

omit [TopologicalSpace X] in
lemma edge_cross (w : Box → X) (f g : I → Box) (cf : Continuous f)
    (cg : Continuous g) (e : w ∘ f = w ∘ g)
    {p q l : Co0 Box} {a b r : Co1 X} (hp : Prim1 univ (res1 w a) p)
    (hq : Prim1 univ (res1 w b) q)
    (hl : Prim1 univ (res1 w r + mul01 p (res1 w b)) l) :
    l (f 0) + l (g 0) + l (f 1) + l (g 1) =
      (p (f 0) + p (g 0)) * (q (f 0) + q (f 1)) := by
  let k := p (f 0) + p (g 0)
  have ev := edge_period w f g cf cg e hp
  have h : BySet univ (fun u : ℕ → I => d0 (res0 u
      (fun i => l (f i) + l (g i) + k * q (f i))) = 0) := by
    have hf := hl.pull f cf (show MapsTo f univ univ from mapsTo_univ _ _)
    have hg := hl.pull g cg (show MapsTo g univ univ from mapsTo_univ _ _)
    have hq' := hq.pull f cf (show MapsTo f univ univ from mapsTo_univ _ _)
    unfold Prim1 at hf hg hq'
    apply ((hf.both hg).both hq').imp
    intro u hu
    funext i j
    have zf := congrArg (fun z : Co1 ℕ => z i j) hu.1.1
    have zg := congrArg (fun z : Co1 ℕ => z i j) hu.1.2
    have zq := congrArg (fun z : Co1 ℕ => z i j) hu.2
    have ei : w (f (u i)) = w (g (u i)) := congrFun e _
    have ej : w (f (u j)) = w (g (u j)) := congrFun e _
    simp only [res0,res1,d0,mul01,Pi.add_apply,Pi.zero_apply,ei,ej] at zf zg zq ⊢
    have ek : p (f (u i)) + p (g (u i)) = k := ev _
    grind only
  have ee := const_I _ h 0 1
  unfold k at ee
  grind only

lemma torus_test (w : Box → X) (cw : Continuous w)
    (eh : w ∘ left = w ∘ right) (ev : w ∘ bottom = w ∘ topEdge)
    (p q r : Co1 X) (hp : Clo1 univ p) (hq : Clo1 univ q)
    (hr : Prim2 univ (mul11 (p+q) q) r)
    (h0 : ∀ u, Prim1 univ (res1 (w ∘ bottom) p) u → u 0 = u 1)
    (h1 : ∀ u, Prim1 univ (res1 (w ∘ left) q) u → u 0 = u 1) :
    ∃ u : Co0 Box, Prim1 univ (res1 w (p+q)) u ∧
      (u (0,0) = u (1,0) ∨ u (0,0) = u (0,1)) := by
  obtain ⟨P,hP⟩ := cap1 isCompact_univ box_contr (hp.pull w cw (mapsTo_univ _ _))
  obtain ⟨Q,hQ⟩ := cap1 isCompact_univ box_contr (hq.pull w cw (mapsTo_univ _ _))
  have hu : Prim1 univ (res1 w (p+q)) (P+Q) := hP.plus hQ
  have hpq := hr.pull w cw (show MapsTo w univ univ from mapsTo_univ _ _)
  have hq' := hq.pull w cw (show MapsTo w univ univ from mapsTo_univ _ _)
  have hc : Clo1 univ (res1 w r + mul01 (P+Q) (res1 w q)) := by
    unfold Prim1 at hu
    unfold Prim2 at hpq
    unfold Clo1 at hq'
    apply ((hpq.both hq').both hu).imp
    intro u e
    change d1 (res1 (w ∘ u) r + mul01 (res0 u (P+Q)) (res1 u (res1 w q))) = 0
    rw [d1sum,ddProd _ _ e.1.2,e.2]
    change d1 (res1 u (res1 w r)) + _ = _
    rw [e.1.1]
    funext i j m
    exact twice _
  obtain ⟨L,hL⟩ := cap1 isCompact_univ box_contr hc
  have e0 : P (0,0) = P (1,0) :=
    h0 (res0 bottom P) (hP.pull bottom cbottom (mapsTo_univ _ _))
  have e1 : Q (0,0) = Q (0,1) :=
    h1 (res0 left Q) (hQ.pull left cleft (mapsTo_univ _ _))
  have a := edge_cross w left right cleft cright eh hu hQ hL
  have b := edge_cross w bottom topEdge cbottom ctop ev hu hQ hL
  refine ⟨P+Q,hu,?_⟩
  simp only [left,right,bottom,topEdge,Pi.add_apply] at a b ⊢
  have hmul : (P (0,0)+Q (0,0)+(P (0,1)+Q (0,1))) * (Q (0,0)+Q (1,0)) = 0 := by
    grind only
  rcases mul_eq_zero.mp hmul with h|h
  · right
    exact add_right_cancel (h.trans (twice _).symm)
  · left
    exact congrArg₂ (· + ·) e0 (add_right_cancel (h.trans (twice _).symm))

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval

variable {Y : Type} [TopologicalSpace Y]

noncomputable def halfA (i : I) : I := ⟨i.val / 2,by constructor <;> linarith [i.property.1,i.property.2]⟩
noncomputable def halfB (i : I) : I := ⟨1-i.val/2,by constructor <;> linarith [i.property.1,i.property.2]⟩
lemma cA : Continuous halfA := by unfold halfA; fun_prop
lemma cB : Continuous halfB := by unfold halfB; fun_prop
lemma a0 : halfA 0 = 0 := by apply Subtype.ext; simp [halfA]
lemma b0 : halfB 0 = 1 := by apply Subtype.ext; simp [halfB]
lemma meet : halfA 1 = halfB 1 := by apply Subtype.ext; norm_num [halfA,halfB]

structure Around (s : Set Y) (r : Y → ℝ) (path : I → Y) : Prop where
  cut : Round s r
  cont : Continuous path
  loop : path 0 = path 1
  first : MapsTo (path ∘ halfA) univ (upper s r)
  last : MapsTo (path ∘ halfB) univ (lower s r)
  ends : ∀ y ∈ belt s r, y = path 0 ∨ y = path (halfA 1)

lemma two_v1 [T2Space Y] (s : Set Y) (p q : Y) (he : ∀ x ∈ s, x = p ∨ x = q) : V1 s := by
  classical
  intro a ha
  have sep : ∃ U : Y → Y, ∀ x ∈ s, ∀ᶠ y in 𝓝 x, U y = x := by
    by_cases hp : p = q
    · exact ⟨fun _ => q,fun x hx => Filter.Eventually.of_forall
        (fun _ => by rcases he x hx with h|h <;> simp [h,hp])⟩
    obtain ⟨u,v,hu,hv,pu,qv,dis⟩ := t2_separation hp
    refine ⟨fun y => if y ∈ u then p else q,?_⟩
    intro x hx
    rcases he x hx with h|h
    · subst x
      filter_upwards [hu.mem_nhds pu] with y hy
      simp [hy]
    · subst x
      filter_upwards [hv.mem_nhds qv] with y hy
      simp [show y ∉ u from fun e => Set.disjoint_left.mp dis e hy]
  obtain ⟨U,hU⟩ := sep
  refine ⟨fun y => a (U y) y,?_⟩
  intro x hx
  obtain ⟨u,hu,eu⟩ := ha x hx
  refine ⟨u ∩ {y | U y = x},Filter.inter_mem hu (hU x hx),?_⟩
  intro y z hy hz
  have e := eu x y z (mem_of_mem_nhds hu) hy.1 hz.1
  change a (U z) z + a (U y) y = a y z
  rw [show U z = x from hz.2,show U y = x from hy.2]
  unfold d1 at e
  grind only

lemma around_v2 [T2Space Y] {s : Set Y} {r : Y → ℝ} {p : I → Y}
    (h : Around s r p) : V2 s :=
  cut2 h.cut.cut (two_v1 _ _ _ h.ends)

lemma around_test {s : Set Y} {r : Y → ℝ} {p : I → Y}
    (h : Around s r p) {a : Co1 Y} (ha : Clo1 s a)
    {q : Co0 I} (hq : Prim1 univ (res1 p a) q) (he : q 0 = q 1) :
    ∃ v, Prim1 s a v := by
  classical
  obtain ⟨l,hl⟩ := cap1 h.cut.cut.lo h.cut.cut.neg ha
  obtain ⟨u,hu⟩ := cap1 h.cut.cut.hi h.cut.cut.pos ha
  have h₁ : Prim1 univ (res1 (p ∘ halfA) a) (res0 halfA q) :=
    hq.pull _ cA (mapsTo_univ _ _)
  have h₂ : Prim1 univ (res1 (p ∘ halfB) a) (res0 halfB q) :=
    hq.pull _ cB (mapsTo_univ _ _)
  have ee := same_derivative (hu.pull _ (h.cont.comp cA) h.first) h₁ 0 1
  have ee' := same_derivative (hl.pull _ (h.cont.comp cB) h.last) h₂ 0 1
  simp only [res0,Function.comp_apply,a0,b0,← meet,← h.loop,← he] at ee ee'
  let c := l (p 0) + u (p 0)
  have seam : Along (belt s r) (fun v => ∀ x ∈ v, (l+u) x = c) := by
    intro x hx
    have val : l x + u x = c := by
      rcases h.ends x hx with e|e
      · rw [e]
      · rw [e]
        unfold c
        grind only
    obtain ⟨w,hw,ew⟩ := eq1_from hl x ⟨hx.1,le_of_eq hx.2⟩
    obtain ⟨z,hz,ez⟩ := eq1_from hu x ⟨hx.1,ge_of_eq hx.2⟩
    refine ⟨w ∩ z,Filter.inter_mem hw hz,?_⟩
    intro y hy
    have e := ew x y (mem_of_mem_nhds hw) hy.1
    have e' := ez x y (mem_of_mem_nhds hz) hy.2
    change l y + u y = c
    simp only [d0] at e e'
    grind only

  let q0 : Co0 Y := u + (fun _ => c)
  have dq : d0 q0 = d0 u := by
    funext x0 x1
    simp only [q0,d0,Pi.add_apply]
    grind only
  let val0 : Co0 Y := fun x0 => if r x0 ≤ 0 then l x0 else q0 x0
  refine ⟨val0,eq1_to ?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := eq1_from hl x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cut.cut.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    simpa only [d0,val0,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := eq1_from hl x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := seam x ⟨hx,hz'⟩
    have hl : ∀ x0, x0 ∈ w → val0 x0 = l x0 := by
      intro x0 h0
      have e := ew x0 h0
      unfold val0
      split
      · rfl
      · simp only [q0,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    simp only [d0,hl x0 h0.2,hl x1 h1.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := eq1_from hu x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cut.cut.cont).mem_nhds hp),?_⟩
    intro x0 x1 h0 h1
    have e := eu x0 x1 (h0.1) (h1.1)
    rw [← dq] at e
    simpa only [d0,val0,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

lemma resolve2 {s : Set X} (h : V2 s) {a : Co2 X} (ha : Clo2 s a) :
    ∃ v, Prim2 s a v := by
  have hz : Along s (fun w => onZero3 w (d2 a)) := by
    intro x hx
    obtain ⟨v,hv,ev⟩ := ha x hx
    refine ⟨v,hv,fun i j k l hi hj hk hl => ?_⟩
    let u : ℕ → X | 0 => i | 1 => j | 2 => k | _ => l
    have e : d2 (res2 u a) = 0 := ev u (by rintro (_|_|_|n) <;> assumption)
    exact congrArg (fun f : Co3 ℕ => f 0 1 2 3) e
  obtain ⟨b,hb⟩ := h _ hz
  exact ⟨b,eq2_to hb⟩

structure Arm (s : Set X) (f : T → X) (e : I → T) (D : Type) [TopologicalSpace D] where
  h : I × T → X
  w : T → D
  j : D → X
  ch : Continuous h
  cw : Continuous w
  cj : Continuous j
  start : ∀ x, h (0,x) = f x
  finish : ∀ x, h (1,x) = j (w x)
  fixed : ∀ i, w (e i) = w (e 0)
  hs : ∀ i x, h (i,x) ∈ s
  js : ∀ x, j x ∈ s

variable {D : Type} [TopologicalSpace D] [CompactSpace T]

lemma Arm.two {s : Set X} {f : T → X} {e : I → T} (A : Arm s f e D)
    (hd : V2 (univ : Set D)) {a : Co2 X} (ha : Clo2 s a) :
    ∃ v, Prim2 univ (res2 f a) v := by
  obtain ⟨b,hb⟩ := primTwo isCompact_univ A.h A.ch (t := s) (fun i x _ => A.hs i x) ha
  obtain ⟨c,hc⟩ := resolve2 hd (ha.pull A.j A.cj (fun x _ => A.js x))
  simp only [A.start,A.finish] at hb
  exact ⟨_,hb.cancel (hc.pull A.w A.cw (mapsTo_univ _ _))⟩

lemma Arm.one {s : Set X} {f : T → X} {e : I → T} (A : Arm s f e D)
    (ce : Continuous e) (he : e 0 = e 1) {a : Co1 X} (ha : Clo1 s a) :
    ∀ u, Prim1 univ (res1 e (res1 f a)) u → u 0 = u 1 := by
  obtain ⟨b,hb⟩ := primOne isCompact_univ A.h A.ch (t := s) (fun i x _ => A.hs i x) ha
  simp only [A.start,A.finish] at hb
  have hz : a (A.j (A.w (e 0))) (A.j (A.w (e 0))) = 0 := by
    let x := A.j (A.w (e 0))
    obtain ⟨v,hv,kv⟩ := ha x (A.js _)
    have z := kv (fun _ => x) (fun _ => mem_of_mem_nhds hv)
    have e' := congrArg (fun r : Co2 ℕ => r 0 0 0) z
    simpa only [d1,res1,twice,zero_add,Pi.zero_apply] using e'
  have k := hb.pull e ce (show MapsTo e univ univ from mapsTo_univ _ _)
  have eq : res1 e (res1 f a + res1 (fun x => A.j (A.w x)) a) = res1 e (res1 f a) := by
    funext i j
    simp only [res1,Pi.add_apply]
    rw [A.fixed i,A.fixed j,hz,add_zero]
  rw [eq] at k
  intro u hu
  have h := same_derivative hu k 0 1
  simp only [res0,he] at h
  exact add_right_cancel h

structure Chart (s : Set X) (t : Set Y) (g : X → Y) (r p : Y → ℝ)
    (T D : Type) [TopologicalSpace T] [TopologicalSpace D] where
  compact : IsCompact s
  cg : Continuous g
  cut : Round t r
  f : T → X
  cf : Continuous f
  fs : ∀ x, f x ∈ s
  eq : ∀ x, g (f x) ∈ belt t r
  j : Box → T
  cj : Continuous j
  lr : j ∘ left = j ∘ right
  bt : j ∘ bottom = j ∘ topEdge
  lo : Arm (s ∩ g ⁻¹' lower t r) f (j ∘ bottom) D
  hi : Arm (s ∩ g ⁻¹' upper t r) f (j ∘ left) D
  d : V2 (univ : Set D)
  path₁ : Around (belt t r) p (g ∘ f ∘ j ∘ bottom)
  path₂ : Around (belt t r) p (g ∘ f ∘ j ∘ left)

end ReLU53Work.ModTwo

namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def strand (g : X → Y) (x : Co1 X) (l : Co1 Y) := x + res1 g l
def flank (g : X → Y) (x : Co1 X) (y : Co2 X) (l : Co1 Y) (v : Co2 Y) :=
  y + res2 g v + mul11 (strand g x l) x

lemma flank_closed (g : X → Y) (cg : Continuous g) {s : Set X} {t : Set Y}
    {a : Co2 Y} {b : Co3 Y} {x : Co1 X} {y : Co2 X} {l : Co1 Y} {v : Co2 Y}
    (hx : Prim2 s (res2 g a) x) (hy : Prim3 s (hop x (res3 g b)) y)
    (hl : Prim2 t a l) (hv : Prim3 t (hop l b) v) :
    Clo1 (s ∩ g ⁻¹' t) (strand g x l) ∧ Clo2 (s ∩ g ⁻¹' t) (flank g x y l v) := by
  unfold Prim2 at hx hl
  unfold Prim3 at hy hv
  have k := ((hx.both hy).weaken (show s ∩ g ⁻¹' t ⊆ s from inter_subset_left)).both
    ((hl.both hv).pull g cg (show MapsTo g (s ∩ g ⁻¹' t) t from fun _ h => h.2))
  have e : Clo1 (s ∩ g ⁻¹' t) (strand g x l) := by
    apply k.imp
    intro u h
    change d1 (res1 u x + res1 (g ∘ u) l) = 0
    rw [d1sum,h.1.1,h.2.1]
    funext i j m
    exact twice _
  refine ⟨e,?_⟩
  unfold Clo1 at e
  apply (k.both e).imp
  intro u h
  change d2 (res2 u y + res2 (g ∘ u) v + mul11 (res1 u (strand g x l)) (res1 u x)) = 0
  rw [d2sum,d2sum,ddMid _ _ h.2,h.1.1.2,h.1.2.2]
  change hop (res1 u x) (res3 (g ∘ u) b) + hop (res1 (g ∘ u) l) (res3 (g ∘ u) b) +
    mul12 (res1 u x + res1 (g ∘ u) l) (d1 (res1 u x)) = 0
  have he : d1 (res1 u x) = d1 (res1 (g ∘ u) l) := h.1.1.1.trans h.1.2.1.symm
  rw [hop,hop,he]
  funext i j m n
  simp only [mul12,Pi.add_apply,Pi.zero_apply]
  grind only

lemma combine_flanks {T D : Type} [TopologicalSpace T] [TopologicalSpace D]
    {s : Set X} {t : Set Y} {g : X → Y} {r p : Y → ℝ}
    (d : Chart s t g r p T D) (x : Co1 X) (y : Co2 X)
    (l u : Co1 Y) (v w : Co2 Y) :
    res2 d.f (flank g x y l v) + res2 d.f (flank g x y u w) +
      res2 (g ∘ d.f) (flank id u w l v) =
    mul11 (res1 d.f (strand g x l) + res1 d.f (strand g x u)) (res1 d.f (strand g x u)) := by
  funext i j k
  simp only [res2,res1,flank,mul11,strand,Pi.add_apply,id_eq,Function.comp_apply]
  grind only

lemma pair_equation {T D : Type} [TopologicalSpace T] [TopologicalSpace D]
    {s : Set X} {t : Set Y} {g : X → Y} {r p : Y → ℝ}
    (d : Chart s t g r p T D) (x : Co1 X) (l u : Co1 Y) :
    res1 d.f (strand g x l) + res1 d.f (strand g x u) = res1 (g ∘ d.f) (l+u) := by
  funext i j
  simp only [res1,strand,Pi.add_apply,Function.comp_apply]
  grind only

end ReLU53Work.ModTwo

/- Pull the two hemispherical primitives back to the same torus. -/
namespace ReLU53Work.ModTwo
open Set Topology
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma glue2 {s : Set X} {r : X → ℝ} (h : Cut s r) {a : Co2 X} {b c : Co1 X}
    (bl : Prim2 (lower s r) a b) (cr : Prim2 (upper s r) a c)
    (k : ∃ v, Prim1 (belt s r) (b+c) v) : ∃ v, Prim2 s a v := by
  classical
  have hb := eq2_from bl
  have hc := eq2_from cr
  obtain ⟨v,hv⟩ := k
  have ev := eq1_from hv
  let q : Co1 X := c + d0 v
  have dq : d1 q = d1 c := by
    funext x0 x1 x2
    have he : d1 (d0 v) x0 x1 x2 = 0 := by rw [dd2]; rfl
    simp only [d1,q,Pi.add_apply] at he ⊢
    grind only
  let l : Co1 X := fun x0 x1 => if r x0 ≤ 0 then b x0 x1 else q x0 x1
  refine ⟨l,eq2_to ?_⟩
  intro x hx
  rcases lt_trichotomy (r x) 0 with hn|hz'|hp
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hn.le⟩
    refine ⟨u ∩ {y | r y < 0},Filter.inter_mem hu
      ((isOpen_lt h.cont continuous_const).mem_nhds hn),?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    simpa only [d1,l,if_pos (le_of_lt (show r x0 < 0 from h0.2)),
      if_pos (le_of_lt (show r x1 < 0 from h1.2))] using e
  · obtain ⟨u,hu,eu⟩ := hb x ⟨hx,hz'.le⟩
    obtain ⟨w,hw,ew⟩ := ev x ⟨hx,hz'⟩
    have hl : ∀ x0 x1, x0 ∈ w → x1 ∈ w → l x0 x1 = b x0 x1 := by
      intro x0 x1 h0 h1
      have e := ew x0 x1 h0 h1
      unfold l
      split
      · rfl
      · simp only [q,Pi.add_apply] at e ⊢
        grind only
    refine ⟨u ∩ w,Filter.inter_mem hu hw,?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    simp only [d1,hl x0 x1 h0.2 h1.2,hl x0 x2 h0.2 h2.2,hl x1 x2 h1.2 h2.2]
    exact e
  · obtain ⟨u,hu,eu⟩ := hc x ⟨hx,hp.le⟩
    refine ⟨u ∩ {y | 0 < r y},Filter.inter_mem hu
      ((isOpen_lt continuous_const h.cont).mem_nhds hp),?_⟩
    intro x0 x1 x2 h0 h1 h2
    have e := eu x0 x1 x2 (h0.1) (h1.1) (h2.1)
    rw [← dq] at e
    simpa only [d1,l,if_neg (not_le.mpr (show 0 < r x0 from h0.2)),
      if_neg (not_le.mpr (show 0 < r x1 from h1.2))] using e

open Set Topology
open scoped unitInterval
variable {X Y T D : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace T] [CompactSpace T] [TopologicalSpace D]
  [T2Space Y] {s : Set X} {t : Set Y} {g : X → Y} {r p : Y → ℝ}

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma Chart.hopf (d : Chart s t g r p T D) (a : Co2 Y) (b : Co3 Y) (x : Co1 X) (y : Co2 X)
    (ha : Clo2 t a) (hb : Square2 t a b)
    (hx : Prim2 s (res2 g a) x) (hy : Prim3 s (hop x (res3 g b)) y) :
    ∃ k, Prim2 t a k := by
  obtain ⟨l,hl⟩ := cap2 d.cut.cut.lo d.cut.cut.neg ha
  obtain ⟨u,hu⟩ := cap2 d.cut.cut.hi d.cut.cut.pos ha
  unfold Square2 at hb
  obtain ⟨v,hv⟩ := cap3 d.cut.cut.lo d.cut.lo
    (hopClosed (b := b) (hb.weaken (show lower t r ⊆ t from fun _ h => h.1)) hl)
  obtain ⟨w,hw⟩ := cap3 d.cut.cut.hi d.cut.hi
    (hopClosed (b := b) (hb.weaken (show upper t r ⊆ t from fun _ h => h.1)) hu)
  have hlt := flank_closed _ d.cg hx hy hl hv
  have hut := flank_closed _ d.cg hx hy hu hw
  have hmid := flank_closed id continuous_id (s := upper t r) (t := lower t r)
    (a := a) (b := b) hu hw hl hv
  have hs : belt t r ⊆ upper t r ∩ id ⁻¹' lower t r :=
    fun _ h => ⟨⟨h.1,ge_of_eq h.2⟩,⟨h.1,le_of_eq h.2⟩⟩
  have h1 : Clo1 (belt t r) (l+u) := by
    rw [add_comm]
    exact BySet.weaken hmid.1 hs
  have h2 : Clo2 (belt t r) (flank id u w l v) := BySet.weaken hmid.2 hs
  obtain ⟨e,he⟩ := resolve2 (around_v2 d.path₁) h2
  have cloL := hlt.1.pull d.f d.cf
    (show MapsTo d.f univ (s ∩ g ⁻¹' lower t r) from
      fun i _ => ⟨d.fs i,(d.eq i).1,le_of_eq (d.eq i).2⟩)
  have cloU := hut.1.pull d.f d.cf
    (show MapsTo d.f univ (s ∩ g ⁻¹' upper t r) from
      fun i _ => ⟨d.fs i,(d.eq i).1,ge_of_eq (d.eq i).2⟩)
  obtain ⟨i,hi⟩ := d.lo.two d.d hlt.2
  obtain ⟨j,hj⟩ := d.hi.two d.d hut.2
  have hk := (hi.plus hj).plus (he.pull (g ∘ d.f) (d.cg.comp d.cf)
    (show MapsTo (g ∘ d.f) univ (belt t r) from fun z _ => d.eq z))
  rw [combine_flanks d] at hk
  obtain ⟨z,hz,hend⟩ := torus_test d.j d.cj d.lr d.bt _ _ _ cloL cloU hk
    (d.lo.one (d.cj.comp cbottom) (congrFun d.lr 0) hlt.1)
    (d.hi.one (d.cj.comp cleft) (congrFun d.bt 0) hut.1)
  rw [pair_equation d] at hz
  have seam : ∃ c, Prim1 (belt t r) (l+u) c := by
    rcases hend with e0|e1
    · exact around_test d.path₁ h1 (hz.pull bottom cbottom (mapsTo_univ _ _)) e0
    · exact around_test d.path₂ h1 (hz.pull left cleft (mapsTo_univ _ _)) e1
  exact glue2 d.cut.cut hl hu seam

set_option synthInstance.maxHeartbeats 300000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
lemma Chart.test (d : Chart s t g r p T D) : Test2 g s t := by
  intro a b A B ha hA hb hB ja jb
  obtain ⟨x,y,hx,hy⟩ := cyl_prims d.compact g hA hB ja jb
  exact d.hopf a b x y ha hb hx hy

end ReLU53Work.ModTwo

/- The two circle parameters and the contractions in the solid tori. -/
noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
abbrev Circle := U ℂ
abbrev Torus := Circle × Circle
abbrev Pair := {q : ℂ × ℂ // q ≠ 0}

lemma circle_v2 : V2 (univ : Set Circle) := by
  have h := round_top Complex.reCLM (1 : ℂ) (show (0:ℝ) < 1 from zero_lt_one)
  apply cut2 h.cut
  let a : Circle := ⟨Complex.I,by simp⟩
  let b : Circle := ⟨-Complex.I,by simp⟩
  apply two_v1 _ a b
  intro x hx
  have h0 : x.val.re = 0 := hx.2
  have ee := Complex.normSq_eq_norm_sq x.val
  rw [Complex.normSq_apply,length_one,h0] at ee
  have ha : x.val.im = 1 ∨ x.val.im = -1 := by
    rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg]
    apply or_iff_not_imp_left.mpr
    intro hn
    have he : (x.val.im - 1) * (x.val.im + 1) = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hn
  rcases ha with h|h
  · exact Or.inl (Subtype.ext (Complex.ext h0 h))
  · right
    apply Subtype.ext
    change x.val = -Complex.I
    exact Complex.ext (by simp [h0]) (by simp [h])

def angle (t : I) : ℝ := 2 * Real.pi * t.val
def turn (t : I) : Circle :=
  ⟨Complex.exp ((angle t : ℂ) * Complex.I),by
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_exp_ofReal_mul_I]⟩

lemma turn_cont : Continuous turn := by
  unfold turn angle
  fun_prop

lemma turn0 : (turn 0).val = 1 := by simp [turn,angle]
lemma turn1 : (turn 1).val = 1 := by
  simp [turn,angle]

lemma turn_half : (turn (halfA 1)).val = -1 := by
  have h : angle (halfA 1) = Real.pi := by simp [angle,halfA]; ring
  exact (congrArg (fun r : ℝ => Complex.exp ((r : ℂ)*Complex.I)) h).trans Complex.exp_pi_mul_I

lemma turn_im (t : I) : (turn t).val.im = Real.sin (angle t) := by
  simp [turn,Complex.exp_mul_I,Complex.sin_ofReal_re]

lemma turn_pos (t : I) : 0 ≤ (turn (halfA t)).val.im := by
  rw [turn_im]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold angle
    exact mul_nonneg (by positivity) (halfA t).property.1
  · have h := mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le
    simp only [angle,halfA]
    linarith

lemma turn_neg (t : I) : (turn (halfB t)).val.im ≤ 0 := by
  rw [turn_im,show angle (halfB t) = 2 * Real.pi - angle (halfA t) by
    simp only [angle,halfB,halfA]; ring,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi]
  have h := turn_pos t
  rw [turn_im] at h
  simpa using neg_nonpos.mpr h

def grid (x : Box) : Torus := (turn x.1,turn x.2)
lemma grid_cont : Continuous grid := (turn_cont.comp continuous_fst).prodMk
  (turn_cont.comp continuous_snd)
lemma lr : grid ∘ left = grid ∘ right :=
  funext (fun _ => Prod.ext (Subtype.ext (turn0.trans turn1.symm)) rfl)
lemma bt : grid ∘ bottom = grid ∘ topEdge :=
  funext (fun _ => Prod.ext rfl (Subtype.ext (turn0.trans turn1.symm)))

def pair (z : Torus) : Pair := ⟨(z.1.val,z.2.val),fun e => point_ne z.1 (congrArg Prod.fst e)⟩
lemma pair_cont : Continuous pair :=
  (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _

def shrinkL (z : I × Torus) : Pair :=
  ⟨((1-z.1.val) • z.2.1.val,z.2.2.val),fun e => point_ne z.2.2 (congrArg Prod.snd e)⟩
def shrinkR (z : I × Torus) : Pair :=
  ⟨(z.2.1.val,(1-z.1.val) • z.2.2.val),fun e => point_ne z.2.1 (congrArg Prod.fst e)⟩
def endL (z : Circle) : Pair := ⟨(0,z.val),fun e => point_ne z (congrArg Prod.snd e)⟩
def endR (z : Circle) : Pair := ⟨(z.val,0),fun e => point_ne z (congrArg Prod.fst e)⟩

lemma shrinkLc : Continuous shrinkL := by unfold shrinkL; fun_prop
lemma shrinkRc : Continuous shrinkR := by unfold shrinkR; fun_prop
lemma endLc : Continuous endL := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
lemma endRc : Continuous endR := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def height (z : Pair) := ‖z.val.1‖^2 - ‖z.val.2‖^2
def lateral (z : Pair) := 2*(z.val.1.im*z.val.2.re + z.val.1.re*z.val.2.im)
def axial (z : Pair) := 2*(z.val.1.re*z.val.2.re - z.val.1.im*z.val.2.im)

lemma height0 (z : Torus) : height (pair z) = 0 := by simp [height,pair]
lemma heightL (z : I × Torus) : height (shrinkL z) ≤ 0 := by
  simp only [height,shrinkL,norm_smul,length_one,Real.norm_eq_abs,mul_one,sq_abs]
  nlinarith [z.1.property.1,z.1.property.2]
lemma heightR (z : I × Torus) : 0 ≤ height (shrinkR z) := by
  simp only [height,shrinkR,norm_smul,length_one,Real.norm_eq_abs,mul_one,sq_abs]
  nlinarith [z.1.property.1,z.1.property.2]
end HopfPair
end ReLU53Work
end

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {s : Set M} {t : Set N} {g : M → N} {r p k : N → ℝ}

structure Model (g : M → N) (s : Set M) (t : Set N) (r p k : N → ℝ) where
  cs : IsCompact s
  cg : Continuous g
  polar : Round t r
  meridian : Round (belt t r) p
  param : Pair → M
  cont : Continuous param
  belongs : ∀ z, param z ∈ s
  inside : ∀ z, g (param z) ∈ t
  scalar : ∀ z, ∃ c : ℝ, 0 < c ∧
    r (g (param z)) = c * height z ∧ p (g (param z)) = c * lateral z ∧
      k (g (param z)) = c * axial z
  unique : ∀ x ∈ belt (belt t r) p, ∀ y ∈ belt (belt t r) p, k x = k y → x = y
  unitK : ∀ x ∈ belt (belt t r) p, k x = 1 ∨ k x = -1

def mainBand (h : Model g s t r p k) : Torus → M := h.param ∘ pair

lemma main_eq (h : Model g s t r p k) (x : Torus) :
    g (mainBand h x) ∈ belt t r := by
  obtain ⟨c,_,e,_⟩ := h.scalar (pair x)
  exact ⟨h.inside _,e.trans (by rw [height0,mul_zero])⟩

def armL (h : Model g s t r p k) : Arm (s ∩ g ⁻¹' lower t r) (mainBand h)
    (grid ∘ bottom) Circle where
  h := h.param ∘ shrinkL
  w := Prod.snd
  j := h.param ∘ endL
  ch := h.cont.comp shrinkLc
  cw := continuous_snd
  cj := h.cont.comp endLc
  start := by
    intro x
    apply congrArg h.param
    apply Subtype.ext
    simp [shrinkL,pair]
  finish := by
    intro x
    apply congrArg h.param
    apply Subtype.ext
    simp [shrinkL,endL]
  fixed := fun _ => rfl
  hs := by
    intro i x
    obtain ⟨c,hc,e,_⟩ := h.scalar (shrinkL (i,x))
    exact ⟨h.belongs _,h.inside _,e.trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (heightL _))⟩
  js := by
    intro x
    obtain ⟨c,hc,e,_⟩ := h.scalar (endL x)
    have he : height (endL x) ≤ 0 := by simp [height,endL]
    exact ⟨h.belongs _,h.inside _,e.trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le he)⟩

def armR (h : Model g s t r p k) : Arm (s ∩ g ⁻¹' upper t r) (mainBand h)
    (grid ∘ left) Circle where
  h := h.param ∘ shrinkR
  w := Prod.fst
  j := h.param ∘ endR
  ch := h.cont.comp shrinkRc
  cw := continuous_fst
  cj := h.cont.comp endRc
  start := by
    intro x
    apply congrArg h.param
    apply Subtype.ext
    simp [shrinkR,pair]
  finish := by
    intro x
    apply congrArg h.param
    apply Subtype.ext
    simp [shrinkR,endR]
  fixed := fun _ => rfl
  hs := by
    intro i x
    obtain ⟨c,hc,e,_⟩ := h.scalar (shrinkR (i,x))
    exact ⟨h.belongs _,h.inside _,(mul_nonneg hc.le (heightR _)).trans_eq e.symm⟩
  js := by
    intro x
    obtain ⟨c,hc,e,_⟩ := h.scalar (endR x)
    have he : 0 ≤ height (endR x) := by simp [height,endR]
    exact ⟨h.belongs _,h.inside _,(mul_nonneg hc.le he).trans_eq e.symm⟩

lemma circle_path (h : Model g s t r p k) (w : I → Torus) (cw : Continuous w)
    (loop : w 0 = w 1)
    (e : ∀ i, lateral (pair (w i)) = 2 * (turn i).val.im)
    (a : ∀ i, axial (pair (w i)) = 2 * (turn i).val.re) :
    Around (belt t r) p (g ∘ mainBand h ∘ w) := by
  let L := g ∘ mainBand h ∘ w
  have value (i : I) : ∃ c : ℝ, 0 < c ∧ p (L i) = c * (turn i).val.im ∧
      k (L i) = c * (turn i).val.re := by
    obtain ⟨c,hc,_,ep,ek⟩ := h.scalar (pair (w i))
    rw [e] at ep
    rw [a] at ek
    exact ⟨c*2,by positivity,ep.trans (mul_assoc _ _ _).symm,ek.trans (mul_assoc _ _ _).symm⟩
  refine ⟨h.meridian,h.cg.comp ((h.cont.comp pair_cont).comp cw),
    congrArg (g ∘ mainBand h) loop,?_,?_,?_⟩
  · intro i _
    obtain ⟨c,hc,ep,_⟩ := value (halfA i)
    exact ⟨main_eq h _,(mul_nonneg hc.le (turn_pos i)).trans_eq ep.symm⟩
  · intro i _
    obtain ⟨c,hc,ep,_⟩ := value (halfB i)
    exact ⟨main_eq h _,ep.trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (turn_neg i))⟩
  · intro y hy
    obtain ⟨c,hc,ep,ek⟩ := value 0
    obtain ⟨d,hd,fp,fk⟩ := value (halfA 1)
    simp only [turn0,Complex.one_im,Complex.one_re,mul_zero,mul_one] at ep ek
    simp only [turn_half,Complex.neg_im,Complex.neg_re,Complex.one_im,Complex.one_re,
      neg_zero,mul_zero,mul_neg,mul_one] at fp fk
    have h0 : L 0 ∈ belt (belt t r) p := ⟨main_eq h _,ep⟩
    have h1 : L (halfA 1) ∈ belt (belt t r) p := ⟨main_eq h _,fp⟩
    rcases h.unitK y hy with he|he
    · left
      apply h.unique _ hy _ h0
      rcases h.unitK _ h0 with z|z <;> linarith
    · right
      apply h.unique _ hy _ h1
      rcases h.unitK _ h1 with z|z <;> linarith

def geometry (h : Model g s t r p k) : Chart s t g r p Torus Circle where
  compact := h.cs
  cg := h.cg
  cut := h.polar
  f := mainBand h
  cf := h.cont.comp pair_cont
  fs := fun x => h.belongs (pair x)
  eq := main_eq h
  j := grid
  cj := grid_cont
  lr := lr
  bt := bt
  lo := armL h
  hi := armR h
  d := circle_v2
  path₁ := circle_path h (grid ∘ bottom) (grid_cont.comp cbottom) (congrFun lr 0)
    (by intro i; simp [lateral,pair,grid,bottom,turn0])
    (by intro i; simp [axial,pair,grid,bottom,turn0])
  path₂ := circle_path h (grid ∘ left) (grid_cont.comp cleft) (congrFun bt 0)
    (by intro i; simp [lateral,pair,grid,left,turn0])
    (by intro i; simp [axial,pair,grid,left,turn0])
end HopfPair
end ReLU53Work
end

/- The two concrete coordinate descriptions give the same Hopf formula. -/
noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
lemma normalize_cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : Pair → V) (hd : ∀ q, d q ≠ 0) (hc : Continuous d) :
    Continuous (fun q => unitize (d q) (hd q)) :=
  ((hc.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hd q))).smul hc).subtype_mk _

def rawF (z : Pair) : Y × ℝ × ℝ :=
  (![z.val.1.im,z.val.2.re,-z.val.2.im],z.val.1.re,0)

lemma rawFne (z : Pair) : rawF z ≠ 0 := by
  intro e
  have a : z.val.1.re = 0 := congrArg (fun p => p.2.1) e
  have b : z.val.1.im = 0 := congrArg (fun p => p.1 0) e
  have c : z.val.2.re = 0 := congrArg (fun p => p.1 1) e
  have d : -z.val.2.im = 0 := congrArg (fun p => p.1 2) e
  exact z.property (Prod.ext (Complex.ext a b) (Complex.ext c (neg_eq_zero.mp d)))

def paramF (z : Pair) := unitize (rawF z) (rawFne z)

lemma paramFc : Continuous paramF := by
  apply normalize_cont rawF rawFne
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  · fun_prop

def fh (w : S3) := w.val.imK
def fp (w : S3) := w.val.imI
def fk (w : S3) := w.val.imJ

lemma height_eq (z : Pair) :
    height z = z.val.1.re ^ 2 + z.val.1.im ^ 2 - z.val.2.re ^ 2 - z.val.2.im ^ 2 := by
  simp only [height,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma evalF (z : Pair) : ∃ c : ℝ, 0 < c ∧
    fh (f₃ (paramF z)) = c * height z ∧ fp (f₃ (paramF z)) = c * lateral z ∧
    fk (f₃ (paramF z)) = c * axial z := by
  let m := ‖rawF z‖⁻¹
  let n := ‖(firstMap (paramF z)).val‖⁻¹
  have hm : 0 < m := inv_pos.mpr (norm_pos_iff.mpr (rawFne z))
  have hn : 0 < n := inv_pos.mpr (norm_pos_iff.mpr (firstMap (paramF z)).property)
  refine ⟨n*m^2,by positivity,?_,?_,?_⟩
  · change n * ((m*z.val.1.re)^2 + (m*z.val.1.im)^2 - (m*z.val.2.re)^2 -
      (m*(-z.val.2.im))^2) = _
    rw [height_eq]
    ring
  · change n * (2*(m*z.val.1.im*(m*z.val.2.re) - m*z.val.1.re*(m*(-z.val.2.im)))) = _
    unfold lateral
    ring
  · change n * (2*(m*z.val.1.re*(m*z.val.2.re) + m*z.val.1.im*(m*(-z.val.2.im)))) = _
    unfold axial
    ring

lemma meridianF : Round (belt (belt univ h₁) fh) fp := by
  have e : belt (belt univ h₁) fh =
      slice (LinearMap.ker reL.toLinearMap ⊓ LinearMap.ker k₃.toLinearMap) := by
    ext x
    change ((x ∈ (univ : Set S3) ∧ reL x.val = 0) ∧ k₃ x.val = 0) ↔
      (reL x.val = 0 ∧ k₃ x.val = 0)
    simp
  rw [e]
  exact makeRound _ k₁ (⟨0,1,0,0⟩ : ℍ) ⟨rfl,rfl⟩ (show (0:ℝ) < 1 from zero_lt_one)

def modelF : Model f₃ (belt univ y₁) (belt univ h₁) fh fp fk where
  cs := isCompact_univ.inter_right (isClosed_eq y_round.cut.cont continuous_const)
  cg := cf₃
  polar := round_belt reL k₃ (⟨0,0,0,1⟩ : ℍ) rfl (show (0:ℝ) < 1 from zero_lt_one)
  meridian := meridianF
  param := paramF
  cont := paramFc
  belongs := by
    intro z
    exact ⟨mem_univ _,show ‖rawF z‖⁻¹ * (0:ℝ) = 0 from mul_zero _⟩
  inside := by
    intro z
    exact ⟨mem_univ _,show ‖(firstMap (paramF z)).val‖⁻¹ * (‖rawF z‖⁻¹ * 0) = 0 by
      rw [mul_zero,mul_zero]⟩
  scalar := evalF
  unique := by
    intro x hx y hy e
    have ex : x.val.re = 0 := hx.1.1.2
    have ey : y.val.re = 0 := hy.1.1.2
    exact Subtype.ext (Quaternion.ext _ _ (ex.trans ey.symm)
      ((show fp x = 0 from hx.2).trans (show fp y = 0 from hy.2).symm) e
      ((show fh x = 0 from hx.1.2).trans (show fh y = 0 from hy.1.2).symm))
  unitK := by
    intro x hx
    have h := Quaternion.normSq_eq_norm_mul_self x.val
    have h0 : x.val.re = 0 := hx.1.1.2
    have h1 : x.val.imI = 0 := hx.2
    have h2 : x.val.imK = 0 := hx.1.2
    rw [Quaternion.normSq_def',h0,h1,h2,length_one] at h
    change x.val.imJ = 1 ∨ x.val.imJ = -1
    rw [← sub_eq_zero,← add_eq_zero_iff_eq_neg,← mul_eq_zero]
    linarith

theorem baseF_proved : BaseF := (geometry modelF).test
end HopfPair
end ReLU53Work
end

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo
namespace HopfPair
def rawG (z : Pair) : X × ℝ :=
  (![z.val.1.re,z.val.1.im,z.val.2.re,-z.val.2.im,0],0)

lemma rawGne (z : Pair) : rawG z ≠ 0 := by
  intro e
  have a : z.val.1.re = 0 := congrArg (fun p => p.1 0) e
  have b : z.val.1.im = 0 := congrArg (fun p => p.1 1) e
  have c : z.val.2.re = 0 := congrArg (fun p => p.1 2) e
  have d : -z.val.2.im = 0 := congrArg (fun p => p.1 3) e
  exact z.property (Prod.ext (Complex.ext a b) (Complex.ext c (neg_eq_zero.mp d)))

def paramG (z : Pair) := unitize (rawG z) (rawGne z)

lemma paramGc : Continuous paramG := by
  apply normalize_cont rawG rawGne
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  · fun_prop

def gh (w : Shell) := w.val.1 2
def gp (w : Shell) := w.val.1 0
def gk (w : Shell) := w.val.1 1

lemma evalG (z : Pair) : ∃ c : ℝ, 0 < c ∧
    gh (secondMap (paramG z)) = c * height z ∧ gp (secondMap (paramG z)) = c * lateral z ∧
    gk (secondMap (paramG z)) = c * axial z := by
  let m := ‖rawG z‖⁻¹
  let n := ‖(g (paramG z)).val‖⁻¹
  have hm : 0 < m := inv_pos.mpr (norm_pos_iff.mpr (rawGne z))
  have hn : 0 < n := inv_pos.mpr (norm_pos_iff.mpr (g (paramG z)).property)
  refine ⟨n*m^2,by positivity,?_,?_,?_⟩
  · change n * ((m*z.val.1.re)^2 + (m*z.val.1.im)^2 - (m*z.val.2.re)^2 -
      (m*(-z.val.2.im))^2) = _
    rw [height_eq]
    ring
  · change n * (2*(m*z.val.1.im*(m*z.val.2.re) - m*z.val.1.re*(m*(-z.val.2.im)))) = _
    unfold lateral
    ring
  · change n * (2*(m*z.val.1.re*(m*z.val.2.re) + m*z.val.1.im*(m*(-z.val.2.im)))) = _
    unfold axial
    ring

def projB (j : Fin 3) : (Y × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (ContinuousLinearMap.fst ℝ Y (ℝ × ℝ))

def cutSub := LinearMap.ker capB.toLinearMap ⊓ LinearMap.ker baseB.toLinearMap

lemma sliceG_eq : belt (belt univ y₁) y₂ = slice cutSub := by
  ext x
  change ((x ∈ (univ : Set Shell) ∧ capB x.val = 0) ∧ baseB x.val = 0) ↔
    (capB x.val = 0 ∧ baseB x.val = 0)
  simp

lemma polarG : Round (belt (belt univ y₁) y₂) gh := by
  rw [sliceG_eq]
  exact makeRound _ (projB 2) (![0,0,1],0,0) ⟨rfl,rfl⟩ (show (0:ℝ) < 1 from zero_lt_one)

lemma meridianG : Round (belt (belt (belt univ y₁) y₂) gh) gp := by
  rw [sliceG_eq]
  change Round (slice (cutSub ⊓ LinearMap.ker (projB 2).toLinearMap)) gp
  exact makeRound _ (projB 0) (![1,0,0],0,0) ⟨⟨rfl,rfl⟩,rfl⟩ (show (0:ℝ) < 1 from zero_lt_one)

lemma norm_axis (x : Y) (h0 : x 0 = 0) (h2 : x 2 = 0) : ‖x‖ = |x 1| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_)
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x (1 : Fin 3))
  intro i
  fin_cases i <;> simp [h0,h2]

def modelG : Model secondMap (belt (belt univ z₁) z₂) (belt (belt univ y₁) y₂) gh gp gk where
  cs := (isCompact_univ.inter_right (isClosed_eq z_round.cut.cont continuous_const)).inter_right
    (isClosed_eq sliceG'.u.cont continuous_const)
  cg := second_cont
  polar := polarG
  meridian := meridianG
  param := paramG
  cont := paramGc
  belongs := by
    intro z
    have e := mul_zero (‖rawG z‖⁻¹)
    exact ⟨⟨mem_univ _,e⟩,e⟩
  inside := by
    intro z
    have e : ‖(g (paramG z)).val‖⁻¹ * (‖rawG z‖⁻¹ * (0:ℝ)) = 0 := by rw [mul_zero,mul_zero]
    exact ⟨⟨mem_univ _,e⟩,e⟩
  scalar := evalG
  unique := by
    intro x hx y hy e
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext
      ((show y₂ x = 0 from hx.1.1.2).trans (show y₂ y = 0 from hy.1.1.2).symm)
      ((show y₁ x = 0 from hx.1.1.1.2).trans (show y₁ y = 0 from hy.1.1.1.2).symm))
    funext i
    fin_cases i
    · exact (show gp x = 0 from hx.2).trans (show gp y = 0 from hy.2).symm
    · exact e
    · exact (show gh x = 0 from hx.1.2).trans (show gh y = 0 from hy.1.2).symm
  unitK := by
    intro x hx
    have h := length_one x
    have hz : x.val.2 = 0 := Prod.ext (show y₂ x = 0 from hx.1.1.2)
      (show y₁ x = 0 from hx.1.1.1.2)
    rw [Prod.norm_def,hz,norm_zero,max_eq_left (norm_nonneg _),
      norm_axis _ hx.2 hx.1.2] at h
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h

theorem baseG_proved : BaseG := (geometry modelG).test

theorem single_obstruction : SingleObstruction := single_of_hopf baseF_proved baseG_proved

end HopfPair
end ReLU53Work
end

noncomputable section
open Set Topology
open scoped Quaternion unitInterval
namespace ReLU53Work
open Clutch ModTwo


theorem polynomial_obstruction : PolynomialObstruction :=
  Clutch.polynomial_of_single HopfPair.single_obstruction

end ReLU53Work
end

theorem OMA.solution : OMA.R_g_relu_minimal_width_5_3_R2.H1 := by
  exact ReLU53Work.h1_of_polynomial ReLU53Work.polynomial_obstruction

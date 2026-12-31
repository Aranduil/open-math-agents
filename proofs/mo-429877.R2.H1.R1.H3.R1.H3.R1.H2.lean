import OMAReductions.R_mo_429877_R2_H1_R1_H3_R1_H3_R1

-- Step mo-429877.R2.H1.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-429877.R2.H1.R1.H3.R1.H3.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9b9d523ed5f0b27c998bf580094ea79451b4c873/proofs/mo-76372.R2.H1.R1.H3.R1.H3.R1.H2.lean
-- Revision: 9b9d523ed5f0b27c998bf580094ea79451b4c873 (Git blob ca7b28621bc13cb6f7116534f784fea7af5d6eb1)
-- Credit: @huurou (port only: retargeted the import and the H2 reference in OMA.solution)

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
public structure Scene where
  o : Plane
  t : Plane
  w : Plane
  a : Plane
  b : Plane
  r : Plane
  u : Plane
  v : Plane
  p : Plane
namespace Scene
variable (g : Scene)
public def wa := perim3 g.o g.a g.t
public def wb := perim3 g.o g.b g.t
public def wr := perim3 g.o g.r g.t
public structure Good (h d : ℝ) : Prop where
  dist_ot_le : dist g.o g.t ≤ 5
  dist_wt : dist g.w g.t = 5
  dist_wa : dist g.w g.a = 3
  dist_wb : dist g.w g.b = 4
  dist_ab : dist g.a g.b = 1
  dist_bt : dist g.b g.t = 1
  dist_at : dist g.a g.t = 2
  spine : dist g.o g.u + dist g.u g.v + dist g.v g.t = dist g.o g.t
  port_a : dist g.a g.u ≤ 10 * h
  port_b : dist g.b g.v ≤ 10 * h
  work : dist g.o g.a + dist g.a g.r + dist g.r g.b + dist g.b g.t
    ≤ dist g.o g.t + 100 * h^2
  split : dist g.o g.r + dist g.r g.b = dist g.o g.b
  gap : g.wr + d * h^2 ≤ g.wb
  detour : dist g.a g.r + dist g.r g.t ≤ 2 + 50 * d^2 * h^2
  op : 1 ≤ dist g.o g.p
  rough : dist g.o g.p + dist g.p g.t = dist g.o g.t
  rough_fee : dist g.w g.o + dist g.o g.p + dist g.p g.a ≤ 3 + 300 * h^2
theorem chord_le_wa : dist g.o g.t ≤ g.wa := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.a g.t]
theorem chord_le_wb : dist g.o g.t ≤ g.wb := by
  unfold wb perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.b g.t]
theorem chord_le_wr : dist g.o g.t ≤ g.wr := by
  unfold wr perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.r g.t]
variable {g} {h d : ℝ}
theorem Good.wb_le_wa (H : g.Good h d) : g.wb ≤ g.wa := by
  unfold wa wb perim3
  linarith only [H.dist_ab, H.dist_at, H.dist_bt, dist_triangle g.o g.a g.b]
theorem Good.wa_le (H : g.Good h d) : g.wa ≤ dist g.o g.t + 50 * h^2 := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.a g.r g.b, H.dist_ab, H.dist_bt, H.dist_at, H.work]
theorem Good.rough_fee_b (H : g.Good h d) :
    dist g.w g.o + dist g.o g.p + dist g.p g.b ≤ 4 + 300 * h^2 := by
  linarith only [H.rough_fee, H.dist_ab, dist_triangle g.p g.a g.b]
private def pt (x y : ℝ) : Plane := !₂[x,y]
private def secant (t : ℝ) : ℝ := √(1 + t^2)
private theorem secant_bounds (t : ℝ) :
    1 ≤ secant t ∧ secant t ≤ 1 + t^2 / 2 := by
  unfold secant
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · linarith only [sq_nonneg t]
  · linarith only [sq_nonneg (t^2)]
private theorem dist_pt {x y u v : ℝ} :
    dist (pt x y) (pt u v) = √((x - u)^2 + (y - v)^2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
private theorem flat {x y z : ℝ} (hz : 0 ≤ z) (hx : y - x = z) :
    dist (pt x 0) (pt y 0) = z := by
  rw [dist_comm, dist_pt, hx, sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq hz]
private theorem slope_dist {x y u v L t : ℝ} (hL : 0 ≤ L)
    (he : (x - u)^2 + (y - v)^2 = L^2 * (1 + t^2)) :
    dist (pt x y) (pt u v) = L * secant t := by
  rw [dist_pt, he, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  rfl
private theorem cap_dist {x y u v L e : ℝ} (hL : 1/2 ≤ L) (he : 0 ≤ e)
    (heq : (x - u)^2 + (y - v)^2 = L^2 + e) :
    dist (pt x y) (pt u v) ≤ L + e := by
  rw [dist_pt, heq]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [hL, he], by
    linarith only [mul_le_mul_of_nonneg_right hL he, sq_nonneg e]⟩
private theorem port_dist (hh : 0 ≤ h) {x c : ℝ}
    (hc : c^2 ≤ 100) :
    dist (pt x 0) (pt x (c * h)) ≤ 10 * h := by
  rw [dist_pt]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h)]⟩
private theorem secant_four (hh2 : h^2 ≤ 1/100) :
    1 + 4 * h^2 ≤ secant (4*h) := by
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg h, mul_le_mul_of_nonneg_right hh2 (sq_nonneg h)]
set_option maxHeartbeats 800000 in
theorem exists_good (hh : 0 ≤ h) (hh' : h ≤ 1/10)
    (hd : 0 ≤ d) (hd' : d ≤ 1/10) : ∃ g : Scene, g.Good h d := by
  let g : Scene := {
    o := pt 0 (-12*h)
    t := pt 4 0
    w := pt (-1) 0
    a := pt 2 0
    b := pt 3 0
    r := pt (3-d) (-4*d*h)
    u := pt 2 (-6*h)
    v := pt 3 (-3*h)
    p := pt 1 (-9*h)
  }
  have ot : dist g.o g.t = 4 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ou : dist g.o g.u = 2 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have uv : dist g.u g.v = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have vt : dist g.v g.t = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have op : dist g.o g.p = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have pt' : dist g.p g.t = 3 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ob : dist g.o g.b = 3 * secant (4*h) := slope_dist (by norm_num) (by ring)
  have orb : dist g.o g.r = (3-d) * secant (4*h) :=
    slope_dist (by linarith only [hd']) (by ring)
  have rb : dist g.r g.b = d * secant (4*h) := slope_dist hd (by ring)
  have oa : dist g.o g.a = 2 * secant (6*h) := slope_dist (by norm_num) (by ring)
  have ar : dist g.a g.r ≤ 1 - d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd']) (by positivity) (by ring)
  have rt : dist g.r g.t ≤ 1 + d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd]) (by positivity) (by ring)
  have wo : dist g.w g.o = 1 * secant (12*h) := slope_dist (by norm_num) (by ring)
  have pa : dist g.p g.a = 1 * secant (9*h) := slope_dist (by norm_num) (by ring)
  have bt : dist g.b g.t = 1 := flat (by norm_num) (by ring)
  obtain ⟨h3, h3'⟩ := secant_bounds (3*h)
  have hn := sq_nonneg h
  have hh2 : h^2 ≤ 1/100 := by nlinarith only [hh, hh']
  have dh₁ := mul_nonneg hd hn
  have dh₂ := mul_le_mul_of_nonneg_right hd' hn
  have dh₃ := mul_le_mul_of_nonneg_right hd' dh₁
  refine ⟨g, {
    dist_ot_le := ?_
    dist_wt := flat (by norm_num) (by ring)
    dist_wa := flat (by norm_num) (by ring)
    dist_wb := flat (by norm_num) (by ring)
    dist_ab := flat (by norm_num) (by ring)
    dist_bt := bt
    dist_at := flat (by norm_num) (by ring)
    spine := by rw [ou, uv, vt, ot]; ring
    port_a := port_dist hh (by norm_num)
    port_b := port_dist hh (by norm_num)
    work := ?_
    split := by rw [orb, rb, ob]; ring
    gap := ?_
    detour := ?_
    op := by rw [op, one_mul]; exact h3
    rough := by rw [op, pt', ot]; ring
    rough_fee := ?_
  }⟩
  · linarith only [ot, h3', hh2]
  · rw [oa, rb, ot, bt]
    linarith only [h3, (secant_bounds (6*h)).2, ar,
      mul_le_mul_of_nonneg_left (secant_bounds (4*h)).2 hd, hn, dh₂, dh₃]
  · unfold wr wb perim3
    rw [orb, ob, bt]
    linarith only [mul_le_mul_of_nonneg_left (secant_four hh2) hd, rt, dh₁, dh₃]
  · linarith only [ar, rt, mul_nonneg (sq_nonneg d) hn]
  · rw [wo, op, pa]
    linarith only [(secant_bounds (12*h)).2, h3', (secant_bounds (9*h)).2, hn]
end Scene
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.View ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
variable {X Y Z : Type}
public structure View (X : Type) where
  ok : X → Prop
  rel : Plane → X → X → Prop
namespace View
variable {V W U : View X} {s t : Plane}
public def original (L : Layout Plane X) : View X := ⟨fun _ => True, L.rel⟩
public def Has (V : View X) (s : Plane) (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, V.ok x → V.ok y → V.rel s x y → f x = f y
public structure More (W V : View X) : Prop where
  ok ⦃x⦄ : W.ok x → V.ok x
  rel ⦃s x y⦄ : W.rel s x y → V.rel s x y
theorem More.refl (V : View X) : V.More V :=
  ⟨fun _ => id, fun _ _ _ => id⟩
theorem More.trans (w : W.More V) (v : V.More U) : W.More U :=
  ⟨fun _ h => v.ok (w.ok h), fun _ _ _ h => v.rel (w.rel h)⟩
variable {f : X → Y} {g : X → Z}
theorem Has.more (hf : V.Has s f) (w : W.More V) : W.Has s f :=
  fun _ _ hx hy h => hf (w.ok hx) (w.ok hy) (w.rel h)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)
theorem Has.map (hf : V.Has s f) (a : Y → Z) : V.Has s (fun x => a (f x)) :=
  fun _ _ hx hy h => congrArg a (hf hx hy h)
theorem Has.fst {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).1) :=
  hf.map _
theorem Has.snd {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).2) :=
  hf.map _
theorem Has.congr (hf : V.Has s f) {g : X → Y} (h : ∀ x, V.ok x → f x = g x) :
    V.Has s g :=
  fun _ _ hx hy e => (h _ hx).symm.trans ((hf hx hy e).trans (h _ hy))
public def add (V : View X) (M : Layout Plane Y) : View (X × Y) :=
  ⟨fun z => V.ok z.1, fun s x y => V.rel s x.1 y.1 ∧ M.rel s x.2 y.2⟩
theorem Has.up (hf : V.Has s f) {M : Layout Plane Z} :
    (V.add M).Has s (fun x => f x.1) :=
  fun _ _ hx hy h => hf hx hy h.1
theorem has_of_at (V : View X) {M : Layout Plane Y} {a : Y → Z} (ha : M.At s a) :
    (V.add M).Has s (fun x => a x.2) :=
  fun _ _ _ _ h => ha _ _ h.2
theorem has_snd (V : View X) (s : Plane) (Y : Type) :
    (V.add (Layout.atom s Y)).Has s Prod.snd :=
  fun _ _ _ _ h => h.2 rfl
public def assuming (V : View X) (p : X → Prop) : View X :=
  ⟨fun x => V.ok x ∧ p x, V.rel⟩
theorem assuming_more (V : View X) (p : X → Prop) : (V.assuming p).More V :=
  ⟨fun _ h => h.1, fun _ _ _ => id⟩
public def plus (V : View X) (M : Layout Plane Y) (f : X → Y) : View X where
  ok := V.ok
  rel s x y := V.rel s x y ∧ M.rel s (f x) (f y)
theorem plus_more (V : View X) (M : Layout Plane Y) (f : X → Y) :
    (V.plus M f).More V :=
  ⟨fun _ => id, fun _ _ _ h => h.1⟩
theorem plus_has (V : View X) (s : Plane) (f : X → Y) :
    (V.plus (Layout.atom s Y) f).Has s f :=
  fun _ _ _ _ h => h.2 rfl
public structure Model (V : View X) (L : Layout Plane Y) (G : Y → ℂ) (k : Y → X) : Prop where
  ok ⦃y⦄ : G y ≠ 0 → V.ok (k y)
  rel ⦃s x y⦄ : G x ≠ 0 → G y ≠ 0 → L.rel s x y → V.rel s (k x) (k y)
end View
public structure Bill (V : View X) (F : X → ℂ) (p : ℝ) : Prop where
  bound : ∀ ⦃Y⦄ [Finite Y] {L G k} {r : ℝ}, V.Model L G k → TP L G r →
    TP L (fun y : Y => G y * F (k y)) (r + p / Real.log 2)
variable {V W : View X} {F H : X → ℂ} {p q : ℝ}
namespace Bill
theorem mono (h : Bill V F p) (hp : p ≤ q) : Bill V F q := by
  constructor
  intro _ _ _ _ _ _ hk hg
  exact (h.bound hk hg).mono (by gcongr)
theorem congr (h : Bill V F p) (e : ∀ x, V.ok x → F x = H x) : Bill V H p := by
  constructor
  intro _ _ _ G _ _ hk hg
  refine (h.bound hk hg).congr fun y => ?_
  by_cases he : G y = 0
  · rw [he, zero_mul, zero_mul]
  · rw [e _ (hk.ok he)]
theorem pull {U : View Y} (h : Bill V F p) (k : Y → X)
    (ho : ∀ y, U.ok y → V.ok (k y))
    (hr : ∀ s x y, U.ok x → U.ok y → U.rel s x y → V.rel s (k x) (k y)) :
    Bill U (fun y => F (k y)) p := by
  constructor
  intro _ _ _ _ u _ hu hg
  exact h.bound (k := k ∘ u) ⟨fun _ e => ho _ (hu.ok e), fun _ _ _ ex ey e =>
    hr _ _ _ (hu.ok ex) (hu.ok ey) (hu.rel ex ey e)⟩ hg
theorem more (h : Bill V F p) (w : W.More V) : Bill W F p :=
  h.pull id (fun _ h => w.ok h) (fun _ _ _ _ _ h => w.rel h)
theorem constant (V : View X) (a : ℂ) : Bill V (fun _ => a) 0 := by
  constructor
  intro Y _ L _ _ _ _ hg
  rw [zero_div]
  exact hg.mul (TP.const L a)
theorem mul_if (h : Bill V F p) {c : X → Prop} (hc : ∀ x, V.ok x → F x ≠ 0 → c x)
    (h' : Bill (V.assuming c) H q) : Bill V (fun x => F x * H x) (p + q) := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.assuming c).Model L (fun y => G y * F (k y)) k := by
    constructor
    · intro y h
      obtain ⟨hy,hf⟩ := mul_ne_zero_iff.mp h
      exact ⟨hk.ok hy, hc _ (hk.ok hy) hf⟩
    · intro _ _ _ hx hy e
      exact hk.rel (mul_ne_zero_iff.mp hx).1 (mul_ne_zero_iff.mp hy).1 e
  rw [add_div, ← add_assoc]
  exact (h'.bound hm (h.bound hk hg)).congr fun _ => mul_assoc ..
theorem mul (h : Bill V F p) (h' : Bill V H q) : Bill V (fun x => F x * H x) (p + q) :=
  h.mul_if (c := fun _ => True) (by simp) (h'.more (V.assuming_more _))
theorem prod {I : Type*} {s : Finset I} {F : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Bill V (F i) (p i)) :
    Bill V (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact constant _ _
  · rename_i ih
    exact h.1.mul ih
theorem sum [Fintype Y] (M : Layout Plane Y) {F : X → Y → ℂ}
    (h : Bill (V.add M) (fun z => F z.1 z.2) p) :
    Bill V (fun x => ∑ y, F x y) p := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.add M).Model (L.prod M) (fun z => G z.1) (fun z => (k z.1, z.2)) :=
    ⟨fun _ h => hk.ok h, fun _ _ _ hx hy e => ⟨hk.rel hx hy e.1, e.2⟩⟩
  exact (h.bound hm (hg.pull (L.local_fst M))).contract.congr
    fun x => (Finset.mul_sum Finset.univ (F (k x)) (G x)).symm
open scoped Classical
theorem tell [Finite Y] (M : Layout Plane Y) (f : X → Y)
    (h : Bill (V.add M) (fun z => if f z.1 = z.2 then 1 else 0) p)
    (h' : Bill (V.plus M f) F q) :
    Bill V F (p + q) := by
  let := Fintype.ofFinite Y
  refine (sum M (F := fun x y => (if f x = y then 1 else 0) * F x) ?_).congr
    (fun x _ => by simp)
  refine h.mul_if (c := fun z => f z.1 = z.2) (by simp) ?_
  refine h'.pull Prod.fst (fun _ h => h.1) ?_
  intro _ x y hx hy e
  refine ⟨e.1, ?_⟩
  rw [hx.2, hy.2]
  exact e.2
variable {L : Layout Plane X}
private theorem extend (L : Layout Plane X) (M : Layout Plane Y) (c : X → Prop) (f : X → Y)
    (hf : ∀ s x y, c x → c y → L.rel s x y → M.rel s (f x) (f y)) :
    ∃ g, L.Local M g ∧ ∀ x, c x → g x = f x := by
  have (s) (a : L.Leg s) : ∃ y, ∀ x, c x → L.coord s x = a → M.rel s y (f x) := by
    by_cases h : ∃ x, c x ∧ L.coord s x = a
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨f x, fun _ hy e => hf s _ _ hx hy ((L.coord_eq_iff ..).mp e.symm)⟩
    · exact ⟨f a.out, fun _ hy e => (h ⟨_, hy, e⟩).elim⟩
  choose r hr using this
  choose g hg using fun x => M.glue (f x) (fun s => r s (L.coord s x))
  refine ⟨g, ?_, ?_⟩
  · intro s x y e
    apply M.trans (hg x s)
    rw [(L.coord_eq_iff ..).mpr e]
    exact M.symm (hg y s)
  · intro x hx
    exact M.separate fun s => M.trans (hg x s) (hr s _ x hx rfl)
theorem of_tp [Finite X] (h : TP L F (p / Real.log 2)) :
    Bill (View.original L) F p := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g,ha,he⟩ := extend M L (fun y => G y ≠ 0) k (fun _ _ _ hx hy e => hk.rel hx hy e)
  refine (hg.mul (h.pull ha)).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]
theorem tp [Finite X] (h : Bill (View.original L) F p) : TP L F (p / Real.log 2) := by
  have hm : (View.original L).Model L (fun _ => 1) id :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => id⟩
  simpa only [one_mul, id_eq, zero_add] using h.bound hm (TP.const _ _)
theorem of_has {s : Plane} (h : V.Has s F) : Bill V F 0 := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g, ha, he⟩ := extend M (Layout.atom s ℂ) (fun y => G y ≠ 0) (F ∘ k) (by
    rintro _ _ _ hx hy e rfl
    exact h (hk.ok hx) (hk.ok hy) (hk.rel hx hy e))
  rw [zero_div]
  refine (hg.mul ((M.local_atom_iff ..).mp ha).tp).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]; rfl
theorem mul_has (h : Bill V F p) {s : Plane} (g : V.Has s H) :
    Bill V (fun x => F x * H x) p :=
  (h.mul (of_has g)).mono (add_zero _).le
theorem eq [Finite Y] {s t : Plane} {f g : X → Y}
    (hf : V.Has s f) (hg : V.Has t g) :
    Bill V (fun x => if f x = g x then 1 else 0) (dist s t * logCard Y) := by
  have hu : Bill (View.original (Layout.wire s t Y)) (wire Y ℂ) (dist s t * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact tp_wire s t Y
  refine hu.pull (fun x => (f x, g x)) (fun _ _ => trivial) ?_
  intro _ _ _ hx hy e
  constructor
  · rintro rfl
    exact hf hx hy e
  · rintro rfl
    exact hg hx hy e
theorem send [Finite Y] {s : Plane} {f : X → Y}
    (hf : V.Has s f) (t : Plane)
    (k : ∀ W : View X, W.More V → W.Has t f → Bill W F p) :
    Bill V F (dist s t * logCard Y + p) :=
  tell (Layout.atom t Y) f (eq hf.up (V.has_snd t Y))
    (k _ (V.plus_more ..) (V.plus_has ..))
theorem kernel [Finite Y] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → Z → ℂ) :
    Bill V (fun x => H (f x) (g x)) (dist s t * logCard Y) := by
  rw [← add_zero (dist s t * _)]
  exact send hf t fun _ w h => of_has ((h.pair (hg.more w)).map fun z => H z.1 z.2)
theorem factor {I : Type} [Fintype I] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → I → ℂ) (K : Z → I → ℂ) :
    Bill V (fun x => ∑ i, H (f x) i * K (g x) i) (dist s t * logCard I) := by
  refine sum (Layout.atom s I) ?_
  rw [← zero_add (dist s t * _)]
  exact (of_has ((hf.up.pair (V.has_snd s I)).map fun z => H z.1 z.2)).mul
    (kernel (V.has_snd s I) hg.up fun i z => K z i)
theorem check {s : Plane} {c : X → Prop} (hc : V.Has s c)
    (k : ∀ W : View X, W.More V → (∀ x, W.ok x → c x) → Bill W F p) :
    Bill V (fun x => (if c x then 1 else 0) * F x) p :=
  ((of_has (hc.map fun b => if b then 1 else 0)).mul_if (by simp)
    (k _ (V.assuming_more c) (fun _ h => h.2))).mono (zero_add _).le
end Bill
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Run ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
theorem one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (Real.log_le_log (by norm_num) hx)
  rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h]
namespace Shape
variable (P : Shape)
public abbrev Rail := P.X × P.Y
public abbrev Panel :=
  (P.A × P.A × P.A) ×
  (P.B × P.B × P.B) ×
  (P.U × P.U) × (P.Rail × P.Rail)
public def layout (g : Scene) : Layout Plane P.Panel :=
  (Layout.triple g.o g.a g.t P.A).prod <|
  (Layout.triple g.o g.b g.t P.B).prod <|
  (Layout.wire g.o g.t P.U).prod (Layout.wire g.w g.t P.Rail)
public def goal : P.Panel → ℂ :=
  tmul (triple P.A ℂ) (tmul (triple P.B ℂ) (tmul (wire P.U ℂ) (wire P.Rail ℂ)))
public def aim (g : Scene) : ℝ :=
  g.wa * logCard P.A + (g.wb * logCard P.B +
    (dist g.o g.t * logCard P.U + dist g.w g.t * logCard P.Rail))
theorem isTarget (g : Scene) :
    IsTarget (P.layout g) P.goal (P.aim g / Real.log 2) := by
  unfold layout goal aim
  simp only [add_div, mul_div_assoc]
  exact (IsTarget.triple ..).prod <|
    (IsTarget.triple ..).prod ((IsTarget.wire ..).prod (IsTarget.wire ..))
namespace Panel
variable {P} (z : P.Panel)
public def o : P.Msg := (z.1.1, z.2.1.1, z.2.2.1.1)
public def t : P.Msg := (z.1.2.2, z.2.1.2.2, z.2.2.1.2)
public def a : P.A := z.1.2.1
public def b : P.B := z.2.1.2.1
public def w : P.Rail := z.2.2.2.1
public def out : P.Rail := z.2.2.2.2
public def Right : Prop :=
  z.o = z.t ∧ z.w.1 = z.out.1 ∧ z.w.2 = z.out.2 ∧
    z.a = z.o.1 ∧ z.b = z.o.2.1
theorem goal_eq : P.goal z = if z.Right then 1 else 0 := by
  simp only [Right, o, t, a, b, w, out, Prod.mk.injEq]
  unfold goal tmul wire triple
  simp [← ite_and, Prod.ext_iff, eq_comm, and_comm, and_left_comm, and_assoc]
public def Pass : Prop :=
  P.sendA z.a z.w.1 = P.sendA z.t.1 z.out.1 ∧
    P.sendB z.b z.w.2 = P.sendB z.t.2.1 z.out.2
theorem pass (h : z.Right) : z.Pass := by
  rcases h with ⟨ht,hw₁,hw₂,ha,hb⟩
  rw [Pass, hw₁, hw₂, ha, hb, ht]
  exact ⟨rfl,rfl⟩
public def assemble (o t : P.Msg) (a : P.A) (b : P.B) (w out : P.Rail) : P.Panel :=
  ((o.1, a, t.1), (o.2.1, b, t.2.1), (o.2.2, t.2.2), (w, out))
theorem assemble_center : assemble z.o z.t z.a z.b z.w z.out = z := rfl
end Panel
public abbrev Frames := P.A ⊕ P.B ⊕ P.Msg × P.Rail
public abbrev Frame (K : Type) := P.Frames → K
public abbrev Gate (K : Type) := P.Rail → Matrix P.Msg P.Msg K
section
variable {K K' : Type} [CommSemiring K] [CommSemiring K']
public def run (f : P.Frame K) (G : P.Gate K) (z : P.Panel) : K :=
  if z.Pass then
    f (.inl z.a) * f (.inr (.inl z.b)) * f (.inr (.inr (z.t,z.out))) *
      G z.w z.t z.o
  else 0
theorem run_map (σ : K →+* K') (f : P.Frame K) (G : P.Gate K) (z : P.Panel) :
    σ (P.run f G z) = P.run (σ ∘ f) (fun w => (G w).map σ) z := by
  by_cases h : z.Pass <;> simp [run,h]
theorem run_add (f : P.Frame K) (G G' : P.Gate K) :
    P.run f (G + G') = P.run f G + P.run f G' := by
  funext z
  by_cases h : z.Pass <;> simp [run,h,mul_add]
end
open Panel
public abbrev view (g : Scene) := View.original (P.layout g)
theorem has_o (g : Scene) : (P.view g).Has g.o o :=
  fun _ _ _ _ h => Prod.ext (h.1.1 rfl)
    (Prod.ext (h.2.1.1 rfl) (h.2.2.1.1 rfl))
theorem has_t (g : Scene) : (P.view g).Has g.t t :=
  fun _ _ _ _ h => Prod.ext (h.1.2.2 rfl)
    (Prod.ext (h.2.1.2.2 rfl) (h.2.2.1.2 rfl))
theorem has_w (g : Scene) : (P.view g).Has g.w w :=
  fun _ _ _ _ h => h.2.2.2.1 rfl
theorem has_out (g : Scene) : (P.view g).Has g.t out :=
  fun _ _ _ _ h => h.2.2.2.2 rfl
theorem has_a (g : Scene) : (P.view g).Has g.a a :=
  fun _ _ _ _ h => h.1.2.1 rfl
theorem has_b (g : Scene) : (P.view g).Has g.b b :=
  fun _ _ _ _ h => h.2.1.2.1 rfl
theorem supp_layout (g : Scene) :
    (P.layout g).supp ⊆ {g.o, g.t, g.a, g.b, g.w} := by
  rintro s ⟨x, y, h⟩
  contrapose! h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨ho,ht,ha,hb,hw⟩
  simp [layout, Layout.triple, Layout.wire, ho,ht,ha,hb,hw]
public def eps (s : ℕ) : ℝ := (s : ℝ) ^ (-30 : ℤ)
public def delta (s : ℕ) : ℝ := ((s : ℝ)^3)⁻¹
public def h : ℝ := (√P.N)⁻¹
public structure Regime (g : Scene) (s n : ℕ) : Prop
    extends P.Valid s n, g.Good P.h (delta s) where
  large : 1000000 ≤ (s : ℝ)
variable {g : Scene} {s n : ℕ}
theorem eps_eq : eps s = ((s : ℝ)^30)⁻¹ := by
  rw [eps, zpow_neg, zpow_ofNat]
theorem eps_nonneg : 0 ≤ eps s := by rw [eps_eq]; positivity
private theorem ten_le_sqrt (h : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    10 ≤ √P.N := by
  have hs' : (1 : ℝ) ≤ s := by linarith
  apply Real.le_sqrt_of_sq_le
  calc
    10 ^ 2 ≤ (s : ℝ)^1 := by linarith
    _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ hs' (by decide)
    _ ≤ P.N := h.size
theorem h_nonneg : 0 ≤ P.h := by unfold h; positivity
theorem valid_h_le (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    P.h ≤ 1 / 10 := by
  rw [h, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (P.ten_le_sqrt H hs)
theorem delta_nonneg : 0 ≤ delta s := by unfold delta; positivity
theorem delta_le (hs : 1000000 ≤ (s : ℝ)) : delta s ≤ 1/10 := by
  rw [delta, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hs' : (2+1:ℝ) ≤ s := by linarith
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs' _)
theorem exists_regime (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    ∃ g : Scene, P.Regime g s n := by
  obtain ⟨g,hg⟩ := Scene.exists_good P.h_nonneg (P.valid_h_le H hs) delta_nonneg (delta_le hs)
  exact ⟨g, H, hg, hs⟩
theorem logCard_msg : logCard P.Msg = P.N + logCard P.U := by
  rw [logCard_prod, logCard_prod, N, add_assoc]
theorem logCard_panel :
    logCard P.Panel = 2 * logCard P.Msg + P.N + 2 * logCard P.Rail := by
  simp only [Panel, Msg, Rail, logCard_prod, N]
  ring
theorem N_le_msg : P.N ≤ logCard P.Msg := by
  rw [P.logCard_msg]
  exact le_add_of_nonneg_right (logCard_nonneg _)
variable {P} (R : P.Regime g s n)
include R
namespace Regime
theorem one_le : (1 : ℝ) ≤ s := by linarith only [R.large]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le R.one_le
theorem h_le : P.h ≤ 1/10 := P.valid_h_le R.toValid R.large
theorem N_pos : 0 < P.N := (pow_pos R.pos _).trans_le R.size
theorem eps_le : eps s ≤ 1 := by
  rw [eps_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ R.one_le)
theorem h_mul : P.h * √P.N = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.mpr R.N_pos).ne'
theorem sq_mul : P.h^2 * P.N = 1 := by
  rw [← Real.sq_sqrt R.N_pos.le, ← mul_pow, R.h_mul, one_pow]
theorem rail_bound : logCard P.Rail ≤ 10 * P.N := by
  rw [logCard_prod]
  exact R.rails
theorem panel_bound : logCard P.Panel ≤ 23 * logCard P.Msg := by
  linarith only [P.logCard_panel, P.N_le_msg, R.rail_bound]
theorem aim_eq : P.aim g =
    5 * logCard P.Rail + dist g.o g.t * logCard P.Msg +
      (g.wa - dist g.o g.t) * logCard P.A + (g.wb - dist g.o g.t) * logCard P.B := by
  rw [aim, R.dist_wt, P.logCard_msg, N]
  ring
theorem le_aim : 5 * logCard P.Rail + dist g.o g.t * logCard P.Msg ≤ P.aim g := by
  rw [R.aim_eq]
  have ha := mul_nonneg (sub_nonneg.mpr g.chord_le_wa) (logCard_nonneg P.A)
  have hb := mul_nonneg (sub_nonneg.mpr g.chord_le_wb) (logCard_nonneg P.B)
  linarith only [ha,hb]
theorem expensive (F : P.Panel → ℂ) :
    Bill (P.view g) F (P.aim g + 2 * P.N) := by
  apply Bill.mono
  · apply Bill.send (P.has_o g) g.t
    intro _ i ho
    apply Bill.send ((P.has_w g).more i) g.t
    intro _ j hw
    apply Bill.send ((P.has_a g).more (j.trans i)) g.t
    intro _ k ha
    apply Bill.send ((P.has_b g).more (k.trans (j.trans i))) g.t
    intro _ l hb
    have LK := l.trans k
    have LKJ := LK.trans j
    have all := LKJ.trans i
    exact Bill.of_has
      (((ho.more LKJ).pair (((P.has_t g).more all).pair
        ((ha.more l).pair (hb.pair ((hw.more LK).pair ((P.has_out g).more all)))))).map
        fun z => F (assemble z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2))
  · rw [R.dist_wt, R.dist_at, R.dist_bt, N]
    linarith only [R.le_aim, logCard_nonneg P.B]
theorem finish {q : ℝ} {U : View P.Panel} (u : U.More (P.view g))
    (hx : U.Has g.a (fun z => z.w.1)) (hy : U.Has g.b (fun z => z.w.2))
    (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : Bill U (fun z => G z.w z.t z.o) q) :
    Bill U (P.run f G) (2 * logCard P.X + logCard P.Y + 3 * eps s + q) := by
  have ha := (P.has_a g).more u
  have hb := (P.has_b g).more u
  have ht := (P.has_t g).more u
  have hw := (P.has_out g).more u
  let sA (z : P.A × P.X) := P.sendA z.1 z.2
  let sB (z : P.B × P.Y) := P.sendB z.1 z.2
  have hA := Bill.eq ((ha.pair hx).map sA) ((ht.fst.pair hw.fst).map sA)
  have hB := Bill.eq ((hb.pair hy).map sB) ((ht.snd.fst.pair hw.snd).map sB)
  have h := ((hA.mul hB).mul_has (ha.map fun a => f (.inl a))).mul_has
    (hb.map fun b => f (.inr (.inl b)))
  refine (((h.mul_has ((ht.pair hw).map fun z => f (.inr (.inr z)))).mul hcore).congr ?_).mono ?_
  · intro z _
    simp [run, Pass, sA, sB, ite_mul, ← ite_and, and_comm]; congr 1
  · rw [R.dist_at, R.dist_bt, eps]
    linarith only [R.returnA, R.returnB]
theorem direct {q : ℝ} (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : ∀ U : View P.Panel, U.Has g.o o → U.Has g.t t →
      U.Has g.a (fun z => z.w.1) → U.Has g.b (fun z => z.w.2) →
      Bill U (fun z => G z.w z.t z.o) q) :
    Bill (P.view g) (P.run f G) (5 * logCard P.Rail + 3 * eps s + q) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g).fst g.a
    intro _ i hx
    apply Bill.send ((P.has_w g).snd.more i) g.b
    intro _ j hy
    exact R.finish (j.trans i) (hx.more j) hy _ _
      (hcore _ ((P.has_o g).more (j.trans i)) ((P.has_t g).more (j.trans i)) (hx.more j) hy)
  · rw [R.dist_wa, R.dist_wb, show logCard P.Rail = _ from logCard_prod _ _]
    exact le_of_eq (by ring)
private theorem rough_factor {I : Type} [Fintype I]
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w))
      (P.aim g + 4000 + dist g.o g.p * (logCard I - logCard P.Msg)) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g) g.o
    intro _ j wo
    apply Bill.send wo g.p
    intro U k wp
    have core : Bill U (fun z => (A z.w * B z.w) z.t z.o)
        (dist g.t g.p * logCard P.Msg + dist g.p g.o * logCard I) := by
      refine Bill.send ((P.has_t g).more (k.trans j)) g.p fun _ i tp => ?_
      exact Bill.factor (tp.pair (wp.more i))
        ((((P.has_o g).more j).pair wo).more (i.trans k))
        (fun z i => A z.2 z.1 i) (fun z i => B z.2 i z.1)
    apply Bill.send wp.fst g.a
    intro _ u hx
    apply Bill.send (wp.snd.more u) g.b
    intro _ v hy
    exact R.finish ((v.trans u).trans (k.trans j)) (hx.more v) hy _ _ (core.more (v.trans u))
  · rw [dist_comm g.t, dist_comm g.p g.o]
    have hc := R.le_aim
    have hr := mul_le_mul_of_nonneg_left R.rail_bound (sq_nonneg P.h)
    rw [← R.rough] at hc
    rw [show logCard P.Rail = _ from logCard_prod _ _] at hc hr ⊢
    linarith only [mul_le_mul_of_nonneg_right R.rough_fee (logCard_nonneg P.X),
      mul_le_mul_of_nonneg_right R.toGood.rough_fee_b (logCard_nonneg P.Y),
      hc, hr, R.sq_mul, R.eps_le]
theorem crude (f : P.Frame ℂ) (G : P.Gate ℂ) :
    Bill (P.view g) (P.run f G) (P.aim g + 4000) := by
  simpa using R.rough_factor f G (fun _ => 1)
theorem rough_drop {I : Type} [Fintype I]
    (tiny : logCard I ≤ logCard P.Msg - 50000 * Real.log s)
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w)) (P.aim g - 10000 * Real.log s) := by
  refine (R.rough_factor f A B).mono ?_
  have hlog : 1 ≤ Real.log s := one_le_log (by linarith only [R.large])
  have ht : logCard I - logCard P.Msg ≤ 0 := by linarith only [hlog, tiny]
  linarith only [mul_le_mul_of_nonpos_right R.op ht, hlog, tiny]
theorem rank_tiny {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg - 50000 * Real.log s := by
  have hs := R.pos
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := P.Msg))
  rw [logCard_fin]
  rcases Nat.eq_zero_or_pos ⌊r⌋₊ with h0|hp
  · rw [h0, Nat.cast_zero, Real.log_zero, sub_nonneg]
    calc
      50000 * Real.log s ≤ (s : ℝ) * s := by
        gcongr
        · linarith only [R.large]
        · linarith only [Real.log_le_sub_one_of_pos hs]
      _ = _ ^ 2 := (pow_two _).symm
      _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ R.one_le (by decide)
      _ ≤ _ := R.size.trans P.N_le_msg
  · have k := Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.floor_le hr).trans h)
    rw [Real.log_mul (by positivity) hm.ne', Real.log_zpow] at k
    push_cast at k
    rw [logCard]
    linarith only [k]
theorem absorb {c : ℝ} (hc : c ≤ 1000000) {a b : ℤ} (e : a < b) :
    c * (s : ℝ)^a ≤ (s : ℝ)^b := by
  calc
    _ ≤ (s : ℝ)^1 * (s : ℝ)^a :=
      mul_le_mul_of_nonneg_right (by simpa using hc.trans R.large) (by positivity)
    _ = (s : ℝ)^(1+a) := by rw [zpow_add₀ R.pos.ne', zpow_one, pow_one]
    _ ≤ _ := zpow_le_zpow_right₀ R.one_le (by omega)
omit R in
private theorem exp_neg_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x/2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by nlinarith only [hx,h]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp x) (by linarith only [h]))
private theorem merge_exp :
    Real.exp (-( (s : ℝ)^(-7 : ℤ) / 100)) +
      Real.exp (-(10000 * Real.log s / 100)) ≤
        Real.exp (-( (s : ℝ)^(-8 : ℤ) / 100)) := by
  have hs := R.pos
  have h0 : (s : ℝ)^(-7 : ℤ) ≤ 1 := (zpow_le_zpow_right₀ R.one_le
    (by decide : (-7:ℤ) ≤ 0)).trans_eq (zpow_zero _)
  have h1 := exp_neg_bound (x := (s : ℝ)^(-7 : ℤ) / 100)
    (by positivity) (by linarith only [h0])
  have h2 : -(10000 * Real.log s / 100) = Real.log ((s : ℝ)^(-100 : ℤ)) := by
    rw [Real.log_zpow]
    push_cast
    ring
  rw [h2, Real.exp_log (by positivity)]
  linarith only [h1, Real.add_one_le_exp (-( (s : ℝ)^(-8 : ℤ) / 100)),
    R.absorb (c := 400) (by norm_num) (by decide : (-100:ℤ) < -7),
    R.absorb (c := 4) (by norm_num) (by decide : (-8:ℤ) < -7)]
omit R in
private theorem pulled (w d : ℝ) :
    (2 : ℝ)^(((w - d) / Real.log 2) / 100) =
      Real.exp (w/100) * Real.exp (-(d/100)) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp
  ring
theorem merge (hw : Width (P.layout g).supp 100) {F H : P.Panel → ℂ}
    (hf : Bill (P.view g) F (P.aim g - (s : ℝ)^(-7 : ℤ)))
    (hh : Bill (P.view g) H (P.aim g - 10000 * Real.log s)) :
    Bill (P.view g) (F + H) (P.aim g - (s : ℝ)^(-8 : ℤ)) := by
  let T (b : Bool) := if b then F else H
  let d (b : Bool) := if b then (s : ℝ)^(-7 : ℤ) else 10000 * Real.log s
  have h (b) : TP (P.layout g) (T b) ((P.aim g - d b) / Real.log 2) := by
    cases b
    · exact hh.tp
    · exact hf.tp
  exact Bill.of_tp ((TP.sum_sharp hw (by norm_num) h (by
    rw [Fintype.sum_bool, pulled, pulled, pulled, ← mul_add]
    exact mul_le_mul_of_nonneg_left R.merge_exp (by positivity))).congr (fun _ => by simp [T]))
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Slip ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public structure Slip (n : ℕ) where
  t : ℕ
  H : ℕ
  [nz_t : NeZero t]
  [nz_H : NeZero H]
  lo : n ≤ t^2 * H
  hi : t^2 * H ≤ n + H
namespace Slip
public noncomputable instance _inst_fa91_nz_t_1 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.t := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_t
public noncomputable instance _inst_fa91_nz_H_2 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_H
public abbrev Digit (n : ℕ) := ZMod n × ZMod n
variable {n : ℕ} (s : Slip n)
public def L := s.t * s.H
public def span := s.L + 3*s.H
public instance : NeZero s.L := by unfold L; infer_instance
public instance : NeZero s.span := ⟨by
  unfold span
  have := NeZero.ne s.L
  omega⟩
public abbrev Coarse := Fin s.t × Fin (s.t^2)
public abbrev Front := s.Coarse × Fin s.span
public abbrev Last := Fin (s.t^2) × Fin (s.t * s.span)
public abbrev Chord := Fin s.H
theorem card_front : Nat.card s.Front = s.t^2 * (s.t * s.span) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring
theorem card_last : Nat.card s.Last = Nat.card s.Front := by
  rw [card_front, Nat.card_prod, Nat.card_fin, Nat.card_fin]
variable [NeZero n]
private def block (x : ZMod n) : Fin s.t :=
  ⟨x.val / s.L, (Nat.div_lt_iff_lt_mul (NeZero.pos s.L)).mpr <| by
    have e : s.t * s.L = s.t^2 * s.H := by unfold L; ring
    exact (x.val_lt.trans_le s.lo).trans_eq e.symm⟩
private def low (x : ZMod n) : Fin s.L :=
  ⟨x.val % s.L, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem block_low (x : ZMod n) :
    (s.L : ZMod n) * (s.block x).val + (s.low x).val = x := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  change ((↑(s.L * (x.val / s.L) + x.val % s.L)) : ZMod n) = x
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
private def key (y : ZMod n) : Fin (s.t^2) :=
  ⟨y.val / s.H, (Nat.div_lt_iff_lt_mul (NeZero.pos s.H)).mpr (y.val_lt.trans_le s.lo)⟩
private def lo₂ (y : ZMod n) : Fin s.H :=
  ⟨y.val % s.H, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem key_lo (y : ZMod n) :
    (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val = y := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  exact Eq.trans (congrArg _ (Nat.div_add_mod _ _)) (ZMod.natCast_zmod_val _)
private def shift (k : Fin (s.t^2)) (b : ZMod n) : ℕ :=
  (s.lo₂ b).val +
    if s.t^2 ≤ k.val + (s.key b).val then s.t^2 * s.H - n else 0
private theorem shift_lt (k : Fin (s.t^2)) (b : ZMod n) :
    s.shift k b < 2*s.H := by
  have h := s.hi
  unfold shift
  split <;> omega
private theorem shifted (y b : ZMod n) :
    (s.H : ZMod n) * (s.key y + s.key b).val + (s.lo₂ y).val + s.shift (s.key y) b =
      y + b := by
  calc
    _ = (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val +
        ((s.H : ZMod n) * (s.key b).val + (s.lo₂ b).val) := by
      rw [shift, Fin.val_add_eq_ite]
      split
      · rename_i h
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_sub s.lo,
          ZMod.natCast_self, Nat.cast_mul]
        ring
      · rw [Nat.cast_add, Nat.add_zero]
        ring
    _ = _ := by rw [key_lo, key_lo]
variable (x m : Digit n)
private def coarse : s.Coarse :=
  (s.block (x.1 + m.1), s.key x.2 + s.key m.2)
private def i : Fin s.L := s.low (x.1 + m.1)
public def v : s.Chord := s.lo₂ x.2
private def b : ℕ := s.shift (s.key x.2) m.2
private def u : ℕ :=
  ((s.L : ZMod n) * (s.coarse x m).1.val - m.1).val
private theorem masked_first :
    (s.L : ZMod n) * (s.coarse x m).1.val + (s.i x m).val = x.1 + m.1 :=
  s.block_low _
private theorem unrotate :
    (s.u x m : ZMod n) + (s.i x m).val = x.1 := by
  rw [u, ZMod.natCast_zmod_val, sub_add_eq_add_sub, masked_first, add_sub_cancel_right]
public def oa : s.Front :=
  (s.coarse x m,
    ⟨(s.i x m).val + 3*s.H - ((s.v x).val + s.b x m), by
      exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right (s.i x m).isLt _)⟩)
private theorem oa_eq :
    (s.oa x m).2.val + ((s.v x).val + s.b x m) = (s.i x m).val + 3*s.H := by
  have hb : s.b x m < 2*s.H := s.shift_lt _ _
  have hv : (s.v x).val < s.H := (s.v x).isLt
  exact Nat.sub_add_cancel (by omega)
public def ra : s.Front :=
  (s.coarse x m, ⟨(s.i x m).val, (s.i x m).isLt.trans_le (Nat.le_add_right ..)⟩)
public def rt : s.Last :=
  (s.key x.2, ⟨s.u x m + (s.i x m).val + (s.v x).val, by
    have hu : s.u x m < n := ZMod.val_lt _
    have hv : (s.v x).val < s.H := (s.v x).isLt
    have hl : s.H ≤ s.L := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    have hr : s.t * s.span = s.t^2 * s.H + 3*s.L := by unfold span L; ring
    have := s.lo
    omega⟩)
public def read (p q : s.Front) : Digit n :=
  (s.L * (p.1.1.val : ZMod n) + q.2.val,
   s.H * (p.1.2.val : ZMod n) + (q.2.val + (↑(3*s.H : ℕ) : ZMod n) - p.2.val))
public def recover (p : s.Chord) (q : s.Last) : Digit n :=
  ((q.2.val : ZMod n) - p.val, s.H * (q.1.val : ZMod n) + p.val)
theorem read_ok :
    s.read (s.oa x m) (s.ra x m) = x + m := by
  refine Prod.ext (s.masked_first x m) ?_
  change s.H * ((s.key x.2 + s.key m.2).val : ZMod n) +
      ((s.i x m).val + (↑(3*s.H : ℕ) : ZMod n) - (s.oa x m).2.val) = x.2 + m.2
  rw [← Nat.cast_add, ← oa_eq, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
    ← add_assoc]
  exact s.shifted x.2 m.2
theorem recover_ok : s.recover (s.v x) (s.rt x m) = x := by
  refine Prod.ext ?_ (s.key_lo _)
  change ((↑(s.u x m + (s.i x m).val + (s.v x).val) : ZMod n)) - (s.v x).val = _
  rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
  exact s.unrotate x m
private def atO : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 + 2 * (s.v x).val * s.u x m
private def atR : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 - 2 * (s.i x m).val * s.b x m
private def atA (p q : s.Front) : ℝ :=
  -2 * ((p.2.val : ℝ) - 3 * s.H) * q.2.val
private def atT (p : s.Chord) (q : s.Last) : ℝ :=
  -2 * p.val * q.2.val
private theorem key_eq {x y m : Digit n}
    (hc : s.coarse x m = s.coarse y m) : s.key x.2 = s.key y.2 :=
  add_right_cancel (congrArg Prod.snd hc)
private def gap (x y m : Digit n) : ℝ :=
  ((s.i x m).val - ((s.i y m).val : ℝ))^2 +
  ((s.v x).val - ((s.v y).val : ℝ))^2
private theorem scores_add (x y m : Digit n) (hc : s.coarse x m = s.coarse y m) :
    s.atO x m + s.atR y m + s.atA (s.oa x m) (s.ra y m) + s.atT (s.v x) (s.rt y m) =
      s.gap x y m := by
  have hb : s.b y m = s.b x m := by unfold b; rw [s.key_eq hc]
  have hu : s.u x m = s.u y m := by unfold u; rw [hc]
  unfold atO atR atA atT gap
  have he := congrArg (Nat.cast (R := ℝ)) (s.oa_eq x m)
  push_cast at he
  rw [hb, hu, eq_sub_of_add_eq he]
  simp only [ra, rt, Nat.cast_add]
  ring
private theorem gap_pos {x y m : Digit n} (hc : s.coarse x m = s.coarse y m)
    (hne : x ≠ y) : 0 < s.gap x y m := by
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  obtain ⟨hi,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  have hi' : (s.i x m).val = (s.i y m).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv' : (s.lo₂ x.2).val = (s.lo₂ y.2).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  apply hne
  apply Prod.ext
  · apply add_right_cancel (b := m.1)
    rw [← s.masked_first x m, ← s.masked_first y m, hc, hi']
  · rw [← s.key_lo x.2, ← s.key_lo y.2, hv', s.key_eq hc]
open Filter Topology
private def monom (t score : ℝ) : ℂ := Real.exp (-t * score)
private theorem monom_add (t a b : ℝ) : monom t (a+b) = monom t a * monom t b := by
  simp [monom, mul_add, Real.exp_add]
public def kernelO (t : ℝ) (x m : Digit n) := monom t (s.atO x m)
public def kernelR (t : ℝ) (y m : Digit n) := monom t (s.atR y m)
public def kernelA (t : ℝ) (a : Digit n) (p q : s.Front) :=
  if p.1 = q.1 ∧ a = s.read p q then monom t (s.atA p q) else 0
public def kernelT (t : ℝ) (z : Digit n) (p : s.Chord) (q : s.Last) :=
  if z = s.recover p q then monom t (s.atT p q) else 0
private theorem vanish {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => monom t c) atTop (𝓝 0) := by
  simpa only [monom, neg_mul, Complex.ofReal_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).ofReal
theorem protocol (x y a z m : Digit n) :
    Tendsto
      (fun t => s.kernelO t x m * s.kernelR t y m *
        s.kernelA t a (s.oa x m) (s.ra y m) *
        s.kernelT t z (s.v x) (s.rt y m))
      atTop (𝓝 (if y = x ∧ a = x + m ∧ z = x then 1 else 0)) := by
  unfold kernelO kernelR kernelA kernelT
  by_cases hy : y = x
  · subst y
    have h : (s.oa x m).1 = (s.ra x m).1 := rfl
    simp only [read_ok, recover_ok, h, true_and]
    by_cases ha : a = x + m
    · by_cases hz : z = x
      · simp only [ha, hz, and_self, ite_true, ← monom_add, s.scores_add _ _ _ rfl]
        simp [gap, monom]
      · simp [hz]
    · simp [ha]
  rw [if_neg (fun h => hy h.1)]
  split_ifs
  · rename_i hc _
    have h : s.coarse x m = s.coarse y m := hc.1
    simp only [← monom_add, s.scores_add _ _ _ h]
    exact vanish (s.gap_pos h (Ne.symm hy))
  all_goals simp
theorem chord_bound (ht : 2 ≤ s.t) :
    logCard s.Chord ≤ Real.log n - 2 * Real.log s.t + 1 / (s.t : ℝ) := by
  have ht' : (2 : ℝ) ≤ s.t := by exact_mod_cast ht
  have htp : (0 : ℝ) < s.t := by linarith
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hhi : (s.t : ℝ)^2 * s.H ≤ n + (s.H : ℝ) := by exact_mod_cast s.hi
  have hsmall : (s.H : ℝ) * s.t ≤ n := by
    have h : (s.t : ℝ) + 1 ≤ (s.t : ℝ)^2 := by nlinarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right h hH.le, hhi]
  have ht2 := pow_pos htp 2
  have key := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht2 hH) hn)
  rw [Real.log_div (mul_pos ht2 hH).ne' hn.ne', Real.log_mul ht2.ne' hH.ne',
    Real.log_pow] at key
  have h' : (s.t : ℝ)^2 * s.H / n - 1 ≤ 1 / s.t := by
    rw [div_sub_one hn.ne', div_le_div_iff₀ hn htp]
    linarith only [mul_le_mul_of_nonneg_right hhi htp.le, hsmall]
  rw [logCard_fin]
  push_cast at key
  linarith only [key, h']
theorem front_bound (ht : 2 ≤ s.t) :
    logCard s.Front ≤ Real.log n + 2 * Real.log s.t + 4 / (s.t : ℝ) := by
  have htp : (0 : ℝ) < s.t := Nat.cast_pos.mpr (NeZero.pos _)
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 0 < (s.t : ℝ) + 3 := by positivity
  have key := Real.log_le_sub_one_of_pos (div_pos h htp)
  rw [Real.log_div h.ne' htp.ne', div_sub_one htp.ne', add_sub_cancel_left] at key
  have chord := s.chord_bound ht
  rw [logCard_fin] at chord
  have eq : (Nat.card s.Front : ℝ) = (s.t : ℝ)^3 * (s.t + 3) * s.H := by
    rw [card_front, span, L]
    push_cast
    ring
  rw [logCard, eq, Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) h.ne', Real.log_pow]
  push_cast
  linarith only [key, chord, show (1 : ℝ)/s.t + 3/s.t = 4/s.t by ring]
omit [NeZero n] in
theorem logCard_last : logCard s.Last = logCard s.Front := by
  rw [logCard, card_last, logCard]
theorem exists_slip (N : ℝ) (hN : 2 ≤ N)
    (big : 8 * Real.log N ≤ Real.log n) :
    ∃ s : Slip n, 2 ≤ s.t ∧ N ≤ s.t ∧ Real.log s.t ≤ 2 * Real.log N := by
  have hp : 0 < N := by linarith
  let t := ⌈N⌉₊
  have hNt : N ≤ t := Nat.le_ceil _
  have ht : (0 : ℝ) < t := hp.trans_le hNt
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N^2 by
    exact (Nat.ceil_lt_add_one hp.le).le.trans (by nlinarith only [hN]))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have tle : (t : ℝ)^4 ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos ht _) hn, Real.log_pow]
    push_cast
    linarith only [big, hlog]
  have tle' : t^2 * t^2 ≤ n := by
    rw [← pow_add]
    exact_mod_cast tle
  have ht' : 0 < t := by exact_mod_cast ht
  let s : Slip n := {
    t
    H := n / (t^2) + 1
    nz_t := ⟨ht'.ne'⟩
    lo := (Nat.lt_mul_div_succ n (pow_pos ht' 2)).le
    hi := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le ..)
        (Nat.le.step ((Nat.le_div_iff_mul_le (pow_pos ht' 2)).mpr tle'))
  }
  exact ⟨s, show 2 ≤ t by exact_mod_cast hN.trans hNt, hNt, hlog⟩
end Slip
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Channel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
variable {X : Type} {V : View X} {F : X → ℂ} {p : ℝ}
namespace Bill
open Filter Topology in
theorem limit {G : ℝ → X → ℂ} (ht : ∀ x, Tendsto (fun t => G t x) atTop (𝓝 (F x)))
    (h : ∀ t, Bill V (G t) p) : Bill V F p := by
  constructor
  intro Y _ L H k r hk hr
  exact (isClosed_tp L _).mem_of_tendsto
    (f := fun t y => H y * G t (k y)) (b := atTop)
    (tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.mul (ht (k y)))
    (Eventually.of_forall fun t => (h t).bound hk hr)
theorem broadcast {T : Set Plane} (hT : T.Finite) {w : ℝ} (hw : Width T w)
    {Y : Type} [Finite Y] {f : X → Y}
    {s : Plane} (hf : V.Has s f) (hs : s ∈ T)
    (k : ∀ W : View X, W.More V → (∀ t ∈ T, W.Has t f) → Bill W F p) :
    Bill V F (w * logCard Y + p) := by
  let := hT.fintype
  let site : Option T → Plane := fun o => Option.elim o s Subtype.val
  let tuple (z : X × (T → Y)) : Option T → Y := fun o => Option.elim o (f z.1) z.2
  refine tell (Layout.shared Subtype.val Y) (fun x (_ : T) => f x) ?_
    (k _ (V.plus_more ..) (fun t h _ _ _ _ e => e.2 ⟨t, h⟩ rfl))
  have hb : Bill (View.original (Layout.shared site Y)) (shared _ _ _) (w * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact hw.tp site (by rintro (_|t); exact hs; exact t.2) Y
  refine (hb.pull tuple (fun _ _ => trivial) ?_).congr ?_
  · rintro _ x y hx hy e (_|t) rfl
    · exact hf hx hy e.1
    · exact e.2 t rfl
  · intro z _
    simp [shared, tuple, Option.forall, funext_iff]
    grind
end Bill
theorem Bill.duo {A B C : Type} [Finite A] [Finite B]
    {s t u : Plane} {x : X → A} {y : X → B} {z : X → C}
    (hx : V.Has s x) (hy : V.Has t y) (hz : V.Has u z)
    (K : C → A → B → ℂ) :
    Bill V (fun q => K (z q) (x q) (y q))
      (dist s u * logCard A + dist t u * logCard B) := by
  exact send hx u fun _ i hx' =>
    kernel (hy.more i) ((hz.more i).pair hx') (fun y zx => K zx.1 zx.2 y)
variable {n : ℕ}
namespace Slip
variable [NeZero n]
private def fee (u : Slip n) (o a r t : Plane) :=
  (dist o a + dist a r + dist r t) * logCard u.Front + dist o t * logCard u.Chord
variable {o a r t : Plane}
private theorem single (u : Slip n) {x y w z m : X → Digit n}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (fee u o a r t) := by
  refine Bill.limit (fun q => u.protocol ..) ?_
  intro b
  have ho := hx.pair hmo
  have hr := hy.pair hmr
  have hb := (Bill.of_has (ho.map (Function.uncurry (u.kernelO b)))).mul_has
    (hr.map (Function.uncurry (u.kernelR b)))
  have h₁ := Bill.duo (ho.map (Function.uncurry u.oa)) (hr.map (Function.uncurry u.ra))
    hw (u.kernelA b)
  have h₂ := Bill.duo (hx.map u.v) (hr.map (Function.uncurry u.rt)) hz (u.kernelT b)
  refine ((hb.mul h₁).mul h₂).mono ?_
  rw [fee, dist_comm r a, u.logCard_last]
  exact le_of_eq (by ring)
variable {e : ℕ}
private theorem stack (u : Slip n) {x y w z m : X → Digs n e}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (e * fee u o a r t) := by
  let c (i : Fin e) (d : Digs n e) := d i
  refine ((Bill.prod (s := Finset.univ) fun i _ =>
    u.single (hx.map (c i)) (hy.map (c i)) (hw.map (c i)) (hz.map (c i))
      (hmo.map (c i)) (hmr.map (c i))).mono (by simp)).congr ?_
  intro q _
  rw [Finset.prod_boole]
  simp [funext_iff, c, forall_and]
private theorem relay (u : Slip n) {x m : X → Digs n e}
    (hx : V.Has o x) (hmo : V.Has o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has a (fun q => x q + m q) →
      W.Has r x → W.Has t x → Bill W F p) :
    Bill V F (e * fee u o a r t + p) := by
  let T := Layout.triple r a t (Digs n e)
  refine Bill.tell T (fun q => (x q, x q + m q, x q)) ?_
    (k _ (V.plus_more ..) (fun _ _ _ _ h => h.2.2.1 rfl)
      (fun _ _ _ _ h => h.2.1 rfl) (fun _ _ _ _ h => h.2.2.2 rfl))
  have hy : (V.add T).Has r (fun q => q.2.1) := fun _ _ _ _ h => h.2.1 rfl
  have hw : (V.add T).Has a (fun q => q.2.2.1) := fun _ _ _ _ h => h.2.2.1 rfl
  have hz : (V.add T).Has t (fun q => q.2.2.2) := fun _ _ _ _ h => h.2.2.2 rfl
  refine (u.stack hx.up hy hw hz hmo.up hmr.up).congr ?_
  rintro ⟨q, y, w, z⟩ _
  simp [eq_comm]
end Slip
namespace Shape
public def τ (s : ℕ) : ℝ := (s : ℝ)^(-6 : ℤ)
public def rate (P : Shape) (g : Scene) (s : ℕ) := g.wa + 1000 * τ s * P.h^2
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
theorem τ_nonneg : 0 ≤ τ s := by unfold τ; positivity
theorem τ_eq_sq : τ s = (delta s)^2 := by
  rw [τ, zpow_neg, zpow_ofNat, delta, inv_pow, ← pow_mul]
include R
namespace Regime
theorem eps_le_τ : eps s ≤ τ s :=
  zpow_le_zpow_right₀ R.one_le (by decide)
theorem τ_le : τ s ≤ 1 :=
  (zpow_le_zpow_right₀ R.one_le (by decide : (-6:ℤ) ≤ 0)).trans_eq (zpow_zero _)
omit R in
private theorem route_est {d c w h τ L T v front chord : ℝ}
    (hd₀ : 0 ≤ d) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hT₀ : 0 ≤ T) (hv₀ : 0 ≤ v)
    (hh : h ≤ 1/100) (hτ : τ ≤ 1) (hc : c ≤ 5) (hw : w ≤ c + 50 * h)
    (hd : d + c ≤ 2 * w + 50 * τ * h)
    (wide : 1 ≤ τ * L) (hT : T ≤ 2 * τ * L) (hv : v ≤ h)
    (hf : front ≤ L + 2 * T + 4 * v)
    (hg : chord ≤ L - 2 * T + v) :
    d * front + c * chord ≤ (w + 1000 * τ * h) * (2 * L) := by
  have gd : d - c ≤ 150 * h := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_right hτ hh₀]
  have gd' : 4 * d + c ≤ 60 := by linarith only [gd, hc, hh]
  have gT := mul_le_mul gd hT hT₀ (by positivity)
  have gv := mul_le_mul gd' hv hv₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hf hd₀, mul_le_mul_of_nonneg_left hg hc₀,
    mul_le_mul_of_nonneg_right hd hL, gT, gv, hh₀, mul_le_mul_of_nonneg_right wide hh₀]
variable [NeZero n]
private theorem slip {r : Plane} (hr : r = g.b ∨ r = g.r) :
    ∃ u : Slip n, u.fee g.o g.a r g.t ≤ P.rate g s * (2 * Real.log n) := by
  have hs : (8:ℝ) ≤ (s : ℝ)^30 := by
    exact le_trans (by linarith only [R.large])
      (pow_le_pow_right₀ R.one_le (by decide : 1 ≤ 30))
  have hN : (8:ℝ) ≤ P.N := hs.trans R.size
  have hone : 1 ≤ Real.log P.N := one_le_log (by linarith only [hN])
  have hL := Real.log_natCast_nonneg n
  have big : 8 * Real.log P.N ≤ Real.log n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hone)).trans
      ((le_div_iff₀ (pow_pos R.pos _)).mp R.digits)
  obtain ⟨u, hu, ht, hT⟩ := Slip.exists_slip P.N (by linarith only [hN]) big
  have hw : Real.log P.N ≤ τ s * Real.log n :=
    le_trans (by rw [eps_eq, ← div_eq_inv_mul]; exact R.digits)
      (mul_le_mul_of_nonneg_right R.eps_le_τ hL)
  refine ⟨u, route_est (v := 1 / u.t) (by positivity) dist_nonneg (sq_nonneg _) hL
    (Real.log_natCast_nonneg u.t) (by positivity) ?_
    R.τ_le R.dist_ot_le R.toGood.wa_le ?_
    (hone.trans hw) (by linarith only [hT, hw]) ?_ ?_ (u.chord_bound hu)⟩
  · nlinarith only [R.h_le, P.h_nonneg]
  · rw [Scene.wa, perim3, dist_comm g.t g.o, R.dist_at, τ_eq_sq]
    rcases hr with rfl|rfl
    · linarith only [R.dist_ab, R.dist_bt, mul_nonneg (sq_nonneg (delta s)) (sq_nonneg P.h)]
    · linarith only [R.detour]
  · rw [h, inv_pow, Real.sq_sqrt R.N_pos.le, ← one_div]
    exact one_div_le_one_div_of_le R.N_pos ht
  · rw [← mul_div_assoc, mul_one]
    exact u.front_bound hu
theorem relay {r : Plane} (hr : r = g.b ∨ r = g.r)
    {e : ℕ} {x m : X → Digs n e}
    (hx : V.Has g.o x) (hmo : V.Has g.o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => x q + m q) →
      W.Has r x → W.Has g.t x → Bill W F p) :
    Bill V F (P.rate g s * logCard (Digs n e) + p) := by
  obtain ⟨u, h⟩ := R.slip hr
  refine (u.relay hx hmo hmr k).mono ?_
  rw [logCard_digs, mul_left_comm]
  gcongr
end Regime
end Shape
variable {I K : Type}
public def Mask.follow (L : Mask n I K) := logCard (Digs n L.e) + logCard (Digs n L.f)
namespace Shape
public def channel (P : Shape) (g : Scene) (s : ℕ) (L : Mask n I K) :=
  g.wb * logCard L.C + g.wr * logCard L.D + P.rate g s * L.follow
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
include R
namespace Regime
theorem width : Width (P.layout g).supp 100 := by
  refine ((width_polygon (n := 4) ![g.o, g.t, g.a, g.b, g.w]).subset
    ((P.supp_layout g).trans ?_)).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim, Fin.sum_univ_succ]
    rw [dist_comm g.t g.a, dist_comm g.b g.w]
    linarith only [R.dist_ab, R.dist_at, R.dist_wb, R.dist_wt, R.dist_ot_le,
      dist_triangle g.w g.t g.o, dist_comm g.o g.t]
theorem quad : Width {g.o, g.r, g.b, g.t} g.wb := by
  have h := width_quad g.o g.r g.b g.t
  rw [R.split] at h
  exact h
theorem transmit [NeZero n] (L : Mask n I K) {i : X → I} {j : X → K}
    (hi : V.Has g.o i) (ho : V.Has g.o j) (hr : V.Has g.r j) (hb : V.Has g.b j)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => L.front (j q) (i q)) →
      W.Has g.b (fun q => L.back (i q)) → W.Has g.t i → Bill W F p) :
    Bill V F (P.channel g s L + p) := by
  rw [channel, Mask.follow, mul_add]
  simp only [add_assoc]
  refine Bill.broadcast (by simp) R.quad (hi.map L.c) (by simp) fun _ u hc => ?_
  refine Bill.broadcast (by simp) (width_triangle g.o g.r g.t)
    ((hi.more u).map L.d) (by simp) fun _ v hd => ?_
  have vu := v.trans u
  have cb := (hc g.b (by simp)).more v
  let μ := Function.uncurry L.μ
  refine R.relay (.inl rfl) ((hi.more vu).map L.E)
    (((ho.pair (hi.map L.c)).more vu).map μ)
    (((hb.more vu).pair cb).map μ)
    fun _ w ae be te => ?_
  let ν (z : K × L.C × L.D) := L.ν z.1 z.2.1 z.2.2
  have rr := ((hc g.r (by simp)).more v).pair (hd g.r (by simp))
  refine R.relay (.inr rfl) ((hi.more (w.trans vu)).map L.F)
    (((ho.pair ((hi.map L.c).pair (hi.map L.d))).map ν).more (w.trans vu))
    ((((hr.more vu).pair rr).map ν).more w)
    fun _ z af _ tf => ?_
  have zw := z.trans w
  refine k _ (zw.trans vu) ((ae.more z).pair af) ((cb.more zw).pair (be.more z)) ?_
  have ct := (hc g.t (by simp)).more (zw.trans v)
  have dt := (hd g.t (by simp)).more zw
  exact fun _ _ hx hy e => L.inj (ct.pair (dt.pair ((te.more z).pair tf)) hx hy e)
variable {L : Mask n I K} (H : L.Valid s (logCard P.A) P.N)
include H
private theorem gain :
    (s : ℝ)^(-5 : ℤ) ≤ (g.wb - g.wr) * logCard L.D := by
  calc
    _ = delta s / (s : ℝ)^2 := by
      rw [delta, zpow_neg, zpow_ofNat, show 5 = (3:ℕ)+2 from rfl, pow_add, mul_inv,
        div_eq_mul_inv]
    _ = (delta s * P.h^2) * (P.N / (s : ℝ)^2) := by
      rw [← mul_div_assoc, mul_assoc, R.sq_mul, mul_one]
    _ ≤ (delta s * P.h^2) * logCard L.D :=
      mul_le_mul_of_nonneg_left H.saving (mul_nonneg delta_nonneg (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [R.gap]) (logCard_nonneg _)
omit R in
private theorem follow_le : L.follow ≤ logCard P.A + P.N * eps s := by
  rw [eps_eq, ← div_eq_mul_inv]
  exact H.budget
private theorem detour_loss :
    1000 * τ s * P.h^2 * L.follow ≤ 2000 * τ s := by
  have a : logCard P.A ≤ P.N := le_add_of_nonneg_right (logCard_nonneg _)
  have hf : L.follow ≤ 2 * P.N := by
    linarith only [a, follow_le H, mul_le_mul_of_nonneg_left R.eps_le R.N_pos.le]
  have ht : 0 ≤ τ s := τ_nonneg
  calc
    _ ≤ 1000 * τ s * P.h^2 * (2 * P.N) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 2000 * τ s * (P.h^2 * P.N) := by ring
    _ = _ := by rw [R.sq_mul, mul_one]
omit H in
private theorem overhead {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 50 * P.h^2)
    (hx : x ≤ P.N * eps s) : c * x ≤ 50 * eps s := by
  calc
    _ ≤ c * (P.N * eps s) := mul_le_mul_of_nonneg_left hx hc
    _ ≤ (50 * P.h^2) * (P.N * eps s) :=
      mul_le_mul_of_nonneg_right hc' (mul_nonneg R.N_pos.le eps_nonneg)
    _ = _ := by rw [mul_assoc, ← mul_assoc (P.h^2), R.sq_mul, one_mul]
omit H in
theorem wb_le : g.wb ≤ 10 := by
  have h : P.h^2 ≤ 1/100 := by nlinarith only [P.h_nonneg, R.h_le]
  linarith only [R.toGood.wb_le_wa, R.toGood.wa_le, R.dist_ot_le, h]
theorem channel_bound (hi : logCard I ≤ P.N * (1 + eps s)) :
    P.channel g s L ≤ dist g.o g.t * logCard I +
      (g.wa - g.wb) * logCard P.A + (g.wb - dist g.o g.t) * P.N +
      110 * eps s + 2000 * τ s - (s : ℝ)^(-5 : ℤ) := by
  have hpad : logCard L.C + logCard L.D + L.follow ≤ logCard I + eps s := by
    rw [Mask.follow, ← add_assoc]
    exact H.padding
  have hc := g.chord_le_wb
  have hw : 0 ≤ g.wb := dist_nonneg.trans hc
  have h₁ : (g.wa - g.wb) * (L.follow - logCard P.A) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr R.toGood.wb_le_wa) (by linarith only [R.toGood.wa_le, hc])
      (by linarith only [follow_le H])
  have h₂ : (g.wb - dist g.o g.t) * (logCard I - P.N) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr hc) (by linarith only [R.toGood.wb_le_wa, R.toGood.wa_le])
      (by linarith only [hi])
  rw [channel, rate]
  have hwε := mul_le_mul_of_nonneg_right R.wb_le (eps_nonneg (s := s))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hpad hw, hwε, R.gain H, R.detour_loss H]
omit H in
private theorem margin :
    233 * eps s + 2000 * τ s + (s : ℝ)^(-7 : ℤ) ≤ (s : ℝ)^(-5 : ℤ) := by
  have k : 2234 * τ s ≤ (s : ℝ)^(-5 : ℤ) := R.absorb (by norm_num) (by decide)
  have h : (s : ℝ)^(-7 : ℤ) ≤ τ s := zpow_le_zpow_right₀ R.one_le (by decide)
  linarith only [h, k, R.eps_le_τ]
theorem channel_budget {m z : ℝ} (hi : logCard I ≤ P.N * (1 + eps s))
    (hm : m ≤ P.N / (s : ℝ)^30) (hd : logCard P.Msg = logCard I + (m + z)) :
    5 * logCard P.Rail + 3 * eps s +
      (((dist g.o g.t + 100 * P.h^2) * m + P.channel g s L) +
        (dist g.o g.t * z + 20 * eps s))
      ≤ P.aim g - (s : ℝ)^(-7 : ℤ) := by
  have hu : (50 * P.h^2) * m ≤ 50 * eps s :=
    R.overhead (by positivity) le_rfl (by rw [eps_eq, ← div_eq_mul_inv]; exact hm)
  have hv := R.channel_bound H hi
  rw [N] at hv
  rw [R.aim_eq, hd]
  linarith only [hu, hv, R.margin]
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Product ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox
open scoped Classical
public structure Program (P : Shape) (s n : ℕ) where
  I : Type
  M : Type
  Z : Type
  K : Type
  A : Type
  B : Type
  [finI : Fintype I]
  [finM : Fintype M]
  [finZ : Fintype Z]
  [finA : Fintype A]
  [finB : Fintype B]
  [neI : Nonempty I]
  [neM : Nonempty M]
  [neZ : Nonempty Z]
  [neA : Nonempty A]
  [neB : Nonempty B]
  slot : M → K
  mask : Mask n I K
  dim : logCard P.Msg = logCard (I × M × Z)
  label : logCard I ≤ P.N * (1 + eps s)
  work : logCard M ≤ P.N / (s : ℝ)^30
  valid : mask.Valid s (logCard P.A) P.N
  portA : logCard A ≤ √P.N / (s : ℝ)^30
  portB : logCard B ≤ √P.N / (s : ℝ)^30
variable {P : Shape} {s n : ℕ} {g : Scene}
namespace Program
public noncomputable instance _inst_ddcc_finI_1 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finI
public noncomputable instance _inst_ddcc_finM_2 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finM
public noncomputable instance _inst_ddcc_finZ_3 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finZ
public noncomputable instance _inst_ddcc_finA_4 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finA
public noncomputable instance _inst_ddcc_finB_5 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finB
public noncomputable instance _inst_ddcc_neI_6 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neI
public noncomputable instance _inst_ddcc_neM_7 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neM
public noncomputable instance _inst_ddcc_neZ_8 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neZ
public noncomputable instance _inst_ddcc_neA_9 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neA
public noncomputable instance _inst_ddcc_neB_10 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neB
variable (D : Program P s n)
public abbrev Row := D.M × D.Z
public abbrev State := D.I × D.Row
public abbrev Path := D.State × D.Row × D.Row × D.B × D.A
namespace Path
variable {D} (p : D.Path)
public def start : D.State := p.1
public def i : D.I := p.1.1
public def m₀ : D.M := p.1.2.1
public def z₀ : D.Z := p.1.2.2
public def m₁ : D.M := p.2.1.1
public def z₁ : D.Z := p.2.1.2
public def m₂ : D.M := p.2.2.1.1
public def z₂ : D.Z := p.2.2.1.2
public def b : D.B := p.2.2.2.1
public def a : D.A := p.2.2.2.2
end Path
public abbrev Front := Digs n D.mask.e × Digs n D.mask.f
public abbrev Back := D.mask.C × Digs n D.mask.e
public inductive Key where
  | enter : D.State → P.Msg → Key
  | exit : P.Msg → D.State → Key
  | front : D.A → P.X → D.Front → D.M → D.M → Key
  | back : D.B → P.Y → D.Back → D.M → D.M → Key
  | spineA : D.A → D.Z → D.Z → Key
  | spineB : D.B → D.Z → D.Z → Key
section Gate
variable {k k' : Type} [CommSemiring k] [CommSemiring k'] (q : D.Key → k)
public def spine (p : D.Path) :=
  q (.spineA p.a p.z₁ p.z₀) * q (.spineB p.b p.z₂ p.z₁)
public def office (w : P.Rail) (t : P.Msg) (p : D.Path) :=
  (if D.slot p.m₁ = D.slot p.m₀ then 1 else 0) *
  (q (.front p.a w.1 (D.mask.front (D.slot p.m₀) p.i) p.m₁ p.m₀) *
   q (.back p.b w.2 (D.mask.back p.i) p.m₂ p.m₁) *
   q (.exit t (p.i, p.m₂, p.z₂)))
public def term (w : P.Rail) (t o : P.Msg) (p : D.Path) :=
  D.office q w t p * D.spine q p * q (.enter p.start o)
public def gate : P.Gate k := fun w =>
  Matrix.of fun t o => ∑ p, D.term q w t o p
theorem gate_map (f : k →+* k') (w : P.Rail) :
    (D.gate q w).map f = D.gate (f ∘ q) w := by
  ext t o
  simp [gate, term, office, spine, apply_ite f]
end Gate
theorem size : logCard P.Msg = logCard D.I + (logCard D.M + logCard D.Z) := by
  rw [D.dim, logCard_prod, logCard_prod]
variable (R : P.Regime g s n)
include R
theorem paths : logCard D.Path ≤ 5 * logCard P.Msg := by
  have hs : (1 : ℝ) ≤ (s : ℝ)^30 := one_le_pow₀ R.one_le
  have hv : √P.N / (s : ℝ)^30 ≤ logCard P.Msg := calc
    _ ≤ √P.N := div_le_self (by positivity) hs
    _ ≤ P.N := Real.sqrt_le_left R.N_pos.le |>.mpr (le_self_pow₀ (hs.trans R.size) (by decide))
    _ ≤ _ := P.N_le_msg
  conv_lhs => simp only [Path, State, Row, logCard_prod]
  linarith only [D.size, logCard_nonneg D.I, D.portA.trans hv, D.portB.trans hv]
open Tensor
private theorem vertical {x y : Plane} (hd : dist x y ≤ 10 * P.h) {T : Type}
    (hw : logCard T ≤ √P.N / (s : ℝ)^30) :
    dist x y * logCard T ≤ 10 * eps s := calc
  _ ≤ 10 * P.h * (√P.N / (s : ℝ)^30) :=
    mul_le_mul hd hw (logCard_nonneg _) (dist_nonneg.trans hd)
  _ = _ := by rw [eps_eq, mul_assoc, ← mul_div_assoc, R.h_mul, one_div]
variable (q : D.Key → ℂ)
section
variable {X : Type} {V : View X} {p : X → D.Path}
private theorem spine_bill
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (h₀ : V.Has g.o (fun x => (p x).z₀))
    (h₁ : V.Has g.u (fun x => (p x).z₁))
    (h₂ : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.spine q (p x)) (dist g.o g.t * logCard D.Z + 20 * eps s) := by
  apply Bill.mono
  · apply Bill.send hb g.v
    intro _ u hb'
    exact (Bill.duo (ha.more u) (h₀.more u) (h₁.more u)
      (fun z a y => q (.spineA a z y))).mul
      (Bill.duo (h₂.more u) (h₁.more u) hb' (fun b y z => q (.spineB b y z)))
  · rw [dist_comm g.t g.v, ← R.spine]
    linarith only [vertical R R.port_a D.portA, vertical R R.port_b D.portB]
private theorem office_bill [NeZero n] {w : X → P.Rail} {t : X → P.Msg}
    (hx : V.Has g.a (fun x => (w x).1))
    (hy : V.Has g.b (fun x => (w x).2))
    (ht : V.Has g.t t)
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (hi : V.Has g.o (fun x => (p x).i))
    (h₀ : V.Has g.o (fun x => (p x).m₀))
    (h₁ : V.Has g.a (fun x => (p x).m₁))
    (h₂ : V.Has g.t (fun x => (p x).m₂))
    (hz : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.office q (w x) (t x) (p x))
      ((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) := by
  apply Bill.mono
  · apply Bill.send h₀ g.a
    intro _ i a₀
    apply Bill.send (h₁.more i) g.r
    intro _ j r₁
    apply Bill.send r₁ g.b
    intro _ k b₁
    have kji := k.trans (j.trans i)
    apply Bill.send (h₂.more kji) g.b
    intro _ l b₂
    have af := (((h₁.more i).pair a₀).more ((l.trans k).trans j))
    unfold office
    apply Bill.check (af.map fun z => D.slot z.1 = D.slot z.2)
    intro _ m he
    have ml := m.trans l
    have all := ml.trans kji
    apply R.transmit D.mask (hi.more all) ((h₀.more all).map D.slot)
      (((r₁.more (ml.trans k)).map D.slot).congr he)
      (((b₁.more ml).map D.slot).congr he)
    intro _ u ha' hb' ht'
    have last := u.trans all
    have fa := (((ha.pair hx).more last).pair (ha'.pair (af.more (u.trans m)))).map
      fun z => q (.front z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have bf := (b₂.pair (b₁.more l)).more (u.trans m)
    have fb := (((hb.pair hy).more last).pair (hb'.pair bf)).map
      fun z => q (.back z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have ft := ((ht.more last).pair (ht'.pair ((h₂.pair hz).more last))).map
      fun z => q (.exit z.1 z.2)
    exact ((Bill.of_has fa).mul_has fb).mul_has ft
  · rw [dist_comm g.t g.b]
    linarith only [mul_le_mul_of_nonneg_right R.work (logCard_nonneg D.M)]
end
theorem price [NeZero n] (f : P.Frame ℂ) :
    Bill (P.view g) (P.run f (D.gate q)) (P.aim g - (s : ℝ)^(-7 : ℤ)) := by
  have hcore : ∀ V : View P.Panel, V.Has g.o (fun z => z.o) → V.Has g.t (fun z => z.t) →
      V.Has g.a (fun z => z.w.1) → V.Has g.b (fun z => z.w.2) →
      Bill V (fun z => D.gate q z.w z.t z.o)
        (((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) +
          (dist g.o g.t * logCard D.Z + 20 * eps s)) := by
    intro V ho ht hx hy
    let aux : Layout Plane D.Path :=
      (Layout.atom g.o _).prod <|
      ((Layout.atom g.a _).prod (Layout.atom g.u _)).prod <|
      (Layout.atom g.t _).prod <|
      (Layout.atom g.b _).prod (Layout.atom g.a _)
    change Bill V (fun z => ∑ p : D.Path,
      D.office q z.w z.t p * D.spine q p * q (.enter p.start z.o)) _
    refine Bill.sum aux ?_
    let W := V.add aux
    have h₀ : W.Has g.o (fun z => z.2.start) := fun _ _ _ _ h => h.2.1 rfl
    have hm : W.Has g.a (fun z => z.2.m₁) := fun _ _ _ _ h => h.2.2.1.1 rfl
    have hz : W.Has g.u (fun z => z.2.z₁) := fun _ _ _ _ h => h.2.2.1.2 rfl
    have h₂ : W.Has g.t (fun z => (z.2.m₂, z.2.z₂)) := fun _ _ _ _ h => h.2.2.2.1 rfl
    have hb : W.Has g.b (fun z => z.2.b) := fun _ _ _ _ h => h.2.2.2.2.1 rfl
    have ha : W.Has g.a (fun z => z.2.a) := fun _ _ _ _ h => h.2.2.2.2.2 rfl
    have h1 := D.office_bill R q (p := Prod.snd) (w := fun z => z.1.w)
      hx.up hy.up ht.up ha hb h₀.fst h₀.snd.fst hm h₂.fst h₂.snd
    have h2 := D.spine_bill R q ha hb h₀.snd.snd hz h₂.snd
    exact (h1.mul h2).mul_has ((h₀.pair ho.up).map fun z => q (.enter z.1 z.2))
  exact Bill.mono (R.direct f (D.gate q) hcore) (R.channel_budget D.valid D.label D.work D.size)
omit R
private theorem collapse (F : D.State → ℂ) (i : D.I) (h : ∀ i' r, i' ≠ i → F (i', r) = 0) :
    ∑ c, F c = ∑ r, F (i, r) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact fun _ _ hi => Finset.sum_eq_zero fun _ _ => h _ _ hi
  · simp
private theorem expand (w : P.Rail)
    {A B : Matrix D.State D.State ℂ}
    (ha : ∀ i' m' z' i m z, A (i', m', z') (i, m, z) =
      if i' = i ∧ D.slot m' = D.slot m then
        ∑ p, q (.front p w.1 (D.mask.front (D.slot m) i) m' m) * q (.spineA p z' z)
      else 0)
    (hb : ∀ i' m' z' i m z, B (i', m', z') (i, m, z) =
      if i' = i then
        ∑ p, q (.back p w.2 (D.mask.back i) m' m) * q (.spineB p z' z)
      else 0)
    {i : Matrix D.State P.Msg ℂ} {j : Matrix P.Msg D.State ℂ}
    (hi : ∀ c o, i c o = q (.enter c o)) (hj : ∀ t c, j t c = q (.exit t c)) :
    j * B * A * i = D.gate q w := by
  ext t o
  simp only [gate, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, m, z⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [ha, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m', z'⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [hb, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m'', z''⟩ _
  rw [hi, hj, hb, if_pos rfl, ha, Fintype.sum_prod_type]
  simp only [term, office, spine, Path.a, Path.b, Path.i, Path.start, Path.m₀, Path.m₁, Path.m₂,
    Path.z₀, Path.z₁, Path.z₂, true_and]
  by_cases hslot : D.slot m' = D.slot m
  · simp only [hslot, ↓reduceIte, one_mul]
    rw [Finset.mul_sum (a := q _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hslot]
end Program
variable {S : Type} [Fintype S]
theorem CleanNear.fit {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
    {r err cap : ℝ}
    (h : CleanNear s n (logCard P.A) P.N r err a b)
    (dim : Nat.card S = Nat.card P.Msg) (lo : err ≤ cap)
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ}
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) :
    ∃ (D : Program P s n) (q : D.Key → ℂ), ∀ w : P.Rail,
      Near (2*r) (err + cap + 3 * logCard S + 2)
        (j * b w.2 * a w.1 * i) (D.gate q w) := by
  obtain ⟨I, M, Z, K, _, _, _, slot, mask, label, work, valid, A, B, g₀, g₁, g₂,
    ⟨Pa, _, _, portA, u, v, hu⟩, ⟨Pb, _, _, portB, u', v', hu'⟩, ea, eb⟩ := h
  have hd : Nat.card P.Msg = Nat.card (I × M × Z) := by
    rw [← dim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, g₀.card]
  obtain ⟨e⟩ := Finite.card_eq.mp hd
  let c := e (Classical.ofNonempty)
  let D : Program P s n := {
    I, M, Z, K, A := Pa, B := Pb, slot, mask
    neI := ⟨c.1⟩, neM := ⟨c.2.1⟩, neZ := ⟨c.2.2⟩
    dim := logCard_congr e
    label, work, valid, portA, portB }
  let q : D.Key → ℂ
    | .enter l o => (g₀.mat * i) l o
    | .exit t l => (j * g₂.inv) t l
    | .front p x h m' m => u p x h m' m
    | .back p y h m' m => u' p y h m' m
    | .spineA p z' z => v p z' z
    | .spineB p z' z => v' p z' z
  refine ⟨D, q, fun w => ?_⟩
  have prod := ((((eb w.2).mul (ea w.1) (hb _) (ha _)).mul_left hj).mul_right hi)
  have eq :
      j * ((g₂.inv * B w.2 * g₁.mat) * (g₁.inv * A w.1 * g₀.mat)) * i =
        (j * g₂.inv) * B w.2 * A w.1 * (g₀.mat * i) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g₁.mat, g₁.mat_inv, Matrix.one_mul]
  simp only [and_true] at hu'
  rw [eq, D.expand q w (hu w.1) (hu' w.2) (fun _ _ => rfl) (fun _ _ => rfl)] at prod
  rw [Matrix.mul_assoc j, two_mul]
  refine prod.mono le_rfl ?_
  rw [max_eq_left (max_le (add_comm cap err).le (add_le_add le_rfl lo)),
    logCard, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Packet ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open MvPolynomial
variable {I : Type} {L : Layout Plane I} {B B' p p' w : ℝ}
    {U V : I → ℂ} {T : I → qbar}
theorem Atom.mem_packet (h : Atom (TP L) B p T) :
    (fun i => (T i : ℂ)) ∈ packet L B p :=
  subset_zcl _ ⟨T, h, rfl⟩
theorem Atom.mono (h : Atom (TP L) B p T) (hB : B ≤ B') (hp : p ≤ p') :
    Atom (TP L) B' p' T where
  integral := h.integral
  house σ i := (h.house σ i).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  cheap σ := (h.cheap σ).mono hp
theorem packet_mono (hB : B ≤ B') (hp : p ≤ p') :
    packet L B p ⊆ packet L B' p' :=
  zcl_mono fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono hB hp, e⟩
@[simp] theorem zcl_packet (L : Layout Plane I) (B p : ℝ) :
    zcl (packet L B p) = packet L B p := zcl_idem _
theorem isClosed_packet (L : Layout Plane I) (B p : ℝ) :
    IsClosed (packet L B p) := isClosed_zcl _
theorem mem_packet_of_grid {J : Type*} (P : I → MvPolynomial J qbar)
    (h : ∀ x : J → qbar, (∀ j, IsOfFinOrder (x j)) → Atom (TP L) B p (eval x ∘ P))
    (y : J → ℂ) :
    (eval₂Hom qbar.val.toRingHom y ∘ P) ∈ packet L B p := by
  unfold packet
  refine mem_zcl_of_map_grid _ P _ (fun _ => infinite_roots qbar) ?_ y
  exact fun x hx => ⟨_, h x hx, rfl⟩
theorem eval_mem_packet {J : Type} {M : Layout Plane J}
    (h : U ∈ packet L B p)
    (P : J → MvPolynomial I ℂ)
    (hf : ∀ a, Atom (TP L) B p a →
      (eval (fun i => (a i : ℂ)) ∘ P) ∈ packet M B' p') :
    (eval U ∘ P) ∈ packet M B' p' := by
  rw [← zcl_packet]
  unfold packet at h
  refine mapsTo_zcl_of_polynomial P ?_ h
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha
variable [Finite I] in
theorem Atom.smul_root (h : Atom (TP L) B p T)
    {r : qbar} (hr : IsOfFinOrder r) : Atom (TP L) B p (r • T) where
  integral i := (isIntegral_root hr).mul (h.integral i)
  house σ i := by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul,
      (show IsOfFinOrder (σ r) from σ.toMonoidHom.isOfFinOrder hr).norm_eq_one, one_mul]
    exact h.house σ i
  cheap σ := ((h.cheap σ).smul (σ r)).congr fun _ => (map_mul ..).symm
theorem smul_mem_packet [Finite I] (h : U ∈ packet L B p) (s : ℂ) :
    s • U ∈ packet L B p := by
  let P (i : I) : MvPolynomial I ℂ := C s * X i
  have eq (Z : I → ℂ) : eval Z ∘ P = s • Z := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h P fun a ha => ?_
  rw [eq]
  let Q (i : I) : MvPolynomial Unit qbar := X () * C (a i)
  have hatom (x : Unit → qbar) (hx : ∀ j, IsOfFinOrder (x j)) :
      Atom (TP L) B p (eval x ∘ Q) := by
    simpa [Q, Function.comp_def, Pi.smul_def] using ha.smul_root (hx ())
  simpa [Q, Function.comp_def, Pi.smul_def] using mem_packet_of_grid Q hatom (fun _ => s)
theorem Atom.add [Finite I] {T' : I → qbar}
    (h : Atom (TP L) B p T) (h' : Atom (TP L) B p' T') (hw : Width L.supp w) :
    Atom (TP L) (B+1) (max p p' + w) (T + T') where
  integral i := (h.integral i).add (h'.integral i)
  house σ i := by
    rw [Pi.add_apply, map_add, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), mul_two]
    exact (norm_add_le ..).trans (add_le_add (h.house σ i) (h'.house σ i))
  cheap σ := ((h.cheap σ).add (h'.cheap σ) hw).congr fun _ => (map_add ..).symm
theorem add_mem_packet [Finite I] (h : U ∈ packet L B p) (h' : V ∈ packet L B p')
    (hw : Width L.supp w) :
    U + V ∈ packet L (B+1) (max p p' + w) := by
  let P (A : I → ℂ) (i : I) : MvPolynomial I ℂ := X i + C (A i)
  have eq (Z A : I → ℂ) : eval Z ∘ P A = Z + A := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h _ fun a ha => ?_
  rw [eq, add_comm _ V, ← eq]
  refine eval_mem_packet h' _ fun b hb => ?_
  rw [eq, add_comm (fun i => (b i : ℂ))]
  exact (ha.add hb hw).mem_packet
theorem Atom.galois (h : Atom (TP L) B p T) (σ : GQ) :
    Atom (TP L) B p (σ ∘ T) where
  integral i := (h.integral i).map σ
  house τ := h.house (τ.comp σ.toAlgHom.toRingHom)
  cheap τ := h.cheap (τ.comp σ.toAlgHom.toRingHom)
theorem auto_mem_packet (h : U ∈ packet L B p) (τ : Gal(ℂ/ℚ)) :
    τ ∘ U ∈ packet L B p := by
  intro f hf
  let φ := τ.symm.toAlgHom.toRingHom
  have iff (V : I → ℂ) :
      eval V (map φ f) = 0 ↔ eval (τ ∘ V) f = 0 := by
    have hφ : φ ∘ (τ ∘ V) = V := funext fun _ => τ.symm_apply_apply _
    have e := map_eval φ (τ ∘ V) f
    rw [hφ] at e
    rw [← e, map_eq_zero]
  rw [← iff]
  apply h
  rintro _ ⟨a, ha, rfl⟩
  rw [iff]
  exact hf _ ⟨_, ha.galois (galRes τ), funext fun _ => coe_galRes τ _⟩
theorem galois_mem_packet (h : (fun i => (T i : ℂ)) ∈ packet L B p) (σ : GQ) :
    (fun i => (σ (T i) : ℂ)) ∈ packet L B p := by
  obtain ⟨τ, e⟩ := Fields.exists_extend_qbar σ
  simpa only [Function.comp_def, e] using auto_mem_packet h τ
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Sample ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox Arith Tensor Tensor.Dual
namespace Sample
public abbrev Poly := MvPolynomial ℂ qbar
public abbrev free : ℂ → Poly := MvPolynomial.X
public abbrev coeff : qbar →+* Poly := MvPolynomial.C
public abbrev embed : qbar →+* ℂ := qbar.val.toRingHom
public def actual : Poly →+* ℂ := MvPolynomial.eval₂Hom embed id
theorem actual_free (z : ℂ) : actual (free z) = z :=
  MvPolynomial.eval₂Hom_X' ..
theorem actual_coeff (z : qbar) : actual (coeff z) = z :=
  MvPolynomial.eval₂Hom_C ..
public abbrev Grid (x : ℂ → qbar) := ∀ z, IsOfFinOrder (x z)
public abbrev eval (x : ℂ → qbar) := MvPolynomial.eval x
theorem eval_coeff (x : ℂ → qbar) (z : qbar) : eval x (coeff z) = z :=
  MvPolynomial.eval_C ..
public def Bound (v : Emb qbar) (p : Poly) (a : ℝ) :=
  ∀ ⦃x⦄, Grid x → v.abv (eval x p) ≤ Real.exp a
variable {v : Emb qbar} {p q : Poly} {a b : ℝ}
namespace Bound
theorem mono (h : Bound v p a) (e : a ≤ b) : Bound v p b :=
  fun _ hx => (h hx).trans (Real.exp_le_exp.mpr e)
theorem zero : Bound v 0 a := by
  intro x _
  rw [map_zero, map_zero]
  exact (Real.exp_pos _).le
theorem one : Bound v 1 0 := by
  intro x _
  simp
theorem mul (h : Bound v p a) (k : Bound v q b) : Bound v (p*q) (a+b) := by
  intro x hx
  rw [map_mul]
  exact v.abv_mul_le (h hx) (k hx)
theorem mul₀ (h : Bound v p 0) (k : Bound v q a) : Bound v (p*q) a :=
  (h.mul k).mono (zero_add _).le
theorem add (h : Bound v p a) (k : Bound v q a) :
    Bound v (p+q) (v.arch (Real.log 2) + a) := by
  intro x hx
  rw [map_add]
  exact v.abv_add_le (h hx) (k hx)
theorem sum {I : Type} [Fintype I] {p : I → Poly} (h : ∀ i, Bound v (p i) a) :
    Bound v (∑ i, p i) (v.arch (logCard I) + a) := by
  intro x hx
  rw [map_sum, logCard, Nat.card_eq_fintype_card]
  exact v.abv_sum_le (fun i _ => h i hx)
theorem matMul {I J K : Type} [Fintype J]
    {A : Matrix I J Poly} {B : Matrix J K Poly}
    (h : ∀ i j, Bound v (A i j) a) (k : ∀ j t, Bound v (B j t) b)
    (i : I) (t : K) :
    Bound v ((A * B) i t) (v.arch (logCard J) + (a+b)) :=
  sum (fun j => (h i j).mul (k j t))
theorem coeff {z : qbar} (h : v.abv z ≤ Real.exp a) : Bound v (coeff z) a := by
  intro x _
  rw [eval_coeff]
  exact h
theorem free (z : ℂ) : Bound v (free z) 0 := by
  intro x hx
  rw [show eval x (Sample.free z) = x z from MvPolynomial.eval_X .., Real.exp_zero,
    ← v.norm_hom]
  have h : IsOfFinOrder (v.hom (x z)) := v.hom.toMonoidHom.isOfFinOrder (hx z)
  exact h.norm_eq_one.le
end Bound
public def archAt (σ : qbar →+* ℂ) : Emb qbar := ⟨none, σ⟩
theorem archAt_arch (σ : qbar →+* ℂ) (a : ℝ) : (archAt σ).arch a = a :=
  if_pos rfl
theorem grid_free {x : ℂ → qbar} (hx : Grid x) (σ : qbar →+* ℂ) (z : ℂ) :
    ‖(σ.comp (eval x)) (free z)‖ ≤ Real.exp 0 :=
  Bound.free (v := archAt σ) z hx
theorem packet_of_poly {I : Type} {L : Layout Plane I} {price B : ℝ} (T : I → Poly)
    (ht : ∀ i v, Bound v (T i) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ : Poly →+* ℂ, TP L (σ ∘ T) price) :
    actual ∘ T ∈ packet L B price := by
  refine mem_packet_of_grid T ?_ id
  intro x hx
  refine ⟨?_, ?_, fun σ => hc (σ.comp _)⟩
  · intro i
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, if_neg hv, Real.exp_zero] using! ht i v hx
  · intro σ i
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [archAt_arch] using! ht i (archAt σ) hx
variable {P : Shape}
public def sample (f : P.Frame ℂ) (G : P.Gate Poly) : P.Panel → Poly :=
  P.run (free ∘ f) G
theorem bound_sample (f : P.Frame ℂ) {G : P.Gate Poly}
    (h : ∀ w t o, Bound v (G w t o) a) (z : P.Panel) :
    Bound v (sample f G z) a := by
  rw [sample, run]
  split
  · exact (((Bound.free _).mul₀ (Bound.free _)).mul₀ (Bound.free _)).mul₀ (h ..)
  · exact Bound.zero
public def spec (G : P.Gate Poly) (σ : Poly →+* ℂ) : P.Gate ℂ :=
  fun w => (G w).map σ
theorem spec_add (G H : P.Gate Poly) (σ : Poly →+* ℂ) :
    spec (G+H) σ = spec G σ + spec H σ := by
  funext w
  exact Matrix.ext (fun i j => map_add σ _ _)
theorem map_sample (f : P.Frame ℂ) (G : P.Gate Poly) (σ : Poly →+* ℂ) :
    σ ∘ sample f G = P.run (σ ∘ free ∘ f) (spec G σ) :=
  funext (P.run_map σ _ G)
theorem actual_sample (f : P.Frame ℂ) (G : P.Gate Poly) :
    actual ∘ sample f G = P.run f (spec G actual) := by
  rw [map_sample, show actual ∘ free ∘ f = f from funext (fun _ => actual_free _)]
theorem height_sample (f : P.Frame ℂ) {G : P.Gate Poly} {d : Emb qbar → ℝ} {H : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (d v)) (budget : Emb.Budget d H)
    {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f G) ≤ H :=
  budget.affineHeight_le (fun v z => bound_sample f (h v) z hx)
theorem packet_sample (f : P.Frame ℂ) {G : P.Gate Poly} {g : Scene} {B price : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ F, Bill (P.view g) (P.run F (spec G σ)) price) :
    P.run f (spec G actual) ∈ packet (P.layout g) B (price / Real.log 2) := by
  rw [← actual_sample]
  refine packet_of_poly _ (fun z v => bound_sample f (h v) z) ?_
  intro σ
  rw [map_sample]
  exact (hc σ _).tp
theorem actual_mat {I J : Type} (A : Matrix I J ℂ) :
    (A.map free).map actual = A :=
  Matrix.ext (fun _ _ => actual_free _)
theorem low {H : P.Gate ℂ} {r : ℝ} (h : ∀ w, LowRank r (H w)) :
    ∃ G : P.Gate Poly, spec G actual = H ∧
      (∀ σ w, LowRank r (spec G σ w)) ∧
      ∀ v w t o, Bound v (G w t o) (v.arch (logCard (Fin ⌊r⌋₊))) := by
  choose A B hmul using fun w => (h w).factor_fin
  refine ⟨fun w => (A w).map free * (B w).map free, ?_, ?_, ?_⟩
  · funext w
    rw [spec, Matrix.map_mul, actual_mat, actual_mat, hmul]
  · intro σ w
    rw [spec, Matrix.map_mul]
    refine (LowRank.mul ..).mono ?_
    rw [Fintype.card_fin]
    exact Nat.floor_le (h w).nonneg
  · intro v w t o
    exact (Bound.matMul (fun _ _ => Bound.free _) (fun _ _ => Bound.free _) t o).mono
      (by rw [add_zero, add_zero])
end Sample
open Sample
variable {P : Shape} {g : Scene} {s n : ℕ}
namespace Shape
public def cut (P : Shape) (s : ℕ) := (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg
namespace Regime
variable (R : P.Regime g s n)
include R
theorem packet_crude (f : P.Frame ℂ) (H : P.Gate ℂ) {B : ℝ} (hB : 0 ≤ B) :
    P.run f H ∈ packet (P.layout g) B ((P.aim g + 4000) / Real.log 2) := by
  let G : P.Gate Poly := fun w => (H w).map free
  have he : spec G actual = H := funext (fun _ => actual_mat _)
  rw [← he]
  exact packet_sample f (fun v _ _ _ => (Bound.free _).mono (v.arch_nonneg (by positivity)))
    (fun _ _ => R.crude ..)
variable {r : ℝ}
theorem fin_bound (hr : 0 ≤ r) (hc : r ≤ P.cut s) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg := by
  linarith only [R.rank_tiny hr hc, Real.log_nonneg R.one_le]
theorem rough_rank (f : P.Frame ℂ) {H : P.Gate ℂ} (hc : r ≤ P.cut s)
    (h : ∀ w, LowRank r (H w)) :
    Bill (P.view g) (P.run f H) (P.aim g - 10000 * Real.log s) := by
  have hr := (h Classical.ofNonempty).nonneg
  choose A B e using fun w => (h w).factor_fin
  have : (fun w => A w * B w) = H := funext e
  rw [← this]
  exact R.rough_drop (R.rank_tiny hr hc) f A B
variable (D : Program P s n)
private theorem bound_clean (q : D.Key → ℂ) (v : Emb qbar) (w : P.Rail) (t o : P.Msg) :
    Bound v (D.gate (free ∘ q) w t o) (v.arch (5 * logCard P.Msg)) := by
  refine (Bound.sum (a := 0) ?_).mono (by rw [add_zero]; exact v.arch_mono (D.paths R))
  intro p
  rw [Program.term, Program.office, Program.spine]
  repeat' with_reducible apply Bound.mul₀
  · split
    · exact Bound.one
    · exact Bound.zero
  all_goals exact Bound.free _
theorem packet_clean [NeZero n] (q : D.Key → ℂ) (f : P.Frame ℂ) {H : P.Gate ℂ}
    (hc : r ≤ P.cut s) (h : ∀ w, LowRank r (H w))
    {B : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B) :
    P.run f (D.gate q + H) ∈
      packet (P.layout g) B ((P.aim g - (s : ℝ)^(-8 : ℤ)) / Real.log 2) := by
  obtain ⟨G, hG, lowG, bG⟩ := low h
  let T := D.gate (free ∘ q)
  have m (σ : Poly →+* ℂ) : spec T σ = D.gate (σ ∘ free ∘ q) :=
    funext (fun _ => D.gate_map ..)
  have e : spec (T + G) actual = D.gate q + H := by
    rw [spec_add, m, hG, show actual ∘ free ∘ q = q from funext (fun _ => actual_free _)]
  rw [← e]
  refine packet_sample f ?_ ?_
  · intro v w t o
    have hc' : logCard (Fin ⌊r⌋₊) ≤ 5 * logCard P.Msg := by
      linarith only [R.fin_bound (h w).nonneg hc, logCard_nonneg P.Msg]
    exact ((R.bound_clean D q v w t o).add ((bG v w t o).mono (v.arch_mono hc'))).mono
      (by rw [← v.arch_add]; exact v.arch_mono hB)
  · intro σ f
    rw [spec_add, m, P.run_add]
    exact R.merge R.width (D.price R _ f) (R.rough_rank f hc (lowG σ))
end Regime
public def benchmark (P : Shape) (g : Scene) := P.aim g / Real.log 2
public def discount (s : ℕ) := (s : ℝ)^(-8 : ℤ)
theorem discount_nonneg : 0 ≤ discount s := by unfold discount; positivity
theorem half_le_log : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
theorem log_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem crude_price :
    (P.aim g + 4000) / Real.log 2 ≤ P.benchmark g + 10000 := by
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [half_le_log]
theorem discount_price :
    (P.aim g - discount s) / Real.log 2 ≤ P.benchmark g - discount s := by
  rw [benchmark, sub_div]
  exact sub_le_sub_left (le_div_self discount_nonneg (by positivity) log_le_one) _
variable {S : Type} [Fintype S]
public def model (P : Shape) {K : Type} [CommSemiring K]
    (a : P.X → Matrix S S K) (b : P.Y → Matrix S S K)
    (i : Matrix S P.Msg K) (j : Matrix P.Msg S K) (J : P.Gate K) : P.Gate K :=
  fun w => j * b w.2 * a w.1 * i + J w
section Complex
variable {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
theorem Reach.model_exists {r err : ℝ} (h : P.Reach r err a b) :
    ∃ (f : P.Frame ℂ) (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ) (J : P.Gate ℂ),
      (∀ w, LowRank (2*r) (J w)) ∧
      ∀ z, ‖P.goal z - P.run f (P.model a b i j J) z‖ ≤ Real.exp err := by
  classical
  obtain ⟨A, B, ha, hb, α, β, γ, i, j, h⟩ := h
  let J : P.Gate ℂ := fun w => j * (B w.2 * A w.1 - b w.2 * a w.1) * i
  let f : P.Frame ℂ := Sum.elim α (Sum.elim β (fun z => γ z.1 z.2.1 z.2.2))
  refine ⟨f, i, j, J, ?_, ?_⟩
  · intro w
    rw [two_mul]
    exact (((hb _).mul_sub_mul (ha _)).mul_left j).mul_right i
  · have e : P.model a b i j J = fun w => j * B w.2 * A w.1 * i := by
      funext w
      simp [model, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    intro z
    rw [z.goal_eq, norm_sub_rev, run]
    by_cases hp : z.Pass
    · rw [if_pos hp]
      specialize h z.o _ _ _ _ _ _ _ hp.1 hp.2
      unfold Panel.Right
      split
      · rename_i hr
        rw [if_pos hr] at h
        exact h
      · rename_i hr
        rw [if_neg hr] at h
        exact h
    · rw [if_neg hp, if_neg (fun hr => hp (z.pass hr)), sub_self, norm_zero]
      exact (Real.exp_pos _).le
theorem run_close {f : P.Frame ℂ} {H G : P.Gate ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp 0) (hc : ∀ w, MatSmall e (H w - G w)) (z : P.Panel) :
    ‖P.run f H z - P.run f G z‖ ≤ Real.exp e := by
  rw [run, run]
  split
  · rw [← mul_sub, ← Matrix.sub_apply]
    exact (norm_mul_le_exp
      (norm_mul_le_exp (norm_mul_le_exp (hf _) (hf _)) (hf _)) (hc ..)).trans
      (by simp)
  · simpa using (Real.exp_pos e).le
theorem Regime.close_model [NeZero n] (R : P.Regime g s n)
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ} {J : P.Gate ℂ} {f : P.Frame ℂ}
    (dim : Nat.card S = Nat.card P.Msg)
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) (hf : ∀ l, ‖f l‖ ≤ Real.exp 0)
    {r r' e cap : ℝ}
    (hJ : ∀ w, LowRank r (J w))
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    (cl : CleanNear s n (logCard P.A) P.N r' e a b) (he : e ≤ cap)
    (hc : r + 2*r' ≤ P.cut s)
    {B Q : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ packet (P.layout g) B (P.benchmark g - discount s),
      ∀ z, ‖P.run f (P.model a b i j J) z - U z‖ ≤ (2:ℝ) ^ (-Q) := by
  obtain ⟨D, q, h⟩ := cl.fit dim he ha hb hi hj
  unfold Near at h
  choose X low small using h
  have hJX (w) : LowRank (r + 2*r') ((J+X) w) := (hJ w).add (low w)
  refine ⟨_, packet_mono le_rfl discount_price (R.packet_clean D q f hc hJX hB), ?_⟩
  intro z
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine run_close hf (fun w => ?_) z
  rw [model, Pi.add_apply, Pi.add_apply, add_comm (J w) (X w), ← add_assoc,
    add_sub_add_right_eq_sub, ← sub_sub]
  exact (small w).mono hQ
end Complex
variable (a : P.X → Matrix S S qbar) (b : P.Y → Matrix S S qbar)
  (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ)
public def template (J : P.Gate Poly) : P.Gate Poly :=
  P.model (fun x => (a x).map coeff) (fun y => (b y).map coeff) (i.map free) (j.map free) J
theorem spec_template (J : P.Gate Poly)
    {σ : Poly →+* ℂ} {ι : qbar →+* ℂ} (h : ∀ z, σ (coeff z) = ι z) :
    spec (template a b i j J) σ =
      P.model (fun x => (a x).map ι) (fun y => (b y).map ι)
        ((i.map free).map σ) ((j.map free).map σ) (spec J σ) := by
  have m (A : Matrix S S qbar) : (A.map coeff).map σ = A.map ι :=
    Matrix.ext (fun _ _ => h _)
  funext w
  rw [spec, template, model, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, m, m]
  · rfl
  · exact map_add σ
public abbrev stack {X : Type} (a : X → Matrix S S qbar) :=
  fun t : X × S × S => a t.1 t.2.1 t.2.2
theorem height_template {h : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    {J : P.Gate Poly}
    (hJ : ∀ v w t o, Bound v (J w t o) (v.arch (logCard S)))
    (f : P.Frame ℂ) {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f (template a b i j J)) ≤
      Real.log 2 + 3 * logCard S + 2 * h := by
  have a_fin := Set.finite_range (stack a)
  have b_fin := Set.finite_range (stack b)
  have ba := (Emb.Budget.logsAff a_fin).mono ha
  have bb := (Emb.Budget.logsAff b_fin).mono hb
  have bs := Emb.Budget.arch (K := qbar) (logCard_nonneg S)
  have tinc := bs.add ((bs.add ((bs.add (Emb.Budget.zero.add bb)).add ba)).add Emb.Budget.zero)
  have total := (Emb.Budget.arch (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add tinc
  refine height_sample _ ?_ (total.mono (le_of_eq (by ring))) hx
  intro v w t o
  rw [template, model, Matrix.add_apply]
  refine Bound.add (Bound.matMul (Bound.matMul (Bound.matMul ?_ ?_) ?_) ?_ _ _) ?_
  · exact fun _ _ => Bound.free _
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff b_fin (w.2, k, l))
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff a_fin (w.1, k, l))
  · exact fun _ _ => Bound.free _
  · exact (hJ v w t o).mono (by linarith only [ba.nonneg v, bb.nonneg v, bs.nonneg v])
theorem Regime.sample_witness [NeZero n]
    (R : P.Regime g s n)
    (dim : Nat.card S = Nat.card P.Msg)
    {r r' err e h cap B H δ Q : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    (reach : P.Reach r err (fun x => (a x).map (↑)) (fun y => (b y).map (↑)))
    (save : Often δ (fun σ =>
      let a' x := (a x).map (fun z => (σ z : ℂ))
      let b' y := (b y).map (fun z => (σ z : ℂ))
      (∀ x, MatSmall cap (a' x)) ∧
      (∀ y, MatSmall cap (b' y)) ∧
      CleanNear s n (logCard P.A) P.N r' e a' b'))
    (he : e ≤ cap) (hr' : 0 ≤ r')
    (hc : 2*r + 2*r' ≤ P.cut s)
    (hB₀ : 0 ≤ B)
    (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hH : Real.log 2 + 3 * logCard S + 2 * h ≤ H)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ zcl {V | ∃ T, Saving (P.layout g) B (P.benchmark g + 10000)
          (P.benchmark g - discount s) H δ Q T ∧ (fun z => (T z : ℂ)) = V},
      ∀ z, ‖P.goal z - U z‖ ≤ Real.exp err := by
  obtain ⟨f, i, j, M, hM, near⟩ := reach.model_exists
  obtain ⟨J, hJ, lowJ, boundJ⟩ := low hM
  let G := template a b i j J
  refine ⟨actual ∘ sample f G, mem_zcl_of_map_grid embed (sample f G) _
    (fun _ => infinite_roots qbar) ?_ id, ?_⟩
  swap
  · rw [actual_sample, spec_template (ι := embed) _ _ _ _ _ actual_coeff,
      actual_mat, actual_mat, hJ]
    exact near
  intro x hx
  refine ⟨eval x ∘ sample f G, ⟨?_, ?_, ?_⟩, rfl⟩
  · change (embed.comp (eval x)) ∘ sample f G ∈ _
    rw [map_sample]
    exact packet_mono le_rfl crude_price (R.packet_crude _ _ hB₀)
  · have hm := R.fin_bound (hM Classical.ofNonempty).nonneg (by linarith only [hc, hr'])
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]] at hm
    exact (height_template _ _ _ _ ha hb
      (fun v w t o => (boundJ v w t o).mono (v.arch_mono hm)) f hx).trans hH
  · refine save.mono le_rfl ?_
    rintro σ ⟨ha', hb', cl⟩
    let ι := embed.comp σ.toAlgHom.toRingHom
    let φ := ι.comp (eval x)
    change ∃ U ∈ packet (P.layout g) _ _, ∀ z, ‖(φ ∘ sample f G) z - U z‖ ≤ _
    have maps (z) : φ (coeff z) = ι z := congrArg ι (eval_coeff x z)
    rw [map_sample, spec_template _ _ _ _ _ maps]
    exact R.close_model dim (fun _ _ => grid_free hx ι _) (fun _ _ => grid_free hx ι _)
      (fun _ => grid_free hx ι _) (lowJ φ) ha' hb' cl he hc hB hQ
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape Tensor Tensor.Dual Filter
public def L (D : ℝ) := D ^ (0.0001 : ℝ)
public def precision (D : ℝ) := D ^ (0.1 : ℝ)
public def θ (s : ℕ) := ((s : ℝ)^20)⁻¹
public def B (D : ℝ) := (L D)^2
public def H (s : ℕ) (D : ℝ) := (s : ℝ)^101 * D
public def Q (s : ℕ) (D : ℝ) := (s : ℝ)^300 * D
public structure Scales (s : ℕ) (D : ℝ) : Prop where
  big : 10^10 ≤ (s : ℝ)
  lo : 1 ≤ D
  wide : (s : ℝ) ≤ L D
theorem eventually_scales :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop, Scales s D := by
  filter_upwards [eventually_ge_atTop (10^10)] with s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually
      (eventually_ge_atTop (s : ℝ))] with D lo w
  exact ⟨by exact_mod_cast hs, lo, w⟩
variable {s : ℕ} {D : ℝ} (h : Scales s D)
include h
namespace Scales
theorem one_le : 1 ≤ (s : ℝ) := by linarith only [h.big]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le h.one_le
theorem Dpos : 0 < D := zero_lt_one.trans_le h.lo
theorem Lone : 1 ≤ L D := h.one_le.trans h.wide
theorem Lpos : 0 < L D := h.pos.trans_le h.wide
theorem precision_le : precision D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem L_le : L D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.0001:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem precision_pos : 0 < precision D := Real.rpow_pos_of_pos h.Dpos _
theorem B_big : 10000 ≤ B D :=
  le_trans (by linarith only [h.big, h.wide]) (le_self_pow₀ h.Lone (by decide))
theorem B_room : 23 * L D ≤ Real.log 2 * B D := by
  have hl : 46 ≤ L D := by linarith only [h.big, h.wide]
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right hl h.Lpos.le,
    mul_le_mul_of_nonneg_right half_le_log (sq_nonneg (L D))]
theorem discount_pos : 0 < discount s := zpow_pos h.pos _
theorem discount_le : discount s ≤ 1 :=
  (zpow_le_zpow_right₀ h.one_le (by decide : (-8:ℤ) ≤ 0)).trans_eq (zpow_zero _)
theorem θpos : 0 < θ s := inv_pos.mpr (pow_pos h.pos _)
theorem θle : θ s ≤ 1/4 := by
  rw [θ, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [h.big]) (le_self_pow₀ h.one_le (by decide))
theorem rate : 10^4 * √(θ s) * 10000 ≤ discount s := by
  have hs := h.pos
  rw [θ, Real.sqrt_inv, show (20:ℕ) = 10*2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity), discount, zpow_neg, zpow_ofNat]
  field_simp
  have hsq : (s : ℝ) ≤ (s : ℝ)^2 := le_self_pow₀ h.one_le (by decide)
  linarith only [hsq, h.big]
theorem ref_room :
    10^10 * B D * B D / discount s ≤ precision D * θ s := by
  have hl := h.Lpos
  have hs := h.pos
  rw [θ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
    discount, zpow_neg, zpow_ofNat, div_inv_eq_mul, B]
  calc
    _ ≤ L D * (L D)^2 * (L D)^2 * (L D)^8 * (L D)^20 := by
        gcongr
        · exact h.big.trans h.wide
        · exact h.wide
        · exact h.wide
    _ = (L D)^33 := by ring
    _ ≤ _ := by
      rw [L, precision, ← Real.rpow_mul_natCast h.Dpos.le]
      exact Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num)
theorem H_lower : D ≤ H s D :=
  le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
theorem Hpos : 0 < H s D := h.Dpos.trans_le h.H_lower
theorem Qpos : 0 < Q s D := mul_pos (pow_pos h.pos _) h.Dpos
theorem save_room :
    10^10 * B D * B D / discount s + 10^4 * H s D ≤ (1/s) * Q s D * θ s := by
  have c := h.ref_room.trans ((mul_le_of_le_one_right h.precision_pos.le
    (h.θle.trans (by norm_num))).trans (h.precision_le.trans h.H_lower))
  have hs := h.pos
  calc
    _ ≤ (1 + 10^4) * H s D := by rw [add_mul, one_mul]; gcongr
    _ ≤ (s : ℝ) * H s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Hpos.le
    _ = (s : ℝ)^102 * D := by rw [H]; ring
    _ ≤ (s : ℝ)^279 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
    _ = _ := by rw [Q, θ]; field_simp
theorem height {l : ℝ} (hl : l ≤ L D) :
    Real.log 2 + 3*l + 2 * ((s : ℝ)^100 * D) ≤ H s D := by
  have b : D ≤ (s : ℝ)^100 * D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have k : (6:ℝ) ≤ s := by linarith only [h.big]
  rw [H]
  linarith only [b, mul_le_mul_of_nonneg_right k (h.Dpos.le.trans b),
    log_le_one, hl.trans h.L_le, h.lo]
theorem save_precision {l : ℝ} (hl : l ≤ L D) :
    - ((s : ℝ)^2000000 * D) + (s : ℝ)^200 * D + 3*l + 2 ≤ Real.log 2 * -Q s D := by
  have a : D ≤ Q s D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have b : (s : ℝ)^200 * D ≤ Q s D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  have k : 7 * Q s D ≤ (s : ℝ)^2000000 * D := calc
    _ ≤ (s : ℝ) * Q s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Qpos.le
    _ = (s : ℝ)^301 * D := by rw [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  linarith only [a, b, k, hl.trans h.L_le, h.lo, mul_le_mul_of_nonneg_right log_le_one h.Qpos.le]
theorem ref_precision :
    Real.exp (-(D ^ (0.1 : ℝ))) ≤ (2 : ℝ) ^ (-precision D) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_left h.precision_pos.le log_le_one
end Scales
variable {P : Shape} {g : Scene} {n : ℕ} (R : P.Regime g s n)
include R
omit h in
theorem cut_room :
    2 * ((s : ℝ)^(-1000000 : ℤ) * Nat.card P.Msg) +
      2 * ((s : ℝ)^(-2000000 : ℤ) * Nat.card P.Msg) ≤ P.cut s := by
  rw [cut, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [R.absorb (c := 4) (by norm_num) (by decide : (-1000000:ℤ) < -50000),
    R.absorb (c := 4) (by norm_num) (by decide : (-2000000:ℤ) < -50000)]
variable (small : logCard P.Msg ≤ L D)
include small
theorem format_room : (Nat.card P.Panel : ℝ) ≤ (2:ℝ) ^ B D := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact logCard_le_iff_le_exp.mp
    (R.panel_bound.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans h.B_room))
theorem cost_room (T : P.Panel → ℂ) :
    TP (P.layout g) T (P.benchmark g + B D) := by
  refine (R.expensive T).tp.mono ?_
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [P.N_le_msg, small, h.B_room, h.Lone]
omit h R small
theorem NoBraid.assemblyStep [Transfer] : NoBraid := by
  filter_upwards [eventually_scales] with s hs
  filter_upwards [hs] with D h
  intro n _ P valid S _ _ dim small A C ha hc reach save
  obtain ⟨g, R⟩ := P.exists_regime valid (by linarith only [h.big])
  have msg : logCard P.Msg ≤ L D := by
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]]
    exact small
  have hD := h.Dpos
  obtain ⟨U, hU, near⟩ := R.sample_witness (B := B D) (H := H s D) (Q := Q s D)
    A C dim ha hc reach save
    (le_trans (neg_nonpos.mpr (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
      (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
    (mul_nonneg (zpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
    (by rw [dim]; exact cut_room R)
    (by linarith only [h.B_big])
    (by linarith only [h.B_room, msg, log_le_one, h.Lone])
    (h.height small) (h.save_precision small)
  exact Transfer.obstruction (P.isTarget g) R.width
    (by linarith only [h.B_big]) (format_room h R msg)
    h.discount_pos h.discount_le (by norm_num) h.B_big (cost_room h R msg)
    h.θpos h.θle h.rate h.Hpos.le (by positivity) h.Qpos.le h.precision_pos.le
    h.save_room h.ref_room hU (fun z => (near z).trans h.ref_precision)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end

theorem OMA.solution : OMA.R_mo_429877_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro hT
  let := hT
  exact OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep

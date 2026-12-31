import OMAReductions.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2_H1_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical SimpleGraph Finset
open OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle
namespace GridObstruction

abbrev I := Fin 5
abbrev J := Fin 4
abbrev K := I × J
abbrev W := I ⊕ J

-- A square grid on the flat torus and its dual, with compatible signs.
abbrev X (n : ℕ) := ZMod n × ZMod n
abbrev E (n : ℕ) := Bool × X n
variable {n : ℕ} [NeZero n]

def p (n : ℕ) : X n := (1,0)
def q (n : ℕ) : X n := (0,1)
def a (e : E n) := e.2
def b (e : E n) := e.2 + if e.1 then q n else p n
def c (e : E n) := if e.1 then e.2 else e.2 - q n
def d (e : E n) := if e.1 then e.2 - p n else e.2
def D (u : X n → ℝ) (e : E n) := u (b e) - u (a e)
def T (v : X n → ℝ) (e : E n) := v (d e) - v (c e)

lemma constant_grid {α : Type} (f : X n → α)
    (h : ∀ e, f (a e) = f (b e)) (x y : X n) : f x = f y := by
  suffices ∀ z, f z = f (0,0) from (this x).trans (this y).symm
  rintro ⟨i,j⟩
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective i
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective j
  induction j with
  | succ j ih =>
    rw [Nat.cast_succ, ← ih]
    have H := (h (true,((i : ZMod n),(j : ZMod n)))).symm
    simpa [a,b,q] using H
  | zero =>
    rw [Nat.cast_zero]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, ← ih]
      have H := (h (false,((i : ZMod n),0))).symm
      simpa [a,b,p] using H

lemma orth (u v : X n → ℝ) : ∑ e, D u e * T v e = 0 := by
  have shift (z : X n) (f : X n → ℝ) :
      ∑ x, f (x - z) = ∑ x, f x := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-z)) f
  have h₁ := shift (q n) (fun x => (u (x + q n + p n) - u (x + q n)) * v x)
  have h₂ := shift (p n) (fun x => (u (x + p n + q n) - u (x + p n)) * v x)
  simp only [sub_add_cancel] at h₁ h₂
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [D,T,a,b,c,d, Bool.false_eq_true, if_false, if_true, mul_sub,
    sum_sub_distrib]
  rw [h₁,h₂]
  simp_rw [show ∀ x : X n, x + q n + p n = x + p n + q n from fun x => by abel,
    sub_mul, sum_sub_distrib]
  ring

def Linked (s : Set (X n)) : Prop :=
  ∀ f : X n → Prop, (∀ e, a e ∈ s → b e ∈ s → (f (a e) ↔ f (b e))) →
    ∀ x ∈ s, ∀ y ∈ s, f x → f y

def Across (l : X n → W) (g : K → E n) : Prop :=
  ∀ k, (l (a (g k)) = .inl k.1 ∧ l (b (g k)) = .inr k.2) ∨
       (l (b (g k)) = .inl k.1 ∧ l (a (g k)) = .inr k.2)

omit [NeZero n] in
lemma Across.inj {l : X n → W} {g : K → E n} (h : Across l g) :
    Function.Injective g := by
  intro i j hij
  have hi := h i
  rw [hij] at hi
  have hj := h j
  apply Prod.ext <;> grind

def Free (l : X n → W) (g : K → E n) (v : X n → ℝ) :=
  ∀ e, e ∉ Set.range g → l (a e) ≠ l (b e) → v (c e) = v (d e)

-- Any nonzero circulation across the chosen bridges uses at least four.
lemma circulation {l : X n → W} {g : K → E n} (h : Across l g)
    {v : X n → ℝ} (hv : Free l g v) (k : K) (hk : T v (g k) ≠ 0) :
    4 ≤ (univ.filter fun i => T v (g i) ≠ 0).card := by
  have cut (f : W → ℝ) : ∑ i, D (f ∘ l) (g i) * T v (g i) = 0 := by
    rw [← sum_image (g := g) (f := fun e => D (f ∘ l) e * T v e) h.inj.injOn]
    refine (sum_subset (subset_univ (univ.image g)) ?_).trans (orth (f ∘ l) v)
    intro e _ he
    by_cases hh : l (a e) = l (b e)
    · simp [D,hh]
    · have := hv e (by simpa [Set.mem_range] using he) hh
      simp [T,this]
  let S := univ.filter fun i => T v (g i) ≠ 0
  have other (f : W → ℝ) (i : K) (hi : i ∈ S)
      (hf : f (.inl i.1) ≠ f (.inr i.2)) :
      ∃ j ∈ S, j ≠ i ∧ f (.inl j.1) ≠ f (.inr j.2) := by
    by_contra! hn
    have hz := cut f
    rw [sum_eq_single i] at hz
    · have ht := (mem_filter.mp hi).2
      rcases h i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        simp [D,ha,hb,ht,sub_eq_zero,hf,hf.symm] at hz
    · intro j _ hji
      by_cases hj : T v (g j) = 0
      · simp [hj]
      have he := hn j (mem_filter.mpr ⟨mem_univ _,hj⟩) hji
      rcases h j with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [D,ha,hb,he]
    · simp
  have col (i : K) (hi : i ∈ S) : ∃ j ∈ S, j ≠ i ∧ j.2 = i.2 := by
    obtain ⟨j,hj,hne,hf⟩ := other (fun w => if w = .inr i.2 then 1 else 0) i hi (by simp)
    exact ⟨j,hj,hne,by by_contra h'; simp [h'] at hf⟩
  have hks : k ∈ S := mem_filter.mpr ⟨mem_univ _,hk⟩
  obtain ⟨i,hi,hik,hf⟩ := other (fun w => if w = .inl k.1 then 1 else 0) k hks (by simp)
  have hi' : i.2 ≠ k.2 := by
    intro he
    apply hik
    exact Prod.ext (by by_contra h'; simp [h'] at hf) he
  obtain ⟨j,hj,hjk,ej⟩ := col k hks
  obtain ⟨r,hr,hri,er⟩ := col i hi
  have hsub : ({k,i,j,r} : Finset K) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hks
    · exact hi
    · exact hj
    · exact hr
  have hc : ({k,i,j,r} : Finset K).card = 4 := by
    have hkr : k ≠ r := by
      intro h
      exact hi' (((congrArg Prod.snd h).trans er).symm)
    have hij : i ≠ j := by
      intro h
      exact hi' ((congrArg Prod.snd h).trans ej)
    have hjr : j ≠ r := by
      intro h
      have h1 : j.2 = i.2 := (congrArg Prod.snd h).trans er
      exact hi' (h1.symm.trans ej)
    have h1 : k ∉ ({i,j,r} : Finset K) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hik, Ne.symm hjk, hkr⟩
    have h2 : i ∉ ({j,r} : Finset K) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hij, Ne.symm hri⟩
    have h3 : j ∉ ({r} : Finset K) := by
      simpa using hjr
    rw [show ({k,i,j,r} : Finset K) = insert k (insert i (insert j {r})) by rfl,
      card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
      card_singleton]
  exact hc.ge.trans (card_le_card hsub)

lemma samples {l : X n → W} {g : K → E n} (h : Across l g) :
    ∃ F : Finset (X n), F.Nonempty ∧ F.card ≤ 10 ∧
      ∀ v, Free l g v → (∀ x ∈ F, v x = 0) → ∀ k, T v (g k) = 0 := by
  let z : X n → ({v // Free l g v} → ℝ) := fun x v => v.val x
  let r : X n → X n := fun x => Function.invFun z (z x)
  have rep (x : X n) (v) (hv : Free l g v) : v (r x) = v x :=
    congrFun (Function.invFun_eq ⟨x,rfl⟩ : z (r x) = z x) ⟨v,hv⟩
  let w (x y : X n) : ℝ := if r y = x then 1 else 0
  have hw (x) : Free l g (w x) := by
    intro e he hl
    have eq : z (c e) = z (d e) := funext fun v => v.property e he hl
    simp [w,r,eq]
  let F := univ.filter fun x => ∃ k, T (w x) (g k) ≠ 0
  have bound : F.card ≤ 10 := by
    let S (x : X n) := univ.filter fun k => T (w x) (g k) ≠ 0
    have ub (k : K) :
        (F.filter fun x => k ∈ S x).card ≤ 2 := by
      have hs : (F.filter fun x => k ∈ S x) ⊆ {r (c (g k)),r (d (g k))} := by
        intro x hx
        have hx' := (mem_filter.mp (mem_filter.mp hx).2).2
        by_contra hn
        simp at hn
        simp [T,w,Ne.symm hn.1,Ne.symm hn.2] at hx'
      exact (card_le_card hs).trans (card_insert_le _ _ |>.trans (by simp))
    have H : F.card * 4 ≤ 20 * 2 := calc
      _ = ∑ _x ∈ F, 4 := by simp
      _ ≤ ∑ x ∈ F, (S x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨k,hk⟩ := (mem_filter.mp hx).2
        exact circulation h (hw x) k hk
      _ = ∑ x ∈ F, ∑ k : K, if k ∈ S x then 1 else 0 := by simp
      _ = ∑ k : K, (F.filter fun x => k ∈ S x).card := by
        rw [sum_comm]; simp
      _ ≤ ∑ _k : K, 2 := sum_le_sum fun k _ => ub k
      _ = _ := by simp [K,I,J]
    omega
  have kill (v) (hv : Free l g v) (hv' : ∀ x ∈ F, v x = 0) (k) :
      T v (g k) = 0 := by
    by_cases he : r (c (g k)) = r (d (g k))
    · rw [T, ← rep _ v hv, ← rep (c (g k)) v hv, he, sub_self]
    have h₁ : r (c (g k)) ∈ F := mem_filter.mpr ⟨mem_univ _,k,by simp [T,w,Ne.symm he]⟩
    have h₂ : r (d (g k)) ∈ F := mem_filter.mpr ⟨mem_univ _,k,by simp [T,w,he]⟩
    rw [T, ← rep _ v hv, ← rep (c (g k)) v hv, hv' _ h₂,hv' _ h₁,sub_self]
  by_cases hn : F.Nonempty
  · exact ⟨F,hn,bound,kill⟩
  · exact ⟨{0},by simp,by simp,fun v hv _ => kill v hv fun x hx => (hn ⟨x,hx⟩).elim⟩

-- Mix the two gradients on monochromatic edges. Orthogonality turns
-- the homogeneous equations into a sum of squares.
def mix (l : X n → W) (u v : X n → ℝ) (e : E n) :=
  (if l (a e) = l (b e) then D u e else 0) + T v e

lemma rigidity {l : X n → W} {g : K → E n} (h : Across l g)
    (hl : ∀ i, Linked {x | l x = i}) (o : W → X n) (ho : ∀ i, l (o i) = i)
    {F : Finset (X n)} (hne : F.Nonempty)
    (hf : ∀ v, Free l g v → (∀ x ∈ F, v x = 0) → ∀ k, T v (g k) = 0)
    (u v : X n → ℝ) (hm : ∀ e, e ∉ Set.range g → mix l u v e = 0)
    (hu : ∀ i, u (o i) = 0) (hv : ∀ x ∈ F, v x = 0) : u = 0 ∧ v = 0 := by
  have free : Free l g v := by
    intro e he hl'
    have hz := hm e he
    simp [mix,hl',T,sub_eq_zero] at hz
    exact hz.symm
  have sq (e) : D u e * T v e = -(T v e)^2 := by
    by_cases he : e ∈ Set.range g
    · obtain ⟨k,rfl⟩ := he
      simp [hf v free hv]
    by_cases heq : l (a e) = l (b e)
    · have hz := hm e he
      rw [mix,if_pos heq] at hz
      rw [eq_neg_of_add_eq_zero_left hz]; ring
    simp [T,free e he heq]
  have hz := orth u v
  simp_rw [sq,sum_neg_distrib,neg_eq_zero] at hz
  have ht (e) : T v e = 0 := by
    have hh := (sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg (T v e))).mp hz e (mem_univ _)
    exact sq_eq_zero_iff.mp hh
  constructor
  · funext x
    refine hl (l x) (fun y => u y = 0) ?_ (o (l x)) (ho _) x rfl (hu _)
    intro e ha hb
    have heq : l (a e) = l (b e) := Eq.trans ha (Eq.symm hb)
    have he : e ∉ Set.range g := by
      rintro ⟨k,rfl⟩
      rcases h k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂] at heq
    have hz' := hm e he
    simp [mix,heq,ht,D,sub_eq_zero] at hz'
    rw [hz']
  · obtain ⟨y,hy⟩ := hne
    funext x
    refine (constant_grid v ?_ x y).trans (hv _ hy)
    rintro ⟨flag,z⟩
    cases flag
    · simpa [a,b,c,d,T,sub_eq_zero] using ht (true,z + p n)
    · simpa [a,b,c,d,T,sub_eq_zero,eq_comm] using ht (false,z + q n)

theorem no_grid (l : X n → W) (g : K → E n) (h : Across l g)
    (hl : ∀ i, Linked {x | l x = i}) (hs : Function.Surjective l) : False := by
  choose o ho using hs
  obtain ⟨F,hne,hcard,hf⟩ := samples h
  let B := univ.image g
  have hB : B.card = 20 := by unfold B; rw [card_image_of_injective _ h.inj]; simp [K,I,J]
  let A := Bᶜ
  have hc : A.card + 20 = 2 * Fintype.card (X n) := by
    rw [← hB,show A = Bᶜ from rfl,card_compl_add_card]
    simp [E]
  let L : ((X n → ℝ) × (X n → ℝ)) →ₗ[ℝ]
      ((↥A → ℝ) × (W → ℝ) × (↥F → ℝ)) :=
    { toFun := fun t => (fun e => mix l t.1 t.2 e, fun i => t.1 (o i), fun x => t.2 x)
      map_add' := by
        intro x y
        refine Prod.ext (funext fun e => ?_) (Prod.ext rfl rfl)
        change mix l (x.1+y.1) (x.2+y.2) e = mix l x.1 x.2 e + mix l y.1 y.2 e
        simp only [mix,D,T,Pi.add_apply]; split <;> ring
      map_smul' := by
        intro t x
        refine Prod.ext (funext fun e => ?_) (Prod.ext rfl rfl)
        change mix l (t • x.1) (t • x.2) e = t * mix l x.1 x.2 e
        simp only [mix,D,T,Pi.smul_apply,smul_eq_mul]; split <;> ring }
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,v⟩ hz
    have ht := rigidity h hl o ho hne hf u v
      (fun e he => congrFun (congrArg Prod.fst hz) ⟨e,by simpa [A,B,Set.mem_range] using he⟩)
      (fun i => congrFun (congrArg (fun t => t.2.1) hz) i)
      (fun x hx => congrFun (congrArg (fun t => t.2.2) hz) ⟨x,hx⟩)
    exact Prod.ext ht.1 ht.2
  have hb := LinearMap.finrank_le_finrank_of_injective hin
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] at hb
  have hw : Fintype.card W = 9 := by simp [W,I,J]
  omega

-- Discretization using overlapping open squares.
def coord (i : ZMod n) : UnitAddCircle := ↑((i.val : ℝ) / n)
def point (x : X n) : Torus := (coord x.1,coord x.2)
def mesh (n : ℕ) : ℝ := 1 / n
def patch (n : ℕ) [NeZero n] (S : Set Torus) : Set (X n) :=
  {x | point x ∈ Metric.thickening (mesh n) S}

lemma cover_one (y : UnitAddCircle) : ∃ i : ZMod n, dist (coord i) y < mesh n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let t := AddCircle.equivIco (1 : ℝ) 0 y
  have ht : (t.val : UnitAddCircle) = y := AddCircle.coe_equivIco
  have ht₀ : 0 ≤ t.val := t.property.1
  have ht₁ : t.val < 1 := by simpa using t.property.2
  let k := ⌊t.val * n⌋₊
  have hk : (k : ℝ) ≤ t.val * n := Nat.floor_le (mul_nonneg ht₀ hn.le)
  have hk' : t.val * n < k + (1 : ℝ) := Nat.lt_floor_add_one _
  have hkn : k < n := by exact_mod_cast hk.trans_lt (by nlinarith : t.val * n < n)
  refine ⟨k,?_⟩
  rw [← ht,coord,ZMod.val_natCast,Nat.mod_eq_of_lt hkn,dist_eq_norm,← AddCircle.coe_sub]
  refine lt_of_le_of_lt (QuotientAddGroup.norm_mk_le_norm) ?_
  rw [Real.norm_eq_abs,abs_lt,mesh]
  constructor <;> field_simp <;> linarith

lemma cover (y : Torus) : ∃ x : X n, dist (point x) y < mesh n := by
  obtain ⟨i,hi⟩ := cover_one (n := n) y.1
  obtain ⟨j,hj⟩ := cover_one (n := n) y.2
  exact ⟨(i,j),by rw [Prod.dist_eq]; exact max_lt hi hj⟩

lemma nearby (i j : ZMod n) (y : UnitAddCircle)
    (hi : dist (coord i) y < mesh n) (hj : dist (coord j) y < mesh n) :
    i = j ∨ i = j + 1 ∨ j = i + 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd := (dist_triangle_right (coord i) (coord j) y).trans_lt (add_lt_add hi hj)
  rw [coord,coord,dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,abs_lt,mesh] at hd
  let k : ℤ := round ((i.val : ℝ) / n - (j.val : ℝ) / n)
  have hb : -2 < (i.val : ℤ) - j.val - k * n ∧ (i.val : ℤ) - j.val - k * n < 2 := by
    suffices -2 < (i.val : ℝ) - j.val - k * n ∧ (i.val : ℝ) - j.val - k * n < 2 by
      exact_mod_cast this
    change -(1/(n : ℝ)+1/n) < i.val/(n : ℝ) - j.val/(n : ℝ) - k ∧
      i.val/(n : ℝ) - j.val/(n : ℝ) - k < 1/n + 1/n at hd
    obtain ⟨h₁,h₂⟩ := hd
    field_simp at h₁ h₂
    constructor <;> linarith
  let m : ℤ := (i.val : ℤ) - j.val - k * n
  have hm : (m : ZMod n) = i - j := by simp [m]
  have cases' : m = 0 ∨ m = 1 ∨ m = -1 := by unfold m; omega
  rcases cases' with h|h|h
  · left; apply sub_eq_zero.mp; rw [← hm,h]; simp
  · right; left; apply sub_eq_iff_eq_add'.mp; rw [← hm,h]; simp
  · right; right; apply sub_eq_iff_eq_add'.mp; rw [← neg_sub,← hm,h]; simp

lemma patch_link {S : Set Torus} (hs : IsPreconnected S) : Linked (patch n S) := by
  intro f hf x hx y hy hfx
  have localEq (t : Torus) (ht : t ∈ S) (u v : X n)
      (hu : dist (point u) t < mesh n) (hv : dist (point v) t < mesh n) : f u ↔ f v := by
    have mem (w : X n) (hw : dist (point w) t < mesh n) : w ∈ patch n S :=
      Metric.mem_thickening_iff.mpr ⟨t,ht,hw⟩
    have step (w z : X n) (hw : w ∈ patch n S) (hz : z ∈ patch n S)
        (he : z = w + p n ∨ z = w + q n) : f w ↔ f z := by
      rcases he with rfl|rfl
      · exact hf (false,w) hw hz
      · exact hf (true,w) hw hz
    have hu' := mem u hu
    have hv' := mem v hv
    rw [Prod.dist_eq,max_lt_iff] at hu hv
    have hm : (v.1,u.2) ∈ patch n S := mem _ (by rw [Prod.dist_eq]; exact max_lt hv.1 hu.2)
    refine Iff.trans (b := f (v.1,u.2)) ?_ ?_
    · rcases nearby u.1 v.1 t.1 hu.1 hv.1 with e|e|e
      · rw [← e]
      · exact (step _ _ hm hu' (.inl (Prod.ext e (by simp [p])))).symm
      · exact step _ _ hu' hm (.inl (Prod.ext e (by simp [p])))
    · rcases nearby u.2 v.2 t.2 hu.2 hv.2 with e|e|e
      · rw [e]
      · exact (step _ _ hv' hm (.inr (Prod.ext (by simp [q]) e))).symm
      · exact step _ _ hm hv' (.inr (Prod.ext (by simp [q]) e))
  choose r hr using (cover (n := n))
  obtain ⟨s,hs',hxs⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨t,ht,hyt⟩ := Metric.mem_thickening_iff.mp hy
  have H : f (r s) ↔ f (r t) := by
    refine hs.induction₂ (fun u v => f (r u) ↔ f (r v)) ?_ ?_ ?_ hs' ht
    · intro z hz
      have op : IsOpen {w : Torus | dist (point (r z)) w < mesh n} :=
        isOpen_lt (continuous_const.dist continuous_id) continuous_const
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (op.mem_nhds (show z ∈ {w | dist (point (r z)) w < mesh n} from hr z))] with w hw hw'
      exact localEq w hw _ _ hw' (hr w)
    · exact fun _ _ _ _ _ _ => Iff.trans
    · exact fun _ _ _ _ => Iff.symm
  exact (localEq t ht _ _ (hr t) hyt).mp (H.mp ((localEq s hs' _ _ hxs (hr s)).mp hfx))

lemma fine {α : Type} [Fintype α] [Nonempty α] (S : α → Set Torus)
    (hc : ∀ i, IsCompact (S i)) :
    ∃ n : ℕ, ∃ hn : NeZero n, ∀ i j, Disjoint (S i) (S j) →
      Disjoint (@patch n hn (S i)) (@patch n hn (S j)) := by
  have aux (ij : α × α) : ∃ δ : ℝ, 0 < δ ∧ (Disjoint (S ij.1) (S ij.2) →
      Disjoint (Metric.thickening δ (S ij.1)) (Metric.thickening δ (S ij.2))) := by
    by_cases h : Disjoint (S ij.1) (S ij.2)
    · obtain ⟨δ,hδ,hd⟩ := h.exists_thickenings (hc _) (hc _).isClosed
      exact ⟨δ,hδ,fun _ => hd⟩
    exact ⟨1,one_pos,fun e => (h e).elim⟩
  choose δ hd he using aux
  obtain ⟨ij,_,hm⟩ := exists_min_image univ δ univ_nonempty
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ ij)
  have hn' : 0 < (n : ℝ) := lt_trans (by have := hd ij; positivity) hn
  let inst : NeZero n := ⟨(show 0 < n by exact_mod_cast hn').ne'⟩
  refine ⟨n,inst,fun i j h => Set.disjoint_left.mpr ?_⟩
  have hlt : mesh n < δ (i,j) := by
    apply lt_of_lt_of_le _ (hm (i,j) (mem_univ _))
    rw [mesh,div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ (hd ij)).mp hn
  intro x hx hy
  have sub (s : Set Torus) (hh : x ∈ patch n s) : point x ∈ Metric.thickening (δ (i,j)) s := by
    obtain ⟨z,hz,he'⟩ := Metric.mem_thickening_iff.mp hh
    exact Metric.mem_thickening_iff.mpr ⟨z,hz,he'.trans hlt⟩
  exact Set.disjoint_left.mp (he (i,j) h) (sub _ hx) (sub _ hy)

def Touch (x y : X n) := ∃ e, (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)

def Family (s : W → Set (X n)) :=
  (∀ i, Linked (s i)) ∧ (∀ i, (s i).Nonempty) ∧
  ∀ i j x, x ∈ s i → x ∈ s j → i = j

lemma grow (s t : W → Set (X n)) (hs : Family s) (hst : s ≤ t) :
    ∃ u, Family u ∧ s ≤ u ∧ u ≤ t ∧
      ∀ i x y, x ∈ u i → Touch x y → y ∈ t i → ∃ j, y ∈ u j := by
  let A := {u | Family (n := n) u ∧ s ≤ u ∧ u ≤ t}
  obtain ⟨u,hu,hm⟩ := A.toFinite.exists_maximal ⟨s,hs,le_rfl,hst⟩
  obtain ⟨⟨hc,hn,hd⟩,hsu,hut⟩ := hu
  refine ⟨u,⟨hc,hn,hd⟩,hsu,hut,?_⟩
  intro i x y hx hxy hy
  by_contra! he
  let v : W → Set (X n) := fun j => {z | z ∈ u j ∨ (j = i ∧ z = y)}
  have huv : u ≤ v := fun j z hz => Or.inl hz
  have hv : v ∈ A := by
    refine ⟨⟨?_,fun j => (hn j).mono (huv j),?_⟩,hsu.trans huv,?_⟩
    · intro j f hf
      have ho := hc j f (fun e h₁ h₂ => hf e (huv _ h₁) (huv _ h₂))
      by_cases hj : j = i
      · subst j
        have hiff : f x ↔ f y := by
          have vy : y ∈ v i := Or.inr ⟨rfl,rfl⟩
          have vx := huv i hx
          obtain ⟨e,⟨ha,hb⟩|⟨ha,hb⟩⟩ := hxy
          · subst x; subst y; exact hf e vx vy
          · subst y; subst x; exact (hf e vy vx).symm
        intro z hz w hw
        rcases hz with hz|⟨_,rfl⟩ <;> rcases hw with hw|⟨_,rfl⟩
        · exact ho _ hz _ hw
        · exact fun h => hiff.mp (ho _ hz _ hx h)
        · exact fun h => ho _ hx _ hw (hiff.mpr h)
        · exact id
      intro z hz w hw
      have back (x) (h : x ∈ v j) : x ∈ u j := by
        rcases h with h|⟨h,_⟩
        · exact h
        exact (hj h).elim
      exact ho _ (back _ hz) _ (back _ hw)
    · intro j k z hj hk
      rcases hj with hj|⟨rfl,rfl⟩ <;> rcases hk with hk|⟨hk',hk''⟩
      · exact hd _ _ _ hj hk
      · exact (he j (hk'' ▸ hj)).elim
      · exact (he k hk).elim
      · exact hk'.symm
    · intro j z hz
      rcases hz with hz|⟨rfl,rfl⟩
      · exact hut _ hz
      · exact hy
  exact he i (hm hv huv i (show y ∈ v i from Or.inr ⟨rfl,rfl⟩))

lemma grid_minor (s : W → Set (X n)) (m : K → Set (X n)) (hs : Family s)
    (hc : ∀ k, Linked (m k))
    (hi : ∀ k, (m k ∩ s (.inl k.1)).Nonempty)
    (hj : ∀ k, (m k ∩ s (.inr k.2)).Nonempty)
    (hd : ∀ k w x, x ∈ m k → x ∈ s w → w = .inl k.1 ∨ w = .inr k.2)
    (hm : ∀ k k' x, x ∈ m k → x ∈ m k' → k = k') : False := by
  let t (w : W) := {x | x ∈ s w ∨ ∃ k, w = .inl k.1 ∧ x ∈ m k}
  obtain ⟨u,hu,hsu,hut,hgrow⟩ := grow s t hs fun _ _ h => Or.inl h
  have bridge (k : K) : ∃ x ∈ u (.inl k.1), ∃ y ∈ u (.inr k.2), Touch x y := by
    by_contra hno
    have step (x y) (hxy : Touch x y) (hx : x ∈ u (.inl k.1)) (hy : y ∈ m k) :
        y ∈ u (.inl k.1) := by
      obtain ⟨w,hw⟩ := hgrow _ _ _ hx hxy (Or.inr ⟨k,rfl,hy⟩)
      rcases hut w hw with h|⟨k',rfl,h⟩
      · rcases hd _ _ _ hy h with rfl|rfl
        · exact hw
        · exact (hno ⟨x,hx,y,hw,hxy⟩).elim
      · rwa [hm _ _ _ hy h]
    obtain ⟨x,hx,hx'⟩ := hi k
    obtain ⟨y,hy,hy'⟩ := hj k
    have hh := hc k (fun z => z ∈ u (.inl k.1))
      (fun e ha hb => ⟨fun h => step _ _ ⟨e,.inl ⟨rfl,rfl⟩⟩ h hb,
        fun h => step _ _ ⟨e,.inr ⟨rfl,rfl⟩⟩ h ha⟩) x hx y hy (hsu _ hx')
    exact Sum.inl_ne_inr (hu.2.2 _ _ _ hh (hsu _ hy'))
  obtain ⟨v,hv,huv,_,hfull⟩ := grow u (fun _ => Set.univ) hu (fun _ => Set.subset_univ _)
  have total (x : X n) : ∃ i, x ∈ v i := by
    obtain ⟨y,hy⟩ := hv.2.1 (.inl 0)
    have eq := constant_grid (fun z => ∃ i, z ∈ v i) (fun e => propext
      ⟨by rintro ⟨i,hi⟩; exact hfull i _ _ hi ⟨e,.inl ⟨rfl,rfl⟩⟩ trivial,
       by rintro ⟨i,hi⟩; exact hfull i _ _ hi ⟨e,.inr ⟨rfl,rfl⟩⟩ trivial⟩) y x
    exact eq.mp ⟨_,hy⟩
  choose l hl using total
  have eq (i) (x) (hx : x ∈ v i) : l x = i := hv.2.2 _ _ _ (hl x) hx
  have hg (k : K) : ∃ e : E n, (l (a e) = .inl k.1 ∧ l (b e) = .inr k.2) ∨
      (l (b e) = .inl k.1 ∧ l (a e) = .inr k.2) := by
    obtain ⟨x,hx,y,hy,e,he⟩ := bridge k
    have hx' := eq _ _ (huv _ hx)
    have hy' := eq _ _ (huv _ hy)
    exact ⟨e,by grind⟩
  choose g hg' using hg
  apply no_grid l g hg'
  · intro i
    have : {x | l x = i} = v i := by
      ext x
      exact ⟨fun h => (show l x = i from h) ▸ hl x,eq i x⟩
    rw [this]; exact hv.1 i
  intro i
  obtain ⟨x,hx⟩ := hv.2.1 i
  exact ⟨x,eq _ _ hx⟩

lemma obstruction (s : W → Set Torus) (m : K → Set Torus)
    (hs : ∀ w, IsCompact (s w) ∧ IsConnected (s w))
    (hm : ∀ k, IsCompact (m k) ∧ IsConnected (m k))
    (hi : ∀ k, (m k ∩ s (.inl k.1)).Nonempty)
    (hj : ∀ k, (m k ∩ s (.inr k.2)).Nonempty)
    (hd : ∀ w z x, x ∈ s w → x ∈ s z → w = z)
    (he : ∀ k w x, x ∈ m k → x ∈ s w → w = .inl k.1 ∨ w = .inr k.2)
    (hf : ∀ k k' x, x ∈ m k → x ∈ m k' → k = k') : False := by
  let S : W ⊕ K → Set Torus := Sum.elim s m
  obtain ⟨n,hn,h⟩ := fine S (by rintro (w|k); exact (hs w).1; exact (hm k).1)
  let inst : NeZero n := hn
  have meet {U V : Set Torus} (hu : (U ∩ V).Nonempty) :
      (patch n U ∩ patch n V).Nonempty := by
    obtain ⟨y,hy,hy'⟩ := hu
    obtain ⟨x,hx⟩ := cover (n := n) y
    exact ⟨x,Metric.mem_thickening_iff.mpr ⟨y,hy,hx⟩,Metric.mem_thickening_iff.mpr ⟨y,hy',hx⟩⟩
  have lift' (i j) (x) (hx : x ∈ patch n (S i)) (hx' : x ∈ patch n (S j)) :
      ∃ y, y ∈ S i ∧ y ∈ S j := by
    by_contra! H
    exact Set.disjoint_left.mp (h i j (Set.disjoint_left.mpr H)) hx hx'
  apply grid_minor (fun i => patch n (s i)) (fun k => patch n (m k))
  · refine ⟨fun i => patch_link (hs i).2.2,?_,?_⟩
    · intro i
      exact (meet (U := s i) (V := s i) (by simpa using (hs i).2.1)).mono Set.inter_subset_left
    intro i j x hx hy
    obtain ⟨y,h₁,h₂⟩ := lift' (.inl i) (.inl j) x hx hy
    exact hd i j y h₁ h₂
  · exact fun k => patch_link (hm k).2.2
  · exact fun k => meet (hi k)
  · exact fun k => meet (hj k)
  · intro k w x hx hy
    obtain ⟨y,h₁,h₂⟩ := lift' (.inr k) (.inl w) x hx hy
    exact he k w y h₁ h₂
  intro i j x hx hy
  obtain ⟨y,h₁,h₂⟩ := lift' (.inr i) (.inr j) x hx hy
  exact hf i j y h₁ h₂

abbrev U : Type := ↥unitInterval
def mid (t : U) := 0 < t ∧ t < 1

lemma alternatives (t : U) : t = 0 ∨ t = 1 ∨ mid t := by
  have h : (0 : U) ≤ t := t.property.1
  have h' : t ≤ (1 : U) := t.property.2
  exact h.eq_or_lt.elim (fun e => Or.inl e.symm)
    (fun a => Or.inr (h'.eq_or_lt.imp_right fun b => ⟨a,b⟩))

lemma strands (B : W → Set Torus) (f : K → U → Torus)
    (hb : ∀ w, IsCompact (B w) ∧ IsConnected (B w))
    (hd : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (hc : ∀ k, Continuous (f k))
    (h₀ : ∀ k, f k 0 ∈ B (.inl k.1)) (h₁ : ∀ k, f k 1 ∈ B (.inr k.2))
    (ha : ∀ k t, mid t → ∀ w, f k t ∉ B w)
    (hi : ∀ k t, mid t → ∀ j u, mid u → f k t = f j u → k = j ∧ t = u) : False := by
  let r : U := ⟨1/3,by norm_num [unitInterval]⟩
  let s : U := ⟨2/3,by norm_num [unitInterval]⟩
  have hr : (0 : U) < r := by change (0 : ℝ) < 1/3; norm_num
  have hs : s < (1 : U) := by change (2 : ℝ)/3 < 1; norm_num
  have hrs : r < s := by change (1 : ℝ)/3 < 2/3; norm_num
  let tail' (w : W) (k : K) (t : U) :=
    (w = .inl k.1 ∧ t ≤ r) ∨ (w = .inr k.2 ∧ s ≤ t)
  let P (w : W) (k : K) := B w ∪ f k '' {t | tail' w k t}
  let S (w : W) := ⋃ k, P w k
  let M (k : K) := f k '' Set.Icc r s
  have good (w k) : IsCompact (P w k) ∧ IsPreconnected (P w k) := by
    by_cases hl : w = .inl k.1
    · subst w
      have eq : P (.inl k.1) k = B (.inl k.1) ∪ f k '' Set.Iic r := by
        simp [P,tail',Set.Iic_def]
      rw [eq]
      exact ⟨(hb _).1.union (isClosed_Iic.isCompact.image (hc _)),
        (hb _).2.2.union' ⟨_,h₀ k,0,hr.le,rfl⟩
          ((isConnected_Iic).2.image _ (hc k).continuousOn)⟩
    by_cases hu : w = .inr k.2
    · subst w
      have eq : P (.inr k.2) k = B (.inr k.2) ∪ f k '' Set.Ici s := by
        simp [P,tail',Set.Ici_def]
      rw [eq]
      exact ⟨(hb _).1.union (isClosed_Ici.isCompact.image (hc _)),
        (hb _).2.2.union' ⟨_,h₁ k,1,hs.le,rfl⟩
          ((isConnected_Ici).2.image _ (hc k).continuousOn)⟩
    simpa [P,tail',hl,hu] using And.intro (hb w).1 (hb w).2.2
  have split' (w x) (hx : x ∈ S w) :
      x ∈ B w ∨ ∃ k t, mid t ∧ tail' w k t ∧ f k t = x := by
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    rcases hk with h|⟨t,ht,rfl⟩
    · exact Or.inl h
    change tail' w k t at ht
    rcases alternatives t with rfl|rfl|hm
    · have hw : w = .inl k.1 := (ht.resolve_right fun h => (hr.trans hrs).not_ge h.2).1
      rw [hw]; exact Or.inl (h₀ k)
    · have hw : w = .inr k.2 := (ht.resolve_left fun h => (hrs.trans hs).not_ge h.2).1
      rw [hw]; exact Or.inl (h₁ k)
    exact Or.inr ⟨k,t,hm,ht,rfl⟩
  have hm (t : U) (ht : t ∈ Set.Icc r s) : mid t :=
    ⟨hr.trans_le ht.1,lt_of_le_of_lt ht.2 hs⟩
  apply obstruction S M
  · intro w
    obtain ⟨x,hx⟩ := (hb w).2.1
    have hx' (k) : x ∈ P w k := Or.inl hx
    exact ⟨isCompact_iUnion fun k => (good w k).1,
      ⟨x,Set.mem_iUnion.mpr ⟨(0,0),hx' _⟩⟩,
      isPreconnected_iUnion ⟨x,Set.mem_iInter.mpr hx'⟩ (fun k => (good w k).2)⟩
  · exact fun k => ⟨isCompact_Icc.image (hc _),(isConnected_Icc hrs.le).image _ (hc k).continuousOn⟩
  · intro k
    exact ⟨f k r,⟨r,⟨le_rfl,hrs.le⟩,rfl⟩,Set.mem_iUnion.mpr
      ⟨k,Or.inr ⟨r,Or.inl ⟨rfl,le_rfl⟩,rfl⟩⟩⟩
  · intro k
    exact ⟨f k s,⟨s,⟨hrs.le,le_rfl⟩,rfl⟩,Set.mem_iUnion.mpr
      ⟨k,Or.inr ⟨s,Or.inr ⟨rfl,le_rfl⟩,rfl⟩⟩⟩
  · intro w z x hx hy
    rcases split' w x hx with h|⟨k,t,ht,hk,rfl⟩
    · rcases split' z x hy with h'|⟨k,t,ht,_,rfl⟩
      · exact hd _ _ _ h h'
      exact (ha _ _ ht _ h).elim
    rcases split' z _ hy with h'|⟨j,u,hu,hj,he⟩
    · exact (ha _ _ ht _ h').elim
    obtain ⟨rfl,rfl⟩ := hi _ _ ht _ _ hu he.symm
    rcases hk with ⟨rfl,hk⟩|⟨rfl,hk⟩ <;> rcases hj with ⟨rfl,hj⟩|⟨rfl,hj⟩
    · rfl
    · exact (hrs.not_ge (hj.trans hk)).elim
    · exact (hrs.not_ge (hk.trans hj)).elim
    · rfl
  · rintro k w _ ⟨t,ht,rfl⟩ hx
    rcases split' w _ hx with h|⟨j,u,hu,hj,he⟩
    · exact (ha _ _ (hm t ht) _ h).elim
    obtain ⟨rfl,rfl⟩ := hi _ _ (hm t ht) _ _ hu he.symm
    exact hj.imp And.left And.left
  · rintro k j _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    exact (hi _ _ (hm _ ht) _ _ (hm _ hu) he.symm).1

variable {V : Type} {G : SimpleGraph V}

structure Drawing (G : SimpleGraph V) where
  pos : V → Torus
  inj : Function.Injective pos
  arc : V → V → U → Torus
  cont : ∀ x y, Continuous (arc x y)
  start : ∀ x y, arc x y 0 = pos x
  stop : ∀ x y, x = y ∨ G.Adj x y → arc x y 1 = pos y
  flat : ∀ x t, arc x x t = pos x
  avoid : ∀ x y, G.Adj x y → ∀ t, mid t → ∀ z, arc x y t ≠ pos z
  simple : ∀ x y, G.Adj x y → Function.Injective (arc x y)
  meet : ∀ x y z w, G.Adj x y → G.Adj z w → ∀ t u, mid t → mid u →
    arc x y t = arc z w u → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

lemma drawing (h : IsToroidal G) : Nonempty (Drawing G) := by
  obtain ⟨pos,A,hp,hin,hend,hav,hdis⟩ := h
  let e (x y : V) (h : G.Adj x y) : G.edgeSet := ⟨s(x,y),h⟩
  have aux (x y : V) : ∃ f : U → Torus, Continuous f ∧ f 0 = pos x ∧
      (x = y ∨ G.Adj x y → f 1 = pos y) ∧ (x = y → ∀ t, f t = pos x) ∧
      ∀ h : G.Adj x y, Function.Injective f ∧
        ∀ t, mid t → ∃ u : U, (u : ℝ) ∈ Set.Ioo 0 1 ∧ f t = A (e x y h) u := by
    by_cases h : G.Adj x y
    · have hn := G.ne_of_adj h
      have he : s(pos x,pos y) = s(A (e x y h) 0,A (e x y h) 1) := hend (e x y h)
      rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
      · exact ⟨A (e x y h),(A _).continuous,h₀.symm,fun _ => h₁.symm,
          fun hh => (hn hh).elim,fun _ => ⟨hin _,fun t ht => ⟨t,⟨ht.1,ht.2⟩,rfl⟩⟩⟩
      refine ⟨fun t => A (e x y h) (unitInterval.symm t),(A _).continuous.comp unitInterval.continuous_symm,
        by simpa using h₁.symm,fun _ => by simpa using h₀.symm,fun hh => (hn hh).elim,
        fun _ => ⟨(hin _).comp unitInterval.symm_bijective.1,?_⟩⟩
      intro t ht
      have h₁' : 0 < (t : ℝ) := ht.1
      have h₂' : (t : ℝ) < 1 := ht.2
      exact ⟨unitInterval.symm t,by simp only [Set.mem_Ioo,unitInterval.coe_symm_eq]; constructor <;> linarith,rfl⟩
    exact ⟨fun _ => pos x,continuous_const,rfl,fun he => congrArg pos (he.resolve_right h),
      fun _ _ => rfl,fun hh => (h hh).elim⟩
  choose f hc h₀ h₁ hf hh using aux
  refine ⟨⟨pos,hp,f,hc,h₀,h₁,fun x => hf x x rfl,?_,fun x y h => (hh x y h).1,?_⟩⟩
  · intro x y h t ht z
    obtain ⟨u,hu,he⟩ := (hh x y h).2 t ht
    rw [he]; exact hav _ _ hu z
  intro x y z w h h' t u ht hu he
  obtain ⟨t',ht',et⟩ := (hh x y h).2 t ht
  obtain ⟨u',hu',eu⟩ := (hh z w h').2 u hu
  have eq : e x y h = e z w h' := by
    by_contra hn
    exact hdis _ _ hn _ _ ht' hu' (et.symm.trans (he.trans eu))
  exact Sym2.eq_iff.mp (congrArg Subtype.val eq)

lemma excluded (ht : IsToroidal G) (r s : W → V) (x y : K → V)
    (hr : ∀ i, r i = s i ∨ G.Adj (r i) (s i))
    (hd : ∀ i j z, (z = r i ∨ z = s i) → (z = r j ∨ z = s j) → i = j)
    (hx : ∀ k, x k = r (.inl k.1) ∨ x k = s (.inl k.1))
    (hy : ∀ k, y k = r (.inr k.2) ∨ y k = s (.inr k.2))
    (hg : ∀ k, G.Adj (x k) (y k)) : False := by
  obtain ⟨D⟩ := drawing ht
  let B (w : W) := Set.range (D.arc (r w) (s w))
  let inner (w : W) (z : Torus) := G.Adj (r w) (s w) ∧
    ∃ t, mid t ∧ D.arc (r w) (s w) t = z
  have split' (w z) (hz : z ∈ B w) :
      (∃ v, (v = r w ∨ v = s w) ∧ D.pos v = z) ∨ inner w z := by
    obtain ⟨t,rfl⟩ := hz
    rcases alternatives t with rfl|rfl|h
    · exact .inl ⟨_,.inl rfl,(D.start _ _).symm⟩
    · exact .inl ⟨_,.inr rfl,(D.stop _ _ (hr w)).symm⟩
    rcases hr w with he|ha
    · exact .inl ⟨_,.inl rfl,by rw [← he,D.flat]⟩
    exact .inr ⟨ha,t,h,rfl⟩
  have mem (w v) (hv : v = r w ∨ v = s w) : D.pos v ∈ B w := by
    rcases hv with rfl|rfl
    · exact ⟨0,D.start _ _⟩
    exact ⟨1,D.stop _ _ (hr w)⟩
  apply strands B (fun k => D.arc (x k) (y k))
  · exact fun w => ⟨isCompact_range (D.cont _ _),isConnected_range (D.cont _ _)⟩
  · intro i j z hi hj
    rcases split' i z hi with ⟨v,hv,rfl⟩|⟨ha,t,ht,rfl⟩
    · rcases split' j _ hj with ⟨w,hw,he⟩|⟨hb,u,hu,he⟩
      · exact hd _ _ _ hv (D.inj he ▸ hw)
      exact (D.avoid _ _ hb _ hu _ he).elim
    rcases split' j _ hj with ⟨w,hw,he⟩|⟨hb,u,hu,he⟩
    · exact (D.avoid _ _ ha _ ht _ he.symm).elim
    exact hd i j (r i) (.inl rfl) ((D.meet _ _ _ _ ha hb _ _ ht hu he.symm).imp And.left And.left)
  · exact fun k => D.cont _ _
  · intro k; rw [D.start]; exact mem _ _ (hx k)
  · intro k; rw [D.stop _ _ (.inr (hg k))]; exact mem _ _ (hy k)
  · intro k t ht' w hw
    rcases split' w _ hw with ⟨v,_,he⟩|⟨ha,u,hu,he⟩
    · exact D.avoid _ _ (hg k) _ ht' _ he.symm
    have h := D.meet _ _ _ _ (hg k) ha _ _ ht' hu he.symm
    have e₁ := hd _ _ _ (hx k) (show x k = r w ∨ x k = s w from h.imp And.left And.left)
    have e₂ := hd _ _ _ (hy k) (show y k = r w ∨ y k = s w from h.symm.imp And.right And.right)
    exact Sum.inl_ne_inr (e₁.trans e₂.symm)
  intro k t ht' j u hu he
  rcases D.meet _ _ _ _ (hg k) (hg j) _ _ ht' hu he with ⟨he₁,he₂⟩|⟨he₁,_⟩
  · have h₁ := hd (.inl k.1) (.inl j.1) _ (hx k) (he₁.symm ▸ hx j)
    have h₂ := hd (.inr k.2) (.inr j.2) _ (hy k) (he₂.symm ▸ hy j)
    have hk : k = j := Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    subst j
    exact ⟨rfl,D.simple _ _ (hg k) he⟩
  exact (Sum.inl_ne_inr (hd (.inl k.1) (.inr j.2) _ (hx k) (he₁.symm ▸ hy j))).elim

-- Longest cycles. We allow an edge traversed twice as the initial circuit.
variable [Fintype V] [DecidableEq V]

lemma full (z : V) (L : List V) (hn : (z :: L).Nodup)
    (hc : (z :: (L ++ [z])).IsChain G.Adj)
    (he : (z :: L).length = Fintype.card V) (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  let l : List V := z :: (L ++ [z])
  have hne : l ≠ [] := by simp [l]
  have hchain : l.IsChain G.Adj := by simpa [l] using hc
  let w0 : G.Walk (l.head hne) (l.getLast hne) := Walk.ofSupport l hne hchain
  have hsupport : w0.support = l := Walk.support_ofSupport hne hchain
  have hh : l.head hne = z := by simp [l]
  have hg : l.getLast hne = z := by simp [l]
  let w : G.Walk z z := w0.copy hh hg
  have hw : w.support = l := by
    change (w0.copy hh hg).support = l
    rw [Walk.support_copy]
    exact hsupport
  have len := w.length_support
  rw [hw] at len
  simp [l] at len he
  have hl : w.length = Fintype.card V := by omega
  refine fun _ => ⟨z,w,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_,hl⟩⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def,
    w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),hw]
  exact ⟨(List.isRotated_concat z L).nodup_iff.mpr hn,by omega⟩

omit [Fintype V] [DecidableEq V] in
lemma rotate_chain {R : V → V → Prop} {z : V} {L : List V}
    (hc : (z :: (L ++ [z])).IsChain R) {x : V} (hx : x ∈ z :: L) :
    ∃ P, (x :: P).Perm (z :: L) ∧ (x :: (P ++ [x])).IsChain R := by
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨L,.refl _,hc⟩
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hx
  simp only [List.append_assoc,List.cons_append] at hc
  obtain ⟨h₁,h₂⟩ := List.isChain_cons_split.mp hc
  refine ⟨B ++ z :: A,?_,?_⟩
  · exact (List.perm_append_comm (l₁ := x :: B) (l₂ := z :: A))
  simp only [List.append_assoc,List.cons_append]
  exact List.isChain_cons_split.mpr ⟨h₂,h₁⟩

omit [Fintype V] in
lemma choose_next {z : V} {L : List V} (hn : (z :: L).Nodup)
    (hc : (z :: (L ++ [z])).IsChain G.Adj) :
    ∃ f : V → V, (z :: (L ++ [z])).IsChain (fun x y => G.Adj x y ∧ f x = y) := by
  let C := z :: L
  let A := C ++ [z]
  let f (x : V) := if h : C.idxOf x + 1 < A.length then A[C.idxOf x + 1] else z
  refine ⟨f,?_⟩
  change A.IsChain (fun x y => G.Adj x y ∧ f x = y)
  rw [List.isChain_iff_getElem]
  intro i hi
  refine ⟨List.isChain_iff_getElem.mp (show A.IsChain G.Adj from hc) i hi,?_⟩
  have ha : A.length = C.length + 1 := by simp [A]
  have hi' : i < C.length := by omega
  have he : A[i]'(by omega) = C[i] := List.getElem_append_left hi'
  have idx : C.idxOf C[i] = i := by
    have hlt : C.idxOf C[i] < C.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi')
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (show C.Nodup from hn))
      (a₁ := ⟨_,hlt⟩) (a₂ := ⟨i,hi'⟩) (List.getElem_idxOf hlt))
  simp only [f,he,idx,dif_pos hi]

def Outer (G : SimpleGraph V) (C : List V) (z : {x // x ∉ C}) (x : V) :=
  ∃ y : {x // x ∉ C}, (G.induce {x | x ∉ C}).Reachable z y ∧ G.Adj x y.val

omit [Fintype V] [DecidableEq V] in
lemma bypass {C : List V} {z : {x // x ∉ C}} {x y : V}
    (hx : Outer G C z x) (hy : Outer G C z y) :
    ∃ M : List V, M ≠ [] ∧ M.Nodup ∧ (∀ w ∈ M, w ∉ C) ∧
      (x :: (M ++ [y])).IsChain G.Adj := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  obtain ⟨w,hw⟩ := (ha.symm.trans hb).exists_isPath
  let φ : SimpleGraph.induce {x | x ∉ C} G →g G :=
    { toFun := fun x => x.val
      map_rel' := fun h => h }
  let p : G.Walk a.val b.val := w.map φ
  have hp : p.support = w.support.map Subtype.val := by
    change (w.map φ).support = w.support.map Subtype.val
    rw [Walk.support_map]
    rfl
  refine ⟨p.support,p.support_ne_nil,?_,?_,?_⟩
  · rw [hp]; exact hw.support_nodup.map Subtype.val_injective
  · rw [hp]; intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  have hh := (Walk.cons ea (p.concat eb.symm)).isChain_adj_support
  simpa [Walk.support_concat] using hh

def Longest (G : SimpleGraph V) (C : List V) :=
  ∀ x : V, ∀ L : List V, (x :: L).Nodup → (x :: (L ++ [x])).IsChain G.Adj →
    (x :: L).length ≤ C.length

omit [Fintype V] [DecidableEq V] in
lemma splice {C : List V} (hm : Longest G C) (hn : C.Nodup)
    {z : {x // x ∉ C}} {x y : V} {P Q : List V}
    (hp : (x :: (P ++ y :: Q)).Perm C)
    (hx : Outer G C z x) (hy : Outer G C z y)
    (_hQ : (y :: (Q ++ [x])).IsChain G.Adj) :
    ¬ (y :: (P.reverse ++ Q ++ [x])).IsChain G.Adj := by
  intro hrev
  obtain ⟨M,hne,hnd,hout,hch⟩ := bypass hx hy
  have hperm : (x :: y :: (P.reverse ++ Q)).Perm C :=
    (((List.reverse_perm P).append_right Q).cons y |>.trans List.perm_middle.symm |>.cons x).trans hp
  have nd : (M ++ x :: y :: (P.reverse ++ Q)).Nodup :=
    List.nodup_append'.mpr ⟨hnd,hperm.nodup_iff.mpr hn,
      fun _ hw hv => hout _ hw (hperm.mem_iff.mp hv)⟩
  have nd' : (x :: (M ++ y :: (P.reverse ++ Q))).Nodup :=
    List.perm_middle.nodup_iff.mp nd
  have hh := hm x _ nd' (by
    rw [List.append_assoc,List.cons_append,List.isChain_cons_split]
    exact ⟨hch,hrev⟩)
  have he := hp.length_eq
  have hpos := List.length_pos_iff_ne_nil.mpr hne
  simp only [List.length_cons,List.length_append,List.length_reverse] at hh he
  omega

omit [Fintype V] [DecidableEq V] in
lemma successors {C : List V} (hm : Longest G C) (hn : C.Nodup)
    {z : {x // x ∉ C}} (f : V → V)
    (hr : ∀ x ∈ C, ∃ P, (x :: P).Perm C ∧
      (x :: (P ++ [x])).IsChain (fun a b => G.Adj a b ∧ f a = b))
    (x : V) (hxc : x ∈ C) (hx : Outer G C z x) :
    f x ∈ C ∧ ¬Outer G C z (f x) ∧
      ∀ y ∈ C, Outer G C z y → y ≠ x → f x ≠ f y ∧ ¬G.Adj (f x) (f y) := by
  have nextStep (a) (ha : a ∈ C) (ho : Outer G C z a) : f a ∈ C ∧ ¬Outer G C z (f a) := by
    obtain ⟨R,hp,hc⟩ := hr a ha
    cases R with
    | nil => exact (G.loopless.irrefl _ hc.rel.1).elim
    | cons b P =>
      rw [hc.rel.2]
      have ht : (b :: (P ++ [a])).IsChain G.Adj := hc.of_cons.imp (fun {_ _} h => h.1)
      exact ⟨hp.mem_iff.mp (by simp),fun hb => splice (P := []) (Q := P) hm hn hp ho hb ht ht⟩
  obtain ⟨h₁,h₂⟩ := nextStep x hxc hx
  refine ⟨h₁,h₂,?_⟩
  intro y hy hyo hyx
  obtain ⟨R,hp,hc⟩ := hr x hxc
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem ((List.mem_cons.mp (hp.mem_iff.mpr hy)).resolve_left hyx)
  simp only [List.append_assoc,List.cons_append] at hc
  obtain ⟨ha,hb⟩ := List.isChain_cons_split.mp hc
  cases P with
  | nil => exact (h₂ (ha.rel.2.symm ▸ hyo)).elim
  | cons u P =>
    cases Q with
    | nil => exact ((nextStep y hy hyo).2 (hb.rel.2.symm ▸ hx)).elim
    | cons v Q =>
      rw [ha.rel.2,hb.rel.2]
      have hd := hp.nodup_iff.mpr hn
      have hne : u ≠ v := by
        have h := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
        intro e; exact h (by simp [e])
      refine ⟨hne,fun huv => ?_⟩
      have htail : (v :: (Q ++ [x])).IsChain G.Adj := hb.of_cons.imp (fun {_ _} h => h.1)
      have hpre : (y :: (P.reverse ++ [u])).IsChain G.Adj := by
        have H : (u :: (P ++ [y])).IsChain G.Adj := ha.of_cons.imp (fun {_ _} h => h.1)
        have H' : (u :: (P ++ [y])).reverse.IsChain G.Adj := by
          rw [List.isChain_reverse]; exact H.imp fun {_ _} h => h.symm
        simpa using H'
      apply splice (P := u :: P) (Q := v :: Q) hm hn hp hx hyo (hb.imp fun {_ _} h => h.1)
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      exact List.isChain_cons_append_cons_cons.mpr ⟨hpre,huv,htail⟩

omit [DecidableEq V] in
lemma propagate (h : IsKVertexConnected G 4) (A : Finset V) (hA : A.card < 4)
    (P : V → Prop) (step : ∀ x y, x ∉ A → y ∉ A → P x → G.Adj x y → P y)
    (x y : V) (hx : x ∉ A) (hy : y ∉ A) (hp : P x) : P y := by
  have H := h.2 A hA
  obtain ⟨w⟩ := H ⟨x,hx⟩ ⟨y,hy⟩
  have aux {a b : ((A : Set V)ᶜ : Set V)}
      (q : (G.induce ((A : Set V)ᶜ)).Walk a b) : P a.val → P b.val := by
    induction q with
    | nil => exact id
    | @cons a b c e q ih => exact fun p => ih (step _ _ a.property b.property p e)
  exact aux w hp

lemma independent (h : IsKVertexConnected G 4) (hn : 9 ≤ Fintype.card V)
    (hd : ∀ x, 4 ≤ (G.neighborSet x).ncard) (hno : ¬G.IsHamiltonian) :
    ∃ l : I ↪ V, ∀ i j, ¬G.Adj (l i) (l j) := by
  let P (k : ℕ) := ∃ x : V, ∃ L : List V, (x :: L).length = k ∧
    (x :: L).Nodup ∧ (x :: (L ++ [x])).IsChain G.Adj
  let S := (range (Fintype.card V + 1)).filter P
  have h₂ : 2 ∈ S := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (show (G.neighborSet x).ncard ≠ 0 by
      have := hd x; omega)
    have e : G.Adj x y := hy
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,[y],rfl,by simp [e.ne],by simp [List.isChain_cons_cons,e,e.symm]⟩
  have hs : S.Nonempty := ⟨2,h₂⟩
  obtain ⟨a,L,hl,hnd,hch⟩ := (mem_filter.mp (max'_mem S hs)).2
  let C := a :: L
  have len : C.length = S.max' hs := hl
  have hm : Longest G C := by
    intro x R hr hc
    rw [len]
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr.length_le_card),
      x,R,rfl,hr,hc⟩)
  have out : ∃ x, x ∉ C := by
    by_contra! hall
    have hu : C.toFinset = univ := by ext x; simp [hall x]
    have eq := congrArg Finset.card hu
    rw [List.toFinset_card_of_nodup (show C.Nodup from hnd),card_univ] at eq
    exact hno (full a L hnd hch eq (by omega))
  obtain ⟨v,hv⟩ := out
  let z : {x // x ∉ C} := ⟨v,hv⟩
  obtain ⟨f,hf⟩ := choose_next hnd hch
  let A := C.toFinset.filter (Outer G C z)
  have ha (x) : x ∈ A ↔ x ∈ C ∧ Outer G C z x := by simp [A]
  have ht (x) (hx : x ∈ A) := successors hm hnd f (fun _ h => rotate_chain hf h)
    x ((ha x).mp hx).1 ((ha x).mp hx).2
  have hcard : 4 ≤ A.card := by
    by_contra! hlt
    obtain ⟨u,hu,hua⟩ : ∃ u, u ∈ C ∧ u ∉ A := by
      have hca : a ∈ C := by simp [C]
      by_cases haa : a ∈ A
      · exact ⟨f a,(ht a haa).1,fun h => (ht a haa).2.1 ((ha _).mp h).2⟩
      exact ⟨a,hca,haa⟩
    let R (x : V) := ∃ hx : x ∉ C, (G.induce {w | w ∉ C}).Reachable z ⟨x,hx⟩
    have step (x y) (_ : x ∉ A) (hy : y ∉ A) (hR : R x) (e : G.Adj x y) : R y := by
      obtain ⟨hx,hx'⟩ := hR
      have hye : y ∉ C := fun h => hy ((ha _).mpr ⟨h,⟨x,hx⟩,hx',e.symm⟩)
      exact ⟨hye,hx'.trans (SimpleGraph.Adj.reachable
        (show (G.induce {w | w ∉ C}).Adj ⟨x,hx⟩ ⟨y,hye⟩ from e))⟩
    obtain ⟨hh,_⟩ := propagate h A hlt R step v u
      (fun hv' => hv ((ha _).mp hv').1) hua ⟨hv,.refl _⟩
    exact hh hu
  have inj : Set.InjOn f (A : Set V) := by
    intro x hx y hy he
    by_contra hne
    exact ((ht x hx).2.2 y ((ha y).mp hy).1 ((ha y).mp hy).2 (Ne.symm hne)).1 he
  have nv : v ∉ A.image f := by
    intro h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
    exact hv (ht x hx).1
  let B := insert v (A.image f)
  have hc : 5 ≤ B.card := by
    unfold B
    rw [card_insert_of_notMem nv,card_image_of_injOn inj]; omega
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card ↥B by simpa [I] using hc)
  refine ⟨l.trans (Function.Embedding.subtype _),?_⟩
  have aux (x) (hx : x ∈ A.image f) : ¬G.Adj x v := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact fun e => (ht y hy).2.1 ⟨z,.refl _,e⟩
  suffices ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y from fun i j => this _ (l i).property _ (l j).property
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
  · exact e.ne rfl
  · exact aux _ hy e.symm
  · exact aux _ hx e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ((ht i hi).2.2 j ((ha _).mp hj).1 ((ha _).mp hj).2
    (fun he => e.ne (congrArg f he.symm))).2 e

-- In the balanced case put the columns in an order where each gap
-- has a common neighbour, then match the gaps by Hall's theorem.
def shuffle : I → I := ![4,0,3,2,1]

lemma arrange (B : I → Finset I) (hb : ∀ j, (B j).card ≤ 3)
    (hu : ∀ i j k, i ∈ B j → i ∈ B k → j = k) :
    ∃ g : I → I, Function.Injective g ∧
      ∀ i, (B (g i)).card + (B (g (i+1))).card ≤ 4 := by
  let σ := Tuple.sort (fun j => (B j).card)
  let m (j : I) := (B (σ j)).card
  have mono : Monotone m := by
    intro i j hij
    exact Tuple.monotone_sort (fun j : I => (B j).card) hij
  have total : ∑ j, m j ≤ 5 := by
    have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun j => B (σ j)) := by
      intro j _ k _ hne
      exact Finset.disjoint_left.mpr fun {i} hj hk => hne (σ.injective (hu i _ _ hj hk))
    unfold m
    rw [← card_biUnion hdis]
    simpa [I] using card_le_univ (univ.biUnion (fun j => B (σ j)))
  have sum : m 0 + m 1 + m 2 + m 3 + m 4 ≤ 5 := by
    have eq : (∑ j, m j) = m 0 + m 1 + m 2 + m 3 + m 4 := by
      rw [show (univ : Finset I) = {0,1,2,3,4} by decide]
      simp only [sum_insert (by decide : (0 : I) ∉ ({1,2,3,4} : Finset I)),
        sum_insert (by decide : (1 : I) ∉ ({2,3,4} : Finset I)),
        sum_insert (by decide : (2 : I) ∉ ({3,4} : Finset I)),
        sum_insert (by decide : (3 : I) ∉ ({4} : Finset I)),sum_singleton]
      omega
    rwa [← eq]
  have h₁ := mono (show (0 : I) ≤ 1 by decide)
  have h₂ := mono (show (1 : I) ≤ 2 by decide)
  have h₃ := mono (show (2 : I) ≤ 3 by decide)
  have h₄ := mono (show (3 : I) ≤ 4 by decide)
  have h₅ : m 4 ≤ 3 := hb _
  have inj : ∀ i j, shuffle i = shuffle j → i = j := by decide
  refine ⟨σ ∘ shuffle,σ.injective.comp (fun {i j} => inj i j),?_⟩
  intro i
  change m (shuffle i) + m (shuffle (i+1)) ≤ 4
  fin_cases i
  · change m 4 + m 0 ≤ 4; omega
  · change m 0 + m 3 ≤ 4; omega
  · change m 3 + m 2 ≤ 4; omega
  · change m 2 + m 1 ≤ 4; omega
  · change m 1 + m 4 ≤ 4; omega

lemma gap_match (B : I → Finset I) (hb : ∀ j, (B j).card ≤ 3)
    (hu : ∀ i j k, i ∈ B j → i ∈ B k → j = k)
    (hc : ∀ j, (B j).card + (B (j+1)).card ≤ 4) :
    ∃ f : I → I, Function.Injective f ∧ ∀ j, f j ∉ B j ∪ B (j+1) := by
  let T (j : I) := (B j ∪ B (j+1))ᶜ
  suffices ∀ S : Finset I, S.card ≤ (S.biUnion T).card by
    obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp this
    exact ⟨f,hf,fun j => mem_compl.mp (h j)⟩
  intro S
  by_cases hs : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨j,hj⟩ := hs
  let A := (S.biUnion T)ᶜ
  have eq : (S.biUnion T).card + A.card = 5 := by
    simp [I,A]
  have miss (i) (hi : i ∈ A) (k) (hk : k ∈ S) : i ∈ B k ∨ i ∈ B (k+1) := by
    by_contra hn
    exact mem_compl.mp hi (mem_biUnion.mpr ⟨k,hk,mem_compl.mpr (mt mem_union.mp hn)⟩)
  have containment (i) (hi : i ∈ A) (a) (ha : i ∈ B a) :
      S ⊆ ({a,a-1} : Finset I) := by
    intro k hk
    rcases miss i hi k hk with h|h
    · exact mem_insert.mpr (.inl (hu _ _ _ h ha))
    have e := hu _ _ _ h ha
    simp [← e]
  by_cases hsmall : S.card ≤ 1
  · have sub : A ⊆ B j ∪ B (j+1) := fun i hi => mem_union.mpr (miss i hi j hj)
    have := (card_le_card sub).trans ((card_union_le _ _).trans (hc j))
    omega
  by_cases hA : A.Nonempty
  swap
  · have := card_le_univ S
    simp [I] at this
    rw [not_nonempty_iff_eq_empty.mp hA,card_empty] at eq
    omega
  obtain ⟨i,hi⟩ := hA
  have get (u) (hu' : u ∈ A) : ∃ a, u ∈ B a ∧ S = ({a,a-1} : Finset I) := by
    obtain ⟨a,ha⟩ : ∃ a, u ∈ B a := (miss u hu' j hj).elim
      (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
    have hle : ({a,a-1} : Finset I).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    exact ⟨a,ha,eq_of_subset_of_card_le (containment _ hu' a ha) (by omega)⟩
  obtain ⟨a,ha,he⟩ := get i hi
  have sub : A ⊆ B a := by
    intro u h
    obtain ⟨b,hb',he'⟩ := get u h
    have uniq : ∀ a b : I, ({a,a-1} : Finset I) = {b,b-1} → a = b := by decide
    rwa [uniq a b (he.symm.trans he')]
  have bound := (card_le_card sub).trans (hb a)
  have bound' : S.card ≤ 2 := by rw [he]; exact (card_insert_le _ _).trans (by simp)
  omega

lemma balanced (hn : Fintype.card V = 10) (l r : I ↪ V)
    (sep : ∀ i j, l i ≠ r j)
    (hu : ∀ i j k, ¬G.Adj (l i) (r j) → ¬G.Adj (l i) (r k) → j = k)
    (hb : ∀ j, (univ.filter fun i => ¬G.Adj (l i) (r j)).card ≤ 3) :
    G.IsHamiltonian := by
  let B (j : I) := univ.filter fun i => ¬G.Adj (l i) (r j)
  have unique (i j k) (h : i ∈ B j) (h' : i ∈ B k) :=
    hu i j k (mem_filter.mp h).2 (mem_filter.mp h').2
  obtain ⟨g,hg,hgap⟩ := arrange B hb unique
  obtain ⟨f,hf,hmatch⟩ := gap_match (B ∘ g) (fun j => hb _)
    (fun i j k h h' => hg (unique i _ _ h h')) hgap
  let x := l ∘ f
  let y := r ∘ g
  have xi := l.injective.comp hf
  have yi := r.injective.comp hg
  have he (i) : G.Adj (y i) (x i) ∧ G.Adj (x i) (y (i+1)) := by
    have hh := hmatch i
    simp [B,not_or] at hh
    exact ⟨hh.1.symm,hh.2⟩
  have e0 : G.Adj (y 0) (x 0) ∧ G.Adj (x 0) (y 1) := he 0
  have e1 : G.Adj (y 1) (x 1) ∧ G.Adj (x 1) (y 2) := he 1
  have e2 : G.Adj (y 2) (x 2) ∧ G.Adj (x 2) (y 3) := he 2
  have e3 : G.Adj (y 3) (x 3) ∧ G.Adj (x 3) (y 4) := he 3
  have e4 : G.Adj (y 4) (x 4) ∧ G.Adj (x 4) (y 0) := he 4
  have xx : ∀ i j, x i = x j ↔ i = j := fun _ _ => xi.eq_iff
  have yy : ∀ i j, y i = y j ↔ i = j := fun _ _ => yi.eq_iff
  have xy : ∀ i j, x i ≠ y j := fun _ _ => sep _ _
  have yx : ∀ i j, y i ≠ x j := fun i j => (xy j i).symm
  apply full (y 0) [x 0,y 1,x 1,y 2,x 2,y 3,x 3,y 4,x 4]
  · simp [xx,yy,xy,yx,I]
  · simp [List.isChain_cons_cons,e0,e1,e2,e3,e4]
  · simp [hn]
  · omega

omit [Fintype V] [DecidableEq V] in
lemma enumerate {m : ℕ} (A : Finset V) (h : A.card = m) :
    ∃ f : Fin m ↪ V, ∀ x, x ∈ A ↔ ∃ i, f i = x := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = m by simpa using h)).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  rintro ⟨i,rfl⟩
  exact (e i).property

omit [Fintype V] [DecidableEq V] in
lemma forbid (ht : IsToroidal G) (l : I ↪ V) (r : J ↪ V) (t : I → V)
    (hl : ∀ i, l i = t i ∨ G.Adj (l i) (t i))
    (hs : ∀ i j x, (x = l i ∨ x = t i) → (x = l j ∨ x = t j) → i = j)
    (hd : ∀ i j, l i ≠ r j ∧ t i ≠ r j)
    (ha : ∀ i j, G.Adj (l i) (r j) ∨ G.Adj (t i) (r j)) : False := by
  let x (k : K) := if G.Adj (l k.1) (r k.2) then l k.1 else t k.1
  apply excluded ht (Sum.elim l r) (Sum.elim t r) x (fun k => r k.2)
  · rintro (i|j)
    · exact hl i
    · exact Or.inl rfl
  · rintro (i|i) (j|j) z <;> simp only [Sum.elim_inl,Sum.elim_inr,or_self,
      Sum.inl.injEq,Sum.inr.injEq]
    · exact hs i j z
    · rintro (rfl|rfl) h
      · exact ((hd i j).1 h).elim
      · exact ((hd i j).2 h).elim
    · rintro rfl (h|h)
      · exact ((hd j i).1 h.symm).elim
      · exact ((hd j i).2 h.symm).elim
    · exact fun h h' => r.injective (h.symm.trans h')
  · intro k; unfold x; split <;> simp
  · exact fun k => Or.inl rfl
  intro k
  unfold x
  split
  · assumption
  · exact (ha _ _).resolve_left (by assumption)

omit [Fintype V] [DecidableEq V] in
lemma complete_case (ht : IsToroidal G) (l : I ↪ V) (r : J ↪ V)
    (hs : ∀ i j, l i ≠ r j) (ha : ∀ i j, G.Adj (l i) (r j)) : False := by
  exact forbid ht l r l (fun _ => .inl rfl)
    (fun _ _ _ h h' => l.injective ((h.elim id id).symm.trans (h'.elim id id)))
    (fun i j => ⟨hs i j,hs i j⟩) (fun i j => .inl (ha i j))

-- If a column has just one neighbour in the independent set, contract
-- their edge. Deleting the other three columns forces every missing link.
lemma weak_column (ht : IsToroidal G) (h : IsKVertexConnected G 4)
    (l : I ↪ V) (R : Finset V) (hR : R.card = 5)
    (indep : ∀ i j, ¬G.Adj (l i) (l j))
    (hs : ∀ i, l i ∉ R) (hall : ∀ x, x ∈ R ∨ ∃ i, l i = x)
    (hu : ∀ i x y, x ∈ R → y ∈ R → ¬G.Adj (l i) x → ¬G.Adj (l i) y → x = y)
    (c : V) (hc : c ∈ R) (hb : 4 ≤ (univ.filter fun i => ¬G.Adj (l i) c).card) : False := by
  have h4 : (R.erase c).card = 4 := by rw [card_erase_of_mem hc,hR]
  obtain ⟨r,hr⟩ := enumerate (m := 4) _ h4
  have rm (j : J) : r j ≠ c ∧ r j ∈ R := mem_erase.mp ((hr (r j)).mpr ⟨j,rfl⟩)
  have sep (i j) : l i ≠ r j := fun e => hs i (e.symm ▸ (rm j).2)
  have sepc (i) : l i ≠ c := fun e => hs i (e.symm ▸ hc)
  have row (i) (hi : ¬G.Adj (l i) c) (j) : G.Adj (l i) (r j) := by
    by_contra hn
    exact (rm j).1 (hu i _ _ (rm j).2 hc hn hi)
  by_cases he : ∃ i, G.Adj (l i) c
  swap
  · push Not at he
    exact complete_case ht l r sep (fun i => row i (he i))
  obtain ⟨a,ha⟩ := he
  let B := univ.filter fun i => ¬G.Adj (l i) c
  have ub : Bᶜ.card ≤ 1 := by
    have hh : Bᶜ.card + B.card = 5 := by simp [I]
    change 4 ≤ B.card at hb
    omega
  have unique (i) (hi : G.Adj (l i) c) : i = a :=
    card_le_one.mp ub i (by simp [B,hi]) a (by simp [B,ha])
  have fill (j) (hn : ¬G.Adj (l a) (r j)) : G.Adj c (r j) := by
    by_contra hn'
    let A := (R.erase c).erase (r j)
    have hA : A.card < 4 := by
      rw [show A = (R.erase c).erase (r j) from rfl,
        card_erase_of_mem ((hr _).mpr ⟨j,rfl⟩),h4]; decide
    let P (x : V) := x = c ∨ x = l a
    have step (x y) (_ : x ∉ A) (hy : y ∉ A) (hx : P x) (e : G.Adj x y) : P y := by
      rcases hall y with hY|⟨i,rfl⟩
      · by_cases h' : y = c
        · exact Or.inl h'
        have eq : y = r j := by
          by_contra hne
          exact hy (mem_erase.mpr ⟨hne,mem_erase.mpr ⟨h',hY⟩⟩)
        subst y
        rcases hx with rfl|h
        · exact (hn' e).elim
        rw [h] at e; exact (hn e).elim
      rcases hx with rfl|h
      · exact .inr (congrArg l (unique i e.symm))
      rw [h] at e
      exact (indep a i e).elim
    have e := propagate h A hA P step c (r j) (by simp [A]) (by simp [A]) (.inl rfl)
    exact Or.elim e (rm j).1 (sep a j).symm
  let t (i : I) := if i = a then c else l i
  apply forbid ht l r t
  · intro i
    by_cases e : i = a
    · subst i; exact Or.inr (by simpa [t] using ha)
    exact Or.inl (by simp [t,e])
  · intro i j x hi hj
    have classify (u) (hu : x = l u ∨ x = t u) : x = l u ∨ (x = c ∧ u = a) := by
      by_cases he : u = a
      · exact hu.imp_right fun h' => ⟨by simpa [t,he] using h',he⟩
      exact Or.inl (by simpa [t,he] using hu)
    rcases classify i hi with ei|⟨ei,ei'⟩ <;> rcases classify j hj with ej|⟨ej,ej'⟩
    · exact l.injective (ei.symm.trans ej)
    · exact (sepc i (ei.symm.trans ej)).elim
    · exact (sepc j (ej.symm.trans ei)).elim
    · exact ei'.trans ej'.symm
  · intro i j
    exact ⟨sep _ _,by unfold t; split; exact (rm j).1.symm; exact sep _ _⟩
  intro i j
  by_cases e : G.Adj (l i) (r j)
  · exact Or.inl e
  have hi : i = a := unique i (by by_contra hn; exact e (row i hn j))
  subst i
  exact Or.inr (by simpa [t] using fill j e)

theorem finish (h : IsKVertexConnected G 4) (ht : IsToroidal G)
    (hn : 9 ≤ Fintype.card V) (hm : Fintype.card V ≤ 10)
    (hd : ∀ x, 4 ≤ (G.neighborSet x).ncard) : G.IsHamiltonian := by
  by_contra hno
  obtain ⟨l,hi⟩ := independent h hn hd hno
  let R := (univ.image l)ᶜ
  have size : R.card + 5 = Fintype.card V := by
    have eq : (univ.image l).card = 5 := by rw [card_image_of_injective _ l.injective]; simp [I]
    rw [← eq]; exact card_compl_add_card (univ.image l)
  have hs (i) : l i ∉ R := fun e => mem_compl.mp e (mem_image_of_mem _ (mem_univ i))
  have allV (x) : x ∈ R ∨ ∃ i, l i = x := by
    by_cases e : x ∈ univ.image l
    · right; simpa using e
    exact .inl (mem_compl.mpr e)
  have bound (i) (S : Finset V) (hS : ∀ y ∈ R, G.Adj (l i) y → y ∈ S) : 4 ≤ S.card := by
    rw [← Set.ncard_coe_finset]
    refine (hd (l i)).trans (Set.ncard_le_ncard ?_)
    intro y hy
    rcases allV y with he|⟨j,rfl⟩
    · exact hS y he hy
    exact (hi i j hy).elim
  by_cases hc : R.card = 4
  · obtain ⟨r,hr⟩ := enumerate _ hc
    have hr' (j) : r j ∈ R := (hr _).mpr ⟨j,rfl⟩
    apply complete_case ht l r (fun i j e => hs i (e.symm ▸ hr' j))
    intro i j
    by_contra ha
    have hb := bound i (R.erase (r j)) fun y hy e =>
      mem_erase.mpr ⟨fun eq => ha (eq ▸ e),hy⟩
    rw [card_erase_of_mem (hr' j),hc] at hb
    omega
  have hc' : R.card = 5 := by omega
  have unique (i x y) (hx : x ∈ R) (hy : y ∈ R)
      (ex : ¬G.Adj (l i) x) (ey : ¬G.Adj (l i) y) : x = y := by
    by_contra e
    have hb := bound i ((R.erase x).erase y) fun z hz ha =>
      mem_erase.mpr ⟨fun eq => ey (eq ▸ ha),mem_erase.mpr ⟨fun eq => ex (eq ▸ ha),hz⟩⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,hy⟩),card_erase_of_mem hx,hc'] at hb
    omega
  obtain ⟨r,hr⟩ := enumerate _ hc'
  have hr' (j) : r j ∈ R := (hr _).mpr ⟨j,rfl⟩
  apply hno
  apply balanced (by omega) l r (fun i j e => hs i (e.symm ▸ hr' j))
  · exact fun i j k h₁ h₂ => r.injective (unique i _ _ (hr' j) (hr' k) h₁ h₂)
  intro j
  by_contra! hb
  exact weak_column ht h l R hc' hi hs allV unique _ (hr' j) hb

end GridObstruction
end

theorem OMA.solution : OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2_H1_R1.H1 := by
  intro V _ _ G hm h ht hn hd _ _
  exact GridObstruction.finish h ht hn hm hd

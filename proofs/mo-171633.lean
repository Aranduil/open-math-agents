import OMAStatements.S_mo_171633
open scoped ContDiff
open Filter Topology Set
noncomputable section
namespace Net
abbrev V := ℤ × ℤ
abbrev P := ℝ × ℝ
def X : V := (1,0)
def Y : V := (0,1)
def pt (a : ℝ) (v : V) : P := (a*v.1, a*v.2)
def dx {B : Type} [Sub B] (f : V → B) (v : V) := f (v+X) - f v
def dy {B : Type} [Sub B] (f : V → B) (v : V) := f (v+Y) - f v
def cr (u v : P) := u.1*v.2 - u.2*v.1

def Box (m : ℤ) : Set V := {v | -m < v.1 ∧ v.1 < m ∧ -m < v.2 ∧ v.2 < m}
theorem finBox (m : ℤ) : (Box m).Finite :=
  ((finite_Ioo (-m) m).prod (finite_Ioo (-m) m)).subset fun _ h =>
    ⟨⟨h.1,h.2.1⟩,h.2.2⟩

def Std (f : V → P) (a : ℝ) (m : ℤ) := ∀ v ∉ Box m, f v = pt a v
theorem Std.out {f a m} (hf : Std f a m) {v} (hv : v ∉ Box (m+1)) :
    dx f v = (a,0) ∧ dx f (v-X) = (a,0) ∧ dy f v = (0,a) ∧ dy f (v-Y) = (0,a) := by
  simp only [dx, dy, sub_add_cancel]
  have h : ∀ w : V, v.1-1 ≤ w.1 → w.1 ≤ v.1+1 → v.2-1 ≤ w.2 → w.2 ≤ v.2+1 →
      f w = pt a w := fun w h₁ h₂ h₃ h₄ => hf _ (by unfold Box at *; simp only [mem_ofPred] at *; omega)
  rw [h v, h (v+X), h (v-X), h (v+Y), h (v-Y)] <;> simp [pt,X,Y,Prod.ext_iff] <;> first | omega | (ring_nf; trivial)

def Saddle (g : V → ℝ) := ∀ v,
  0 ≤ dx g v → dx g (v-X) ≤ 0 → 0 ≤ dy g v → dy g (v-Y) ≤ 0 →
  dx g v = 0 ∧ dx g (v-X) = 0 ∧ dy g v = 0 ∧ dy g (v-Y) = 0

def bit (x : ℝ) : ℝ := if 0 < x then 1 else 0
def node (h k : V → ℝ) (v : V) := (h v - h (v-X)) * (k v - k (v-Y))
def face (h k : V → ℝ) (v : V) := (h v - h (v+Y)) * (k v - k (v+X))

theorem node_nonpos (g : V → ℝ) (h : Saddle g) (h' : Saddle (-g)) (v : V) :
    node (bit ∘ dx g) (bit ∘ dy g) v ≤ 0 := by
  have hn := h' v
  simp only [dx,dy,Pi.neg_apply,neg_sub_neg, ← neg_sub (g _) (g v)] at hn
  have hp := h v
  simp only [node,Function.comp_apply,bit]
  split_ifs <;> norm_num
  all_goals
    simp only [dx,dy] at *
    grind

theorem face_nonneg (g : V → ℝ) (v : V) :
    0 ≤ face (bit ∘ dx g) (bit ∘ dy g) v := by
  have e : dx g v - dx g (v+Y) = dy g v - dy g (v+X) := by
    simp only [dx,dy,add_right_comm v X Y]; ring
  simp only [face,Function.comp_apply,bit]
  split_ifs <;> norm_num <;> linarith

theorem balance (h k : V → ℝ) (c d : ℝ)
    (hh : ∀ᶠ v in cofinite, h v = c) (hk : ∀ᶠ v in cofinite, k v = d)
    (hn : ∀ v, node h k v ≤ 0) (hf : ∀ v, 0 ≤ face h k v) (v : V) :
    node h k v = 0 ∧ face h k v = 0 := by
  classical
  let u := fun w => h w - c
  let z := fun w => k w - d
  have hu : ∀ᶠ w in cofinite, u w = 0 := hh.mono fun w e => sub_eq_zero.mpr e
  have hz : ∀ᶠ w in cofinite, z w = 0 := hk.mono fun w e => sub_eq_zero.mpr e
  let A := fun w => u w * z (w+X)
  let B := fun w => u (w+Y) * z w
  let C := fun w => u (w-X) * z (w-Y)
  have a : ∀ᶠ w in cofinite, A w = 0 := hu.mono fun w e => by simp [A,e]
  have b : ∀ᶠ w in cofinite, B w = 0 := hz.mono fun w e => by simp [B,e]
  have r : ∀ᶠ w in cofinite, C w = 0 := by
    filter_upwards [(show Function.Injective (fun v : V => v-X) from sub_left_injective).tendsto_cofinite.eventually hu] with w e
    change u (w-X) = 0 at e
    simp [C,e]
  have shift (f : V → ℝ) (s : V) (e : ∀ᶠ w in cofinite, f w = 0) :
      ∃ t : Finset V, ∀ l : Finset V, t ⊆ l → ∑ w ∈ l, f (w+s) = ∑ w ∈ l, f w := by
    have ef : {w | f w ≠ 0}.Finite := e
    have ef' : {w | f (w+s) ≠ 0}.Finite := (add_left_injective s).tendsto_cofinite.eventually e
    refine ⟨ef.toFinset ∪ ef'.toFinset, fun l hl => ?_⟩
    have H := Finset.sum_image (f := f) (s := l) (g := fun w => w+s) (add_left_injective s).injOn
    rw [← H]
    apply Finset.sum_congr_of_eq_on_inter
    · intro w _ hn
      by_contra en
      exact hn (hl (Finset.mem_union_left _ (ef.mem_toFinset.mpr en)))
    · intro w _ hn
      by_contra en
      exact hn (Finset.mem_image.mpr ⟨w-s,hl (Finset.mem_union_right _
        (ef'.mem_toFinset.mpr (show f (w-s+s) ≠ 0 by simpa using en))),sub_add_cancel _ _⟩)
    · intros; rfl
  obtain ⟨i,hi⟩ := shift A (-X) a
  obtain ⟨j,hj⟩ := shift B (-Y) b
  obtain ⟨l,hl⟩ := shift C (X+Y) r
  let t := insert v (i ∪ j ∪ l)
  have eq : ∑ w ∈ t, (face h k w - node h k w) = 0 := by
    have ee (w : V) : face h k w - node h k w =
        (A (w + -X) - A w) + (B (w + -Y) - B w) + (C (w + (X+Y)) - C w) := by
      simp only [face,node,A,B,C,u,z,← sub_eq_add_neg,sub_add_cancel,
        show w + (X+Y) - X = w+Y by abel,show w + (X+Y) - Y = w+X by abel]
      ring
    simp only [ee,Finset.sum_add_distrib,Finset.sum_sub_distrib,hi t (by unfold t; grind),
      hj t (by unfold t; grind),hl t (by unfold t; grind),sub_self,add_zero]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sub_nonneg.mpr ((hn w).trans (hf w)))).mp eq v
    (by simp [t])
  constructor <;> linarith [hn v,hf v]

def Regular (f : V → P) := ∀ v, ∀ i ∈ ({v,v-X} : Set V), ∀ j ∈ ({v,v-Y} : Set V),
    cr (dx f i) (dy f j) ≠ 0
def Good (f : V → P) := ∀ v, ∀ i ∈ ({v,v-X} : Set V), ∀ j ∈ ({v,v-Y} : Set V),
    0 < cr (dx f i) (dy f j)
def Proj (u : P) (f : V → P) := fun v => cr u (f v)
theorem pdx (u : P) (f : V → P) (v : V) : dx (Proj u f) v = cr u (dx f v) := by
  simp [dx,Proj,cr]; ring
theorem pdy (u : P) (f : V → P) (v : V) : dy (Proj u f) v = cr u (dy f v) := by
  simp [dy,Proj,cr]; ring

theorem force (a b c d : ℝ) (h : (bit a - bit b) * (bit c - bit d) = 0)
    (k : (bit (-a) - bit (-b)) * (bit (-c) - bit (-d)) = 0)
    (h0 : a = 0 ∨ b = 0) (h1 : 0 < c ∧ d < 0 ∨ c < 0 ∧ 0 < d) :
    a = 0 ∧ b = 0 := by
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at h k
  unfold bit at *
  grind

theorem oriented {f : V → P} {a : ℝ} {m : ℤ} (ha : 0 < a) (hf : Std f a m)
    (reg : Regular f) (hs : ∀ u, Saddle (Proj u f)) : Good f := by
  have eq (u : P) (v : V) :
      node (bit ∘ dx (Proj u f)) (bit ∘ dy (Proj u f)) v = 0 ∧
      face (bit ∘ dx (Proj u f)) (bit ∘ dy (Proj u f)) v = 0 := by
    have neg : Proj (-u) f = -Proj u f := by funext w; simp [Proj,cr]; ring
    have ev : ∀ᶠ w in cofinite, w ∉ Box (m+1) := by
      simpa [eventually_cofinite] using finBox (m+1)
    exact balance _ _ (bit (cr u (a,0))) (bit (cr u (0,a)))
      (ev.mono fun w hw => by simp [pdx,(hf.out hw).1])
      (ev.mono fun w hw => by simp [pdy,(hf.out hw).2.2.1])
      (node_nonpos _ (hs u) (neg ▸ hs (-u))) (face_nonneg _) v
  have ps (u : P) (v : V) (hx : cr u (dx f v) = 0 ∨ cr u (dx f (v-X)) = 0)
      (hy : 0 < cr u (dy f v) ∧ cr u (dy f (v-Y)) < 0) : False := by
    have h := (eq u v).1
    have k := (eq (-u) v).1
    have neg (w : P) : cr (-u) w = -cr u w := by simp [cr]; ring
    simp only [node,Function.comp_apply,pdx,pdy,neg] at h k
    obtain ⟨h1,h2⟩ := force _ _ _ _ h k hx (.inl hy)
    have H := hs u v
    simp only [pdx,pdy] at H
    exact hy.1.ne' (H h1.ge h2.le hy.1.le hy.2.le).2.2.1
  have pv (v : V) (i : V) (hi : i ∈ ({v,v-X} : Set V)) (hy : 0 < cr (dx f i) (dy f (v-Y))) :
      0 < cr (dx f i) (dy f v) := by
    by_contra! hh
    have lt := lt_of_le_of_ne hh (reg v i hi v (by simp))
    apply ps (-(dx f i)) v
    · simp only [mem_insert_iff,mem_singleton_iff] at hi
      rcases hi with rfl|rfl <;> simp [cr] <;> ring_nf <;> tauto
    · have neg (w : P) : cr (-(dx f i)) w = -cr (dx f i) w := by simp [cr]; ring
      simpa only [neg,neg_pos,neg_lt_zero] using And.intro lt hy
  have pf (v : V) (j : V) (hj : j ∈ ({v,v+X} : Set V)) (hy : 0 < cr (dx f v) (dy f j)) :
      0 < cr (dx f (v+Y)) (dy f j) := by
    have nz : cr (dx f (v+Y)) (dy f j) ≠ 0 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hj
      rcases hj with rfl|rfl
      · exact reg (j+Y) _ (by simp) _ (by simp)
      · exact reg (v+X+Y) _ (by simp [add_right_comm v X Y]) _ (by simp)
    by_contra! hh
    have lt := lt_of_le_of_ne hh nz
    let u := dy f j
    have h := (eq u v).2
    have k := (eq (-u) v).2
    have neg (w : P) : cr (-u) w = -cr u w := by simp [cr]; ring
    simp only [face,Function.comp_apply,pdx,pdy,neg] at h k
    rw [mul_comm] at h k
    have opp (w : P) : cr u w = -cr w (dy f j) := by unfold u cr; ring
    have h0 : cr u (dy f v) = 0 ∨ cr u (dy f (v+X)) = 0 := by
      have z : cr u (dy f j) = 0 := by unfold u cr; ring
      simpa only [mem_insert_iff,mem_singleton_iff] using
        (show cr u (dy f v) = 0 ∨ cr u (dy f (v+X)) = 0 from by
          simp only [mem_insert_iff,mem_singleton_iff] at hj; rcases hj with rfl|rfl <;> tauto)
    obtain ⟨p,q⟩ := force _ _ _ _ h k h0 (.inr ⟨by rw [opp]; linarith,by rw [opp]; linarith⟩)
    have e : cr u (dx f v) - cr u (dx f (v+Y)) = cr u (dy f v) - cr u (dy f (v+X)) := by
      simp [dx,dy,cr,add_right_comm v X Y]; ring
    rw [p,q,opp,opp] at e
    linarith
  let L (v : V) := ∀ i ∈ ({v,v-X} : Set V), 0 < cr (dx f i) (dy f v)
  have step (v : V) (h : L v) (i : V) (hi : i ∈ ({v+Y,v+Y-X} : Set V)) :
      0 < cr (dx f i) (dy f (v+Y-Y)) := by
    rw [add_sub_cancel_right]
    simp only [mem_insert_iff,mem_singleton_iff] at hi
    rcases hi with rfl|rfl
    · exact pf v v (by simp) (h v (by simp))
    rw [show v+Y-X = v-X+Y by abel]
    exact pf (v-X) v (by simp) (h _ (by simp))
  have all (v : V) : L v := by
    have aux (n : ℕ) (w : V) (hw : w.2 ≤ -m-1+n) : L w := by
      induction n generalizing w with
      | zero =>
        have hw' := hf.out (v := w) (by simp [Box]; omega)
        intro i hi
        simp only [mem_insert_iff,mem_singleton_iff] at hi
        rcases hi with rfl|rfl <;> simp [hw'.1,hw'.2.1,hw'.2.2.1,cr,mul_self_pos.mpr ha.ne']
      | succ n ih =>
        have hp := ih (w-Y) (by simp [Y] at *; omega)
        have s := step (w-Y) hp
        rw [sub_add_cancel] at s
        exact fun i hi => pv w _ hi (s i hi)
    exact aux (v.2+m+1).toNat v (by omega)
  intro v i hi j hj
  simp only [mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with rfl|rfl
  · exact all j i hi
  have h := step (v-Y) (all _)
  rw [sub_add_cancel] at h
  exact h i hi

def Adj (v w : V) := w = v+X ∨ w = v-X ∨ w = v+Y ∨ w = v-Y

structure Rule (v : V) where
  p : V
  q : V
  hp : Adj v p
  hq : Adj v q
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def Lap {B : Type} [AddCommGroup B] [Module ℝ B] (r : ∀ v, Rule v)
    (t : ℝ) (g : V → B) (v : V) :=
  (1-t) • ((r v).a • (g (r v).p - g v) + (r v).b • (g (r v).q - g v)) +
  t • ((g (v+X)-g v) + (g (v-X)-g v) + (g (v+Y)-g v) + (g (v-Y)-g v))

def Harm {B : Type} [AddCommGroup B] [Module ℝ B] (r : ∀ v, Rule v)
    (t : ℝ) (m : ℤ) (g : V → B) := ∀ v ∈ Box m, Lap r t g v = 0
def Ranked (r : ∀ v, Rule v) (m : ℤ) :=
  ∃ l : V → ℕ, ∀ v ∈ Box m, l (r v).p < l v

variable {r : ∀ v, Rule v} {t a : ℝ} {m : ℤ} {f : V → P} {g : V → ℝ}

theorem lap_proj (r : ∀ v, Rule v) (t : ℝ) (u : P) (f : V → P) (v : V) :
    Lap r t (Proj u f) v = cr u (Lap r t f v) := by
  simp [Lap,Proj,cr]; ring

theorem Harm.proj (hf : Harm r t m f) (u : P) : Harm r t m (Proj u f) := by
  intro v hv
  rw [lap_proj,hf _ hv]; simp [cr]

theorem Adj.inside {v w} (h : Adj v w) (hv : v ∈ Box m) : w ∈ Box (m+1) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [Box,X,Y] at * <;> omega

theorem Harm.localMin (h : Harm r t m g) (ht : t ∈ Icc (0:ℝ) 1)
    {v} (hv : v ∈ Box m) (hn : ∀ w, Adj v w → g v ≤ g w) :
    (t < 1 → g (r v).p = g v) ∧ (0 < t → ∀ w, Adj v w → g w = g v) := by
  have e := h _ hv
  simp only [Lap,smul_eq_mul] at e
  have p := sub_nonneg.mpr (hn _ (r v).hp)
  have q := sub_nonneg.mpr (hn _ (r v).hq)
  have x := sub_nonneg.mpr (hn _ (.inl rfl))
  have y := sub_nonneg.mpr (hn _ (.inr (.inl rfl)))
  have z := sub_nonneg.mpr (hn _ (.inr (.inr (.inl rfl))))
  have w := sub_nonneg.mpr (hn _ (.inr (.inr (.inr rfl))))
  have hp := (r v).ha
  have hq := (r v).hb
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at e
  constructor
  · intro lt
    have a := (mul_eq_zero.mp e.1).resolve_left (sub_pos.mpr lt).ne'
    have b := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp a
    exact sub_eq_zero.mp ((mul_eq_zero.mp b.1).resolve_left hp.ne')
  · intro lt u hu
    have a := (mul_eq_zero.mp e.2).resolve_left lt.ne'
    rcases hu with rfl|rfl|rfl|rfl <;> linarith

theorem Harm.minimum (h : Harm r t m g) (ht : t ∈ Icc (0:ℝ) 1) (hr : Ranked r m)
    {c : ℝ} (bd : ∀ v ∈ Box (m+1), v ∉ Box m → c ≤ g v) :
    ∀ v ∈ Box m, c ≤ g v := by
  classical
  intro z hz
  by_contra! bad
  obtain ⟨l,hl⟩ := hr
  let k : V → ℕ := if t < 1 then l else fun w => (w.1+m).toNat
  let S := (finBox m).toFinset
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S g ⟨z,by simpa [S]⟩
  let T := S.filter (fun x => g x = g v)
  obtain ⟨w,hw,hwk⟩ := Finset.exists_min_image T k ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hws,he⟩ := Finset.mem_filter.mp hw
  have hwb : w ∈ Box m := by simpa [S] using hws
  have hlt : g w < c := he.trans_lt ((hmin z (by simpa [S])).trans_lt bad)
  have H := h.localMin ht hwb (fun u hu => by
    by_cases i : u ∈ Box m
    · exact he.trans_le (hmin u (by simpa [S]))
    exact hlt.le.trans (bd u (hu.inside hwb) i))
  have K (u) (hu : Adj w u) (eu : g u = g w) : k w ≤ k u := by
    have i : u ∈ Box m := by
      by_contra o
      exact hlt.not_ge (eu ▸ bd u (hu.inside hwb) o)
    exact hwk u (Finset.mem_filter.mpr ⟨by simpa [S],eu.trans he⟩)
  by_cases h1 : t < 1
  · have a := K _ (r w).hp (H.1 h1)
    simp only [k,if_pos h1] at a
    exact (hl w hwb).not_ge a
  · have a := K (w-X) (.inr (.inl rfl)) (H.2 (by linarith) _ (.inr (.inl rfl)))
    simp [k,h1,X] at a
    simp [Box] at hwb
    omega

theorem Harm.boundary (h : Harm r t m f) (ht : t ∈ Icc (0:ℝ) 1) (hr : Ranked r m)
    (hf : Std f a m) (ha : 0 < a) {v} (hv : v ∈ Box (m+1)) :
    -(a*m) ≤ (f v).1 ∧ (f v).1 ≤ a*m ∧ -(a*m) ≤ (f v).2 ∧ (f v).2 ≤ a*m := by
  have ext (w) (hw : w ∈ Box (m+1)) (ho : w ∉ Box m) :
      -(a*m) ≤ (f w).1 ∧ (f w).1 ≤ a*m ∧ -(a*m) ≤ (f w).2 ∧ (f w).2 ≤ a*m := by
    rw [hf w ho, ← mul_neg]
    simp only [pt,mul_le_mul_iff_right₀ ha]
    norm_cast
    simp [Box] at hw
    omega
  by_cases i : v ∈ Box m
  · have H (u : P) (hu : ∀ w ∈ Box (m+1), w ∉ Box m → -(a*m) ≤ Proj u f w) :=
      (h.proj u).minimum ht hr hu v i
    have x := H (0,-1) (by intro w hw ho; simpa [Proj,cr] using (ext w hw ho).1)
    have y := H (0,1) (by intro w hw ho; simpa [Proj,cr] using (ext w hw ho).2.1)
    have z := H (1,0) (by intro w hw ho; simpa [Proj,cr] using (ext w hw ho).2.2.1)
    have l := H (-1,0) (by intro w hw ho; simpa [Proj,cr] using (ext w hw ho).2.2.2)
    simpa [Proj,cr] using And.intro x (And.intro y (And.intro z l))
  exact ext _ hv i

theorem side {lo mid hi k a : ℝ} {m i : ℤ} (ha : 0 < a)
    (e : mid = a*i) (p : i ≤ -m ∨ m ≤ i)
    (l : lo = a*(i-1 : ℝ) ∨ -m < i ∧ -(a*m) ≤ lo ∧ lo ≤ a*m)
    (r : hi = a*(i+1 : ℝ) ∨ i < m ∧ -(a*m) ≤ hi ∧ hi ≤ a*m)
    (nl : mid-lo ≠ 0) (nr : hi-mid ≠ 0)
    (h1 : k*mid ≤ k*hi) (h2 : k*mid ≤ k*lo) : k = 0 := by
  have bounds : lo < mid ∧ mid < hi := by
    rcases p with p|p
    · have pp : (i:ℝ) ≤ -m := by exact_mod_cast p
      have j := mul_le_mul_of_nonneg_left pp ha.le
      have hl := l.resolve_right (fun h => p.not_gt h.1)
      constructor
      · linarith
      rcases r with r|r
      · linarith
      exact lt_of_le_of_ne (by linarith [r.2.1]) (by intro he; apply nr; linarith)
    · have pp : (m:ℝ) ≤ i := by exact_mod_cast p
      have j := mul_le_mul_of_nonneg_left pp ha.le
      have hr := r.resolve_right (fun h => p.not_gt h.1)
      constructor
      · rcases l with l|l
        · linarith
        exact lt_of_le_of_ne (by linarith [l.2.2]) (by intro he; apply nl; linarith)
      linarith
  rcases lt_trichotomy k 0 with h|h|h
  · exact (h1.not_gt (mul_lt_mul_of_neg_left bounds.2 h)).elim
  · exact h
  exact (h2.not_gt (mul_lt_mul_of_pos_left bounds.1 h)).elim

theorem Harm.saddle (h : Harm r t m f) (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < t)
    (hr : Ranked r m) (hf : Std f a m) (ha : 0 < a) (reg : Regular f) (u : P) :
    Saddle (Proj u f) := by
  intro v
  simp only [dx,dy,sub_add_cancel,sub_nonneg,sub_nonpos,sub_eq_zero]
  intro h1 h2 h3 h4
  by_cases i : v ∈ Box m
  · have H := ((h.proj u).localMin ht i (by
      intro w hw; rcases hw with rfl|rfl|rfl|rfl <;> assumption)).2 hp
    exact ⟨H _ (.inl rfl),(H _ (.inr (.inl rfl))).symm,
      H _ (.inr (.inr (.inl rfl))),(H _ (.inr (.inr (.inr rfl)))).symm⟩
  suffices u.1 = 0 ∧ u.2 = 0 by simp [Proj,cr,this.1,this.2]
  have bd (w : V) (hw : w ∈ Box m) :=
    h.boundary ht hr hf ha (v := w) (by simp [Box] at hw ⊢; omega)
  by_cases p : v.1 ≤ -m ∨ m ≤ v.1
  · have hh : dy f v = (0,a) ∧ dy f (v-Y) = (0,a) := by
      simp only [dy,sub_add_cancel,hf _ i,hf (v+Y) (by simp [Box,Y]; omega),
        hf (v-Y) (by simp [Box,Y]; omega)]
      simp [pt,Y,Prod.ext_iff]; constructor <;> ring
    have h0 : u.1 = 0 := by
      have a1 : 0 ≤ dy (Proj u f) v := sub_nonneg.mpr h3
      have a2 : dy (Proj u f) (v-Y) ≤ 0 := by simpa [dy] using sub_nonpos.mpr h4
      simp only [pdy,hh.1,hh.2,cr] at a1 a2
      exact (mul_eq_zero.mp (show u.1*a = 0 by linarith)).resolve_right ha.ne'
    have nz (w) (hw : w ∈ ({v,v-X} : Set V)) : (dx f w).1 ≠ 0 := by
      have hg := reg v w hw v (by simp)
      contrapose! hg
      simp [hh.1,hg,cr]
    refine ⟨h0, neg_eq_zero.mp ?_⟩
    apply side (k := -u.2) (lo := (f (v-X)).1) (hi := (f (v+X)).1)
      (mid := (f v).1) ha (by rw [hf _ i]; rfl) p
    · by_cases c : v-X ∈ Box m
      · exact .inr ⟨by simp [Box,X] at c; omega,(bd _ c).1,(bd _ c).2.1⟩
      exact .inl (by rw [hf _ c]; simp [pt,X])
    · by_cases c : v+X ∈ Box m
      · exact .inr ⟨by simp [Box,X] at c; omega,(bd _ c).1,(bd _ c).2.1⟩
      exact .inl (by rw [hf _ c]; simp [pt,X])
    · simpa [dx] using nz (v-X) (by simp)
    · exact nz v (by simp)
    · simpa [Proj,cr,h0] using h1
    · simpa [Proj,cr,h0] using h2
  have p' : v.2 ≤ -m ∨ m ≤ v.2 := by simp [Box] at i; omega
  have hh : dx f v = (a,0) ∧ dx f (v-X) = (a,0) := by
    simp only [dx,sub_add_cancel,hf _ i,hf (v+X) (by simp [Box,X]; omega),
      hf (v-X) (by simp [Box,X]; omega)]
    simp [pt,X,Prod.ext_iff]; constructor <;> ring
  have h0 : u.2 = 0 := by
    have a1 : 0 ≤ dx (Proj u f) v := sub_nonneg.mpr h1
    have a2 : dx (Proj u f) (v-X) ≤ 0 := by simpa [dx] using sub_nonpos.mpr h2
    simp only [pdx,hh.1,hh.2,cr] at a1 a2
    exact (mul_eq_zero.mp (show u.2*a = 0 by linarith)).resolve_right ha.ne'
  have nz (w) (hw : w ∈ ({v,v-Y} : Set V)) : (dy f w).2 ≠ 0 := by
    have hg := reg v v (by simp) w hw
    contrapose! hg
    simp [hh.1,hg,cr]
  refine ⟨?_,h0⟩
  apply side (k := u.1) (lo := (f (v-Y)).2) (hi := (f (v+Y)).2)
    (mid := (f v).2) ha (by rw [hf _ i]; rfl) p'
  · by_cases c : v-Y ∈ Box m
    · exact .inr ⟨by simp [Box,Y] at c; omega,(bd _ c).2.2⟩
    exact .inl (by rw [hf _ c]; simp [pt,Y])
  · by_cases c : v+Y ∈ Box m
    · exact .inr ⟨by simp [Box,Y] at c; omega,(bd _ c).2.2⟩
    exact .inl (by rw [hf _ c]; simp [pt,Y])
  · simpa [dy] using nz (v-Y) (by simp)
  · exact nz v (by simp)
  · simpa [Proj,cr,h0] using h3
  · simpa [Proj,cr,h0] using h4

theorem Harm.unique (h : Harm r t m f) (ht : t ∈ Icc (0:ℝ) 1) (hr : Ranked r m)
    (hz : ∀ v ∉ Box m, f v = 0) : f = 0 := by
  funext v
  by_cases i : v ∈ Box m
  · have H (u) : 0 ≤ Proj u f v :=
      (h.proj u).minimum ht hr (fun w _ hw => by simp [Proj,hz w hw,cr]) v i
    have h1 := H (0,1)
    have h2 := H (0,-1)
    have h3 := H (1,0)
    have h4 := H (-1,0)
    simp [Proj,cr] at h1 h2 h3 h4
    ext <;> simp <;> linarith
  exact hz v i

theorem lap_sub (r : ∀ v, Rule v) (t : ℝ) (f g : V → P) (v : V) :
    Lap r t (f-g) v = Lap r t f v - Lap r t g v := by
  simp only [Lap,Pi.sub_apply]
  module

abbrev W (m : ℤ) := ↥(Box m) → P
local instance boxFin (m : ℤ) : Fintype (Box m) := (finBox m).fintype
open Classical in
def ext0 (x : W m) : V → P := fun v => if h : v ∈ Box m then x ⟨v,h⟩ else 0

theorem ext_sub (x y : W m) : ext0 (x-y) = ext0 x - ext0 y := by
  funext v; by_cases h : v ∈ Box m <;> simp [ext0,h]

def op (r : ∀ v, Rule v) (m : ℤ) (t : ℝ) : W m →L[ℝ] W m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x v => Lap r t (ext0 x) v.val
    map_add' := by
      intro x y
      have eq : ext0 (x+y) = ext0 x + ext0 y := by
        funext v; by_cases h : v ∈ Box m <;> simp [ext0,h]
      funext v
      simp only [eq,Lap,Pi.add_apply]
      module
    map_smul' := by
      intro c x
      have eq : ext0 (c • x) = c • ext0 x := by
        funext v; by_cases h : v ∈ Box m <;> simp [ext0,h]
      funext v
      simp only [eq,Lap,Pi.smul_apply,RingHom.id_apply]
      module }

theorem opUnit (hr : Ranked r m) (ht : t ∈ Icc (0:ℝ) 1) : IsUnit (op r m t) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  suffices Function.Injective (op r m t) from
    ⟨this, (LinearMap.injective_iff_surjective (f := (op r m t).toLinearMap)).mp this⟩
  intro x y e
  have h : Harm r t m (ext0 (x-y)) := by
    intro v hv
    rw [ext_sub,lap_sub,sub_eq_zero]
    exact congrFun e ⟨v,hv⟩
  have a := h.unique ht hr (fun v hv => by simp [ext0,hv])
  funext v
  simpa [ext0,v.property,sub_eq_zero] using congrFun a v.val

theorem opAn (r : ∀ v, Rule v) (m : ℤ) (t : ℝ) : AnalyticAt ℝ (op r m) t := by
  have e : op r m = fun u : ℝ => (1-u) • op r m 0 + u • op r m 1 := by
    funext u; apply ContinuousLinearMap.ext; intro x; funext v
    change Lap r u (ext0 x) v.val =
      (1-u) • Lap r 0 (ext0 x) v.val + u • Lap r 1 (ext0 x) v.val
    simp [Lap]
  rw [e]
  exact ((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add
    (analyticAt_id.smul analyticAt_const)

theorem deformation (hr : Ranked r m) (hf : Std f a m) (h0 : Harm r 0 m f) :
    ∃ F : ℝ → V → P, F 0 = f ∧ F 1 = pt a ∧
      (∀ t, Std (F t) a m) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Harm r t m (F t)) ∧
      ∀ v, AnalyticOnNhd ℝ (fun t => F t v) (Icc 0 1) := by
  let b : W m := fun v => Lap r 1 f v.val
  let x := fun t : ℝ => Ring.inverse (op r m t) (t • b)
  let F := fun t => f - ext0 (x t)
  have hF (t : ℝ) : Std (F t) a m := fun v hv => by simp [F,ext0,hv,hf _ hv]
  have eF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Harm r t m (F t) := by
    have hu := Ring.mul_inverse_cancel _ (opUnit hr ht)
    have eq : op r m t (x t) = t • b :=
      DFunLike.congr_fun hu (t • b)
    intro v hv
    unfold F
    rw [lap_sub,sub_eq_zero]
    have h : Lap r t f v = (1-t) • Lap r 0 f v + t • Lap r 1 f v := by simp [Lap]
    rw [h,h0 _ hv,smul_zero,zero_add]
    exact (congrFun eq ⟨v,hv⟩).symm
  refine ⟨F,?_,?_,hF,eF,?_⟩
  · funext v
    by_cases h : v ∈ Box m <;> simp [F,ext0,h,x]
  · have h : Harm r 1 m (F 1 - pt a) := by
      intro v hv
      rw [lap_sub,eF 1 (by simp) v hv]
      ext <;> simp [Lap,pt,X,Y] <;> ring
    exact sub_eq_zero.mp (h.unique (by simp) hr (fun v hv => sub_eq_zero.mpr (hF 1 v hv)))
  intro v t ht
  have hi : AnalyticAt ℝ (fun s => Ring.inverse (op r m s)) t :=
    (analyticAt_inverse (𝕜 := ℝ) (opUnit hr ht).unit).comp (f := op r m) (opAn r m t)
  have hx : AnalyticAt ℝ x t :=
    ((ContinuousLinearMap.id ℝ (W m →L[ℝ] W m)).analyticAt_bilinear _).comp
      (hi.prod (analyticAt_id.smul analyticAt_const))
  by_cases hv : v ∈ Box m
  · simp only [F,Pi.sub_apply,ext0,dif_pos hv]
    exact analyticAt_const.sub (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Box m => P)
      ⟨v,hv⟩).analyticAt _).comp hx)
  simp only [F,Pi.sub_apply,ext0,dif_neg hv]
  exact analyticAt_const

theorem perturb (hr : Ranked r m) (hf : Std f a m) (h0 : Harm r 0 m f) (ha : 0 < a)
    {ε : ℝ} (he : 0 < ε) : ∃ g, Std g a m ∧ Good g ∧ ∀ v, dist (g v) (f v) < ε := by
  obtain ⟨F,F0,F1,S,H,A⟩ := deformation hr hf h0
  have reg (i j : V) : ∀ᶠ t in 𝓝[>] (0:ℝ), cr (dx (F t) i) (dy (F t) j) ≠ 0 := by
    let d := fun t => cr (dx (F t) i) (dy (F t) j)
    have hd : AnalyticOnNhd ℝ d (Icc 0 1) := by
      intro t ht
      have x := (A (i+X) t ht).sub (A i t ht)
      have y := (A (j+Y) t ht).sub (A j t ht)
      exact ((analyticAt_fst.comp x).mul (analyticAt_snd.comp y)).sub
        ((analyticAt_snd.comp x).mul (analyticAt_fst.comp y))
    apply Eventually.filter_mono (nhdsGT_le_nhdsNE _)
    apply (hd 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    have ee : d 1 = 0 :=
      hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
        (by simp : (0:ℝ) ∈ Icc 0 1) hz (by simp)
    have h1 : d 1 = a*a := by simp [d,F1,cr,dx,dy,pt,X,Y]; ring
    exact (mul_pos ha ha).ne' (h1.symm.trans ee)
  have hR : ∀ᶠ t in 𝓝[>] (0:ℝ), Regular (F t) := by
    let R := fun t v => ∀ i ∈ ({v,v-X} : Set V), ∀ j ∈ ({v,v-Y} : Set V),
      cr (dx (F t) i) (dy (F t) j) ≠ 0
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ Box (m+1), R t v := by
      apply (eventually_all_finite (finBox _)).mpr
      intro v _
      simp only [R,forall_mem_insert,mem_singleton_iff,forall_eq]
      exact ((reg v v).and (reg v (v-Y))).and ((reg (v-X) v).and (reg (v-X) (v-Y)))
    filter_upwards [ev] with t h v
    by_cases hv : v ∈ Box (m+1)
    · exact h v hv
    obtain ⟨p,q,k,l⟩ := (S t).out hv
    simp [p,q,k,l,cr,ha.ne']
  have close : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ Box m, dist (F t v) (f v) < ε := by
    apply (eventually_all_finite (finBox _)).mpr
    intro v _
    have hc := (A v 0 (by simp)).continuousAt
    exact (hc.eventually (Metric.ball_mem_nhds _ he) |>.mono
      (fun t ht => by simpa [Metric.mem_ball,F0] using ht)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,rg,cl,hp,ht⟩ := (hR.and (close.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)))).exists
  change 0 < t at hp
  have mem : t ∈ Icc (0:ℝ) 1 := ⟨hp.le,ht.le⟩
  refine ⟨F t,S t,oriented ha (S t) rg ((H t mem).saddle mem hp hr (S t) ha rg),fun v => ?_⟩
  by_cases hv : v ∈ Box m
  · exact cl _ hv
  simpa [S _ _ hv,hf _ hv] using he

def rnd (a : ℝ) (x : P) : V := (round (x.1/a),round (x.2/a))

theorem rnd_pt (ha : 0 < a) (v : V) : rnd a (pt a v) = v := by
  simp [rnd,pt,mul_div_cancel_left₀ _ ha.ne']

theorem rnd_bound (ha : 0 < a) (z : P) : dist (pt a (rnd a z)) z ≤ a/2 := by
  have h (x : ℝ) : |a*round (x/a) - x| ≤ a/2 := by
    rw [abs_sub_comm]
    have h := mul_le_mul_of_nonneg_left (abs_sub_round (x/a)) ha.le
    rwa [← abs_of_pos ha, ← abs_mul,abs_of_pos ha,mul_sub,mul_div_cancel₀ _ ha.ne',
      mul_one_div] at h
  simpa [pt,rnd,Prod.dist_eq,Real.dist_eq] using And.intro (h z.1) (h z.2)

theorem short {i j : ℤ} (ha : 0 < a) (h : |a*i-a*j| < 2*a) : i = j ∨ i = j+1 ∨ i = j-1 := by
  rw [← mul_sub,abs_mul,abs_of_pos ha,mul_comm (2:ℝ),mul_lt_mul_iff_right₀ ha,abs_lt] at h
  norm_cast at h
  omega

theorem gridPath {b c : ℝ} (ha : 0 < a) (hbc : b ≤ c) (γ : ℝ → P) (hg : Continuous γ)
    (Q : ℝ → V → Prop)
    (step : ∀ s ∈ Icc b c, ∀ t ∈ Icc b c, s < t →
      ∀ v w, Adj v w ∨ v = w → dist (pt a w) (γ t) < a → Q s v → Q t w)
    (ini : Q b (rnd a (γ b))) : Q c (rnd a (γ c)) := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (f := γ) (show ContinuousOn γ (Icc b c) from hg.continuousOn))
      (a/2) (half_pos ha)
  let r := fun t => rnd a (γ t)
  have localStep (s t : ℝ) (hs : s ∈ Icc b c) (ht : t ∈ Icc b c)
      (h : s < t) (e : t-s < δ) (q : Q s (r s)) : Q t (r t) := by
    let u := (s+t)/2
    have us : s < u := by unfold u; linarith
    have ut : u < t := by unfold u; linarith
    have hu' : u ∈ Icc b c := ⟨hs.1.trans us.le,ut.le.trans ht.2⟩
    have near (x y : ℝ) (hx : x ∈ Icc b c) (hy : y ∈ Icc b c) (d : |x-y| < δ) :
        dist (pt a (r x)) (γ y) < a := by
      have l := hu x hx y hy (show dist x y < δ by simpa [Real.dist_eq])
      exact lt_of_le_of_lt (dist_triangle _ (γ x) _) (by
        unfold r; linarith [rnd_bound ha (γ x)])
    have e1 := near s u hs hu' (by rw [abs_lt]; constructor <;> linarith)
    have e2 := near t u ht hu' (by rw [abs_lt]; constructor <;> linarith)
    let z : V := ((r t).1,(r s).2)
    have eh : dist (pt a (r t)) (pt a (r s)) < 2*a := by
      linarith [dist_triangle_right (pt a (r t)) (pt a (r s)) (γ u)]
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at eh
    have st : Q u z := by
      apply step s hs u hu' us (r s) z _ _ q
      · rcases short ha (i := (r t).1) (j := (r s).1) eh.1 with l|l|l
        · right; exact Prod.ext l.symm rfl
        · left; left; exact Prod.ext l (by simp [z,X])
        · left; right; left; exact Prod.ext l (by simp [z,X])
      · simp only [Prod.dist_eq,max_lt_iff] at e1 e2 ⊢
        exact ⟨e2.1,e1.2⟩
    apply step u hu' t ht ut z (r t) _ (near t t ht ht (by simpa using hd)) st
    rcases short ha (i := (r t).2) (j := (r s).2) eh.2 with l|l|l
    · right; exact Prod.ext rfl l.symm
    · left; right; right; left; exact Prod.ext (by simp [z,Y]) l
    · left; right; right; right; exact Prod.ext (by simp [z,Y]) l
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-b)/δ)
  have loop (k : ℕ) (x : ℝ) (hx : x ∈ Icc b c) (lt : x-b < k*δ) : Q x (r x) := by
    induction k generalizing x with
    | zero => simp at lt; linarith [hx.1]
    | succ k ih =>
      rcases hx.1.eq_or_lt with eq|le
      · subst x; exact ini
      rw [Nat.cast_succ,add_mul,one_mul] at lt
      by_cases h : x-b < δ
      · exact localStep b x ⟨le_rfl,hbc⟩ hx le h ini
      obtain ⟨w,l,p⟩ := exists_between (show x-δ < min x (b+k*δ) by
        rw [lt_min_iff]; constructor <;> linarith)
      have j := lt_min_iff.mp p
      have hw : w ∈ Icc b c := ⟨by linarith,j.1.le.trans hx.2⟩
      exact localStep w x hw hx j.1 (by linarith) (ih w hw (by linarith [j.2]))
  exact loop n c ⟨hbc,le_rfl⟩ ((div_lt_iff₀ hd).mp hn)

inductive Trail (U : V → ℝ → Prop) (s : V) (a : ℝ) : V → ℝ → Finset V → Prop
| start : Trail U s a s a {s}
| step {v w x y S} : Trail U s a v x S → Adj v w → w ∉ S → x < y → U w y →
    Trail U s a w y (insert w S)

variable {U : V → ℝ → Prop} {s v w : V} {x y : ℝ} {S : Finset V}

theorem Trail.last (p : Trail U s a v x S) : v ∈ S := by
  cases p <;> simp

theorem Trail.shorten (p : Trail U s a v x S) (hw : w ∈ S) (hn : w ≠ s)
    (lt : x < y) (ok : U w y) : ∃ T, Trail U s a w y T := by
  induction p with
  | start => simp_all
  | @step v z b c T p e h l u ih =>
    rcases Finset.mem_insert.mp hw with rfl|h'
    · exact ⟨_,p.step e h (l.trans lt) ok⟩
    exact ih h' (l.trans lt)

theorem Trail.advance (p : Trail U s a v x S) (e : Adj v w ∨ v = w) (hn : w ≠ s)
    (lt : x < y) (ok : U w y) : ∃ T, Trail U s a w y T := by
  by_cases h : w ∈ S
  · exact p.shorten h hn lt ok
  exact ⟨_,p.step (e.resolve_right (fun he => h (he ▸ p.last))) h lt ok⟩

theorem Adj.rev (h : Adj v w) : Adj w v := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [Adj]

theorem Trail.labels (p : Trail U s a v x S) :
    ∃ b : V → ℝ, b s = a ∧ b v = x ∧ s ∈ S ∧
      ∀ z ∈ S, (z ≠ s → U z (b z) ∧ ∃ i ∈ S, Adj z i ∧ b i < b z) ∧
               (z ≠ v → ∃ i ∈ S, Adj z i ∧ b z < b i) := by
  induction p with
  | start => exact ⟨fun _ => a,by simp⟩
  | @step v w x y S p e h l u ih =>
    obtain ⟨b,bs,bv,hs,hb⟩ := ih
    let c := Function.update b w y
    have old (i) (hi : i ∈ S) : c i = b i :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have cw : c w = y := by simp [c]
    refine ⟨c,(old s hs).trans bs,cw,Finset.mem_insert_of_mem hs,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · refine ⟨fun _ => ⟨cw.symm ▸ u,v,Finset.mem_insert_of_mem p.last,e.rev,?_⟩,by simp⟩
      rwa [old v p.last,bv,cw]
    rw [old z hz]
    constructor
    · intro ne
      obtain ⟨h1,i,hi,h2,h3⟩ := (hb z hz).1 ne
      exact ⟨h1,i,Finset.mem_insert_of_mem hi,h2,by rwa [old i hi]⟩
    · intro _
      by_cases j : z = v
      · subst z
        exact ⟨w,by simp,e,by rwa [bv,cw]⟩
      obtain ⟨i,hi,h2,h3⟩ := (hb z hz).2 j
      exact ⟨i,Finset.mem_insert_of_mem hi,h2,by rwa [old i hi]⟩

structure Mesh (H : P ≃ₜ P) (a d : ℝ) (m : ℤ) : Prop where
  ha : 0 < a
  small : a < 1/8
  ad : a ≤ d
  size : a*m = 1/2
  fix : ∀ z, 1/4 ≤ ‖z‖ → H z = z
  fine : ∀ z z', dist z z' ≤ 2*a → dist (H z) (H z') < d/8

variable {H : P ≃ₜ P} {d : ℝ}

def G (H : P ≃ₜ P) (a : ℝ) (v : V) := H (pt a v)
theorem ptout (ha : 0 < a) {v} (i : v ∉ Box m) : a*m ≤ ‖pt a v‖ := by
  simp only [pt,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_pos ha,le_max_iff,
    mul_le_mul_iff_right₀ ha,le_abs]
  norm_cast
  simp [Box] at i
  omega

theorem Mesh.ext (M : Mesh H a d m) : Std (G H a) a m :=
  fun v hv => M.fix _ (by linarith [ptout M.ha hv,M.size])

theorem Mesh.bound (M : Mesh H a d m) {v} (hv : v ∈ Box m) : ‖G H a v‖ < 1/2 := by
  by_contra! hn
  have he := H.injective (M.fix (G H a v) (by linarith))
  change G H a v = pt a v at he
  rw [he, ← M.size] at hn
  have ha := M.ha
  simp only [pt,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_of_pos ha,le_max_iff,
    mul_le_mul_iff_right₀ ha,le_abs] at hn
  norm_cast at hn
  simp [Box] at hv
  omega

theorem Mesh.near (M : Mesh H a d m) {v w} (e : Adj v w) :
    dist (G H a v) (G H a w) < d/8 := by
  apply M.fine
  have ha := M.ha
  rcases e with rfl|rfl|rfl|rfl <;>
    simp [X,Y,pt,Prod.dist_eq,Real.dist_eq,abs_le] <;> constructor <;>
    linarith

def Line (H : P ≃ₜ P) (a d y : ℝ) (m : ℤ) (S : Finset V) (b : V → ℝ) :=
  (∀ v ∈ S, dist (G H a v) (b v,y) < d/8) ∧
  (∀ v ∈ S, v ∉ Box m → pt a v = (b v,y)) ∧
  (∀ v ∈ S, v ∈ Box m → (∃ p ∈ S, Adj v p ∧ b p < b v) ∧ (∃ q ∈ S, Adj v q ∧ b v < b q)) ∧
  ∀ x : ℝ, |x| ≤ 1/2 → ∃ v ∈ S, |b v-x| < d

theorem Mesh.line (M : Mesh H a d m) (j : ℤ) (hj : |a*j| ≤ 1/2-a) :
    ∃ S b, Line H a d (a*j) m S b := by
  let y : ℝ := a*j
  let l : V := (-m,j)
  let r : V := (m,j)
  let A := -(1/2:ℝ)
  let B := (1/2:ℝ)
  have ha := M.ha
  have hd := ha.trans_le M.ad
  have sm := M.small
  have eq := M.size
  have lp : pt a l = (A,y) := by simp [pt,l,A,y,eq]
  have rp : pt a r = (B,y) := by simp [pt,r,B,y,eq]
  have lo : l ∉ Box m := by simp [l,Box]
  have ro : r ∉ Box m := by simp [r,Box]
  have lr : l ≠ r := fun h => by
    have e := lp.symm.trans ((congrArg (pt a) h).trans rp)
    norm_num [A,B] at e
  let γ := fun t : ℝ => H.symm (t,y)
  have gl : γ (A+a) = pt a (l+X) := by
    apply H.symm_apply_eq.mpr
    rw [M.fix]
    · ext <;> simp [pt,l,X,A,y]; linarith
    · simp [pt,l,X,Prod.norm_def,Real.norm_eq_abs]
      left; rw [← abs_mul,le_abs]; right; linarith
  have gr : γ (B-a) = pt a (r-X) := by
    apply H.symm_apply_eq.mpr
    rw [M.fix]
    · ext <;> simp [pt,r,X,B,y]; linarith
    · simp [pt,r,X,Prod.norm_def,Real.norm_eq_abs]
      left; rw [← abs_mul,le_abs]; left; linarith
  let U := fun v x => dist (G H a v) (x,y) < d/8 ∧ (v ∈ Box m ∨ v = r ∧ x = B)
  have ok (t) (ht : t ∈ Icc (A+a) (B-a)) (v) (h : dist (pt a v) (γ t) < a) :
      U v t ∧ v ∈ Box m := by
    have bound : ‖γ t‖ ≤ B-a := by
      by_contra! b
      have e : (t,y) = γ t := by
        have h1 := M.fix (γ t) (by unfold B at b; linarith)
        exact (H.apply_symm_apply _).symm.trans h1
      rw [← e,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at b
      exact b.not_ge (max_le (abs_le.mpr ⟨by unfold A B at *; linarith [ht.1],ht.2⟩)
        (show |y| ≤ B-a from hj))
    have i : v ∈ Box m := by
      by_contra o
      have k := dist_triangle (pt a v) (γ t) 0
      simp only [dist_zero_right] at k
      unfold B at bound; linarith [ptout ha o]
    refine ⟨⟨?_,.inl i⟩,i⟩
    have k := M.fine _ _ (show dist (pt a v) (γ t) ≤ 2*a by linarith)
    simpa [G,γ] using k
  have ab : A+a ≤ B-a := by unfold A B; linarith
  obtain ⟨T,p⟩ := gridPath ha ab γ (by unfold γ; fun_prop)
    (fun t v => ∃ S, Trail U l A v t S) (by
      intro s hs t ht lt v w e hw h
      obtain ⟨S,q⟩ := h
      obtain ⟨u,i⟩ := ok t ht w hw
      exact q.advance e (by rintro rfl; contradiction) lt u) (by
      rw [gl,rnd_pt ha]
      obtain ⟨u,i⟩ := ok (A+a) ⟨le_rfl,ab⟩ (l+X) (by rw [gl,dist_self]; exact ha)
      exact Trail.start.advance (.inl (.inl rfl)) (by rintro e; rw [e] at i; contradiction)
        (by linarith) u)
  rw [gr,rnd_pt ha] at p
  obtain ⟨S,walk⟩ := p.advance (w := r) (.inl (.inl (sub_add_cancel _ _).symm))
    lr.symm (show B-a < B by linarith)
    ⟨by rw [M.ext _ ro,rp,dist_self]; positivity,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨b,bl,br,hl,hb⟩ := walk.labels
  have close (v) (hv : v ∈ S) : dist (G H a v) (b v,y) < d/8 := by
    by_cases e : v = l
    · rw [e,M.ext _ lo,lp,bl,dist_self]; positivity
    exact ((hb v hv).1 e).1.1
  refine ⟨S,b,close,?_,?_,?_⟩
  · intro v hv o
    by_cases e : v = l
    · rw [e,lp,bl]
    obtain ⟨e,k⟩ := (((hb v hv).1 e).1.2.resolve_left o)
    rw [k,e,rp]
  · intro v hv i
    exact ⟨((hb v hv).1 (by rintro rfl; contradiction)).2,
      (hb v hv).2 (by rintro rfl; contradiction)⟩
  intro x hx
  have xx := abs_le.mp hx
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (S.filter (fun v => b v ≤ x)) b
    ⟨l,Finset.mem_filter.mpr ⟨hl,by rw [bl];exact xx.1⟩⟩
  obtain ⟨hv,hxv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hv,abs_lt.mpr ⟨?_,by linarith⟩⟩
  by_cases e : v = r
  · rw [e,br]; unfold B; linarith [xx.2]
  obtain ⟨w,hw,adj,lt⟩ := (hb v hv).2 e
  have hlt : x < b w := lt_of_not_ge fun h => lt.not_ge (hmax w (Finset.mem_filter.mpr ⟨hw,h⟩))
  have h : dist ((b v,y) : P) (b w,y) < d := by
    linarith [dist_triangle_left (b v,y) (b w,y) (G H a v),
      dist_triangle (G H a v) (G H a w) (b w,y),close v hv,close w hw,M.near adj]
  simp [Prod.dist_eq,Real.dist_eq] at h
  linarith [(abs_lt.mp h).1]

def Valid (m : ℤ) (a : ℝ) (S : Set V) (f : V → P) (l : V → ℕ) :=
  Std f a m ∧ (∀ v ∉ Box m, v ∈ S) ∧
  ∀ v ∈ S, v ∈ Box m → ∃ p ∈ S, Adj v p ∧ l p < l v ∧
    (f p = f v ∨ (f p).2 = (f v).2 ∧ (f p).1 < (f v).1 ∧
      ∃ q ∈ S, Adj v q ∧ (f q).2 = (f v).2 ∧ (f v).1 < (f q).1)

theorem Valid.rules {S : Set V} {l} (h : Valid m a S f l) (all : ∀ v, v ∈ S) :
    ∃ r, Ranked r m ∧ Harm r 0 m f := by
  have aux (v : V) : ∃ R : Rule v, v ∈ Box m → l R.p < l v ∧
      R.a • (f R.p - f v) + R.b • (f R.q - f v) = 0 := by
    by_cases i : v ∈ Box m
    · obtain ⟨p,_,e,lt,w⟩ := h.2.2 _ (all v) i
      rcases w with eq|⟨eq,hp,q,_,e',eq',hq⟩
      · exact ⟨⟨p,p,e,e,1,1,one_pos,one_pos⟩,fun _ => ⟨lt,by simp [eq]⟩⟩
      refine ⟨⟨p,q,e,e',(f q).1 - (f v).1,(f v).1 - (f p).1,
        sub_pos.mpr hq,sub_pos.mpr hp⟩,fun _ => ⟨lt,?_⟩⟩
      ext <;> simp [eq,eq']; ring
    exact ⟨⟨v+X,v+X,.inl rfl,.inl rfl,1,1,one_pos,one_pos⟩,fun k => (i k).elim⟩
  choose r hr using aux
  exact ⟨r,⟨l,fun v hv => (hr v hv).1⟩,fun v hv => by simp [Lap,(hr v hv).2]⟩

def DenseGrid (H : P ≃ₜ P) (a d : ℝ) (m : ℤ) (S : Set V) :=
  ∀ v ∈ Box m, ∃ w ∈ S, dist (G H a v) (G H a w) < 4*d

def Fits (H : P ≃ₜ P) (a : ℝ) (m : ℤ) (S : Set V) (e : ℝ) :=
  ∃ f l, Valid m a S f l ∧ ∀ v ∈ S, dist (G H a v) (f v) < e

theorem Mesh.seed (M : Mesh H a d m) (hd : d < 1/8)
    (hd' : ∃ n : ℤ, d = a*n) :
    ∃ S, Fits H a m S d ∧ DenseGrid H a d m S := by
  classical
  have ha := M.ha
  have dp := ha.trans_le M.ad
  obtain ⟨n,hn⟩ := hd'
  let I := {k : ℤ // |d*k| ≤ 1/2-a}
  have cover (z : ℝ) (hz : |z| ≤ 1/2) : ∃ k : I, |z-d*k.val| ≤ 3*d := by
    let w := min (1/2 - 2*d) (max (-(1/2 - 2*d)) z)
    have b : |w| ≤ 1/2-2*d ∧ |w-z| ≤ 2*d := by
      simp only [abs_le] at hz ⊢
      unfold w
      grind
    have eq : |w-d*round (w/d)| ≤ d/2 := by
      have h := mul_le_mul_of_nonneg_left (abs_sub_round (w/d)) dp.le
      rwa [← abs_of_pos dp,← abs_mul,abs_of_pos dp,mul_sub,mul_div_cancel₀ _ dp.ne',mul_one_div] at h
    rw [abs_le] at eq
    simp only [abs_le] at b
    exact ⟨⟨round (w/d),abs_le.mpr ⟨by linarith [M.ad],by linarith [M.ad]⟩⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have aux (k : I) : ∃ S b, Line H a d (d*k.val) m S b := by
    rw [show d*k.val = a*((n*k.val : ℤ) : ℝ) by rw [Int.cast_mul,← mul_assoc,← hn]]
    exact M.line _ (by rw [Int.cast_mul,← mul_assoc,← hn]; exact k.property)
  choose T b ht using aux
  have uniq (v) (k j : I) (p : v ∈ T k) (q : v ∈ T j) : k = j := by
    have e := dist_triangle_left ((b k v,d*k.val) : P) (b j v,d*j.val) (G H a v)
    have l : dist ((b k v,d*k.val) : P) (b j v,d*j.val) < d := by
      linarith [(ht k).1 _ p,(ht j).1 _ q]
    rw [Prod.dist_eq,max_lt_iff] at l
    have ll := l.2
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos dp,mul_lt_iff_lt_one_right dp,abs_lt] at ll
    ext
    norm_cast at ll
    omega
  let f := fun v => if h : ∃ k, v ∈ T k then (b h.choose v,d*h.choose.val) else pt a v
  have eq (k : I) (v) (hv : v ∈ T k) : f v = (b k v,d*k.val) := by
    have h : ∃ k, v ∈ T k := ⟨k,hv⟩
    simp only [f,dif_pos h,uniq v h.choose k h.choose_spec hv]
  let S := {v | v ∉ Box m ∨ ∃ k, v ∈ T k}
  let L := fun v => (finBox m).toFinset.filter (fun w => (f w).1 < (f v).1)
  let rank := fun v => if v ∈ Box m then (L v).card+1 else 0
  have std : Std f a m := by
    intro v hv
    by_cases e : ∃ k, v ∈ T k
    · obtain ⟨k,hk⟩ := e
      rw [eq k v hk]; exact ((ht k).2.1 v hk hv).symm
    simp [f,e]
  refine ⟨S,⟨f,rank,⟨std,fun v hv => .inl hv,?_⟩,?_⟩,?_⟩
  · intro v h i
    obtain ⟨k,hk⟩ := (show v ∉ Box m ∨ ∃ k, v ∈ T k from h).resolve_left (not_not.mpr i)
    obtain ⟨⟨p,hp,ep,lt⟩,q,hq,eq',gt⟩ := (ht k).2.2.1 v hk i
    refine ⟨p,.inr ⟨k,hp⟩,ep,?_,.inr ⟨?_,?_,q,.inr ⟨k,hq⟩,eq',?_,?_⟩⟩
    · simp only [rank,if_pos i]
      split
      next hi =>
        apply Nat.succ_lt_succ
        have e : (f p).1 < (f v).1 := by rw [eq k p hp,eq k v hk]; exact lt
        exact Finset.card_lt_card ⟨fun w hw => by
          obtain ⟨a1,a2⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨a1,a2.trans e⟩,
          fun hsub => by
            have j : p ∈ L v := Finset.mem_filter.mpr ⟨by simpa using hi,e⟩
            exact (lt_irrefl _) (Finset.mem_filter.mp (hsub j)).2⟩
      exact Nat.succ_pos _
    all_goals simp [eq k p hp,eq k q hq,eq k v hk,lt,gt]
  · intro v h
    rcases h with o|⟨k,hk⟩
    · simpa [std _ o,M.ext _ o] using dp
    rw [eq k v hk]
    linarith [(ht k).1 _ hk]
  intro v i
  obtain ⟨x,y⟩ := (show |(G H a v).1| < 1/2 ∧ |(G H a v).2| < 1/2 by
    simpa [Prod.norm_def] using M.bound i)
  obtain ⟨k,hk⟩ := cover _ y.le
  obtain ⟨w,hw,hb⟩ := (ht k).2.2.2 _ x.le
  refine ⟨w,.inr ⟨k,hw⟩,?_⟩
  have l : dist (G H a v) (b k w,d*k.val) ≤ 3*d := by
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_sub_comm]
    exact ⟨by linarith,hk⟩
  linarith [dist_triangle_right (G H a v) (G H a w) (b k w,d*k.val),(ht k).1 w hw]

theorem Valid.add {T : Set V} {l} (h : Valid m a T f l)
    {v w : V} (hv : v ∉ T) (hw : w ∈ T) (he : Adj v w) :
    Valid m a (insert v T) (Function.update f v (f w)) (Function.update l v (l w+1)) := by
  have n (z) (hz : z ∈ T) : z ≠ v := by rintro rfl; contradiction
  refine ⟨fun z hz => by rw [Function.update_of_ne (n z (h.2.1 z hz))]; exact h.1 _ hz,
    fun z hz => .inr (h.2.1 z hz),?_⟩
  rintro z (rfl|i) hv'
  · exact ⟨w,.inr hw,he,by simp [n _ hw],.inl (by simp [n _ hw])⟩
  obtain ⟨p,hp,e,lt,c⟩ := h.2.2 z i hv'
  refine ⟨p,.inr hp,e,by simpa [n p hp,n z i],?_⟩
  simp only [Function.update_of_ne (n p hp),Function.update_of_ne (n z i)]
  rcases c with a|⟨a,b,q,hq,j,k,l⟩
  · exact .inl a
  exact .inr ⟨a,b,q,.inr hq,j,by simpa [n q hq],by simpa [n q hq]⟩

theorem Mesh.join (M : Mesh H a d m) {T : Set V} (z : P)
    (cl : ∀ v w, Adj v w → w ∈ T → dist (G H a v) z < 24*d →
      dist (G H a w) z < 24*d → v ∈ T)
    (v w : V) (hv : dist (G H a v) z ≤ 20*d) (hw : dist (G H a w) z ≤ 20*d)
    (iw : w ∈ T) : v ∈ T := by
  let p := fun t : ℝ => (1-t) • G H a w + t • G H a v
  let γ := fun t => H.symm (p t)
  have dp := M.ha.trans_le M.ad
  have e0 : γ 0 = pt a w := by simp [γ,p,G]
  have e1 : γ 1 = pt a v := by simp [γ,p,G]
  have h := gridPath M.ha zero_le_one γ (by unfold γ p; fun_prop)
    (fun _ b => b ∈ T ∧ dist (G H a b) z < 24*d) (by
      intro s hs t ht lt u b e ne g
      have hb : dist (G H a b) z < 24*d := by
        have k := M.fine _ _ (show dist (pt a b) (γ t) ≤ 2*a by linarith [M.ha])
        have k' : dist (G H a b) (p t) < d/8 := by simpa [γ,G] using k
        have hp : dist (p t) z ≤ 20*d := (convex_closedBall z (20*d))
          (show G H a w ∈ Metric.closedBall z (20*d) from hw) hv
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
        linarith [dist_triangle (G H a b) (p t) z]
      exact ⟨e.elim (fun j => cl _ _ j.rev g.1 hb g.2) (fun j => j ▸ g.1),hb⟩)
    (by rw [e0,rnd_pt M.ha]; exact ⟨iw,by linarith⟩)
  rw [e1,rnd_pt M.ha] at h
  exact h.1

theorem Mesh.grow (M : Mesh H a d m) {S : Set V} {e} (fit : Fits H a m S e)
    (den : DenseGrid H a d m S) (C : Set P)
    (sep : ∀ z ∈ C, ∀ z' ∈ C, dist z z' < 48*d → z = z') :
    ∃ T, S ⊆ T ∧ Fits H a m T (e+48*d) ∧ DenseGrid H a d m T ∧
     ∀ v, (∃ z ∈ C, dist (G H a v) z ≤ 16*d) → v ∈ T := by
  classical
  let K := fun (T : Set V) (f : V → P) =>
    ∀ v ∈ T, ∀ z ∈ C, dist (G H a v) z < 24*d → dist (f v) z < e+24*d
  let L := fun (T : Set V) (f : V → P) (l : V → ℕ) =>
    S ⊆ T ∧ Valid m a T f l ∧ K T f ∧ ∀ v ∈ T, dist (G H a v) (f v) < e+48*d
  let R := fun T : Set V => (finBox m).toFinset.filter fun v => v ∉ T
  have dp := M.ha.trans_le M.ad
  have ex : ∃ n : ℕ, ∃ T f l, L T f l ∧ (R T).card = n := by
    obtain ⟨f,l,h,g⟩ := fit
    refine ⟨_,S,f,l,⟨subset_rfl,h,?_,fun v hv => by linarith [g v hv]⟩,rfl⟩
    intro v hv z hz lt
    linarith [dist_triangle_left (f v) z (G H a v),g v hv]
  obtain ⟨T,f,l,⟨sub,valid,bnd,near⟩,card⟩ := Nat.find_spec ex
  have cl (z) (hz : z ∈ C) (v w) (h : Adj v w) (hw : w ∈ T)
      (dv : dist (G H a v) z < 24*d) (dw : dist (G H a w) z < 24*d) : v ∈ T := by
    by_contra hv
    have bw := bnd w hw z hz dw
    have l' : L (insert v T) (Function.update f v (f w)) (Function.update l v (l w+1)) := by
      refine ⟨sub.trans (subset_insert _ _),valid.add hv hw h,?_,?_⟩
      · rintro u (rfl|hu) z' hz' lt
        · have j := sep z hz z' hz' (by linarith [dist_triangle_left z z' (G H a u)])
          simpa [← j] using bw
        rw [Function.update_of_ne (by rintro rfl; contradiction)]
        exact bnd u hu z' hz' lt
      rintro u (rfl|hu)
      · rw [Function.update_self]
        linarith [dist_triangle_right (G H a u) (f w) z]
      rw [Function.update_of_ne (by rintro rfl; contradiction)]
      exact near _ hu
    have hmin := Nat.find_min' ex ⟨_,_,_,l',rfl⟩
    rw [← card] at hmin
    apply (Finset.card_lt_card (show R (insert v T) ⊂ R T from ?_)).not_ge hmin
    have i : v ∈ Box m := by by_contra j; exact hv (valid.2.1 _ j)
    simp [R,Finset.ssubset_def,Finset.subset_iff]
    grind
  refine ⟨T,sub,⟨f,l,valid,near⟩,?_,?_⟩
  · intro v i
    obtain ⟨w,h,k⟩ := den v i
    exact ⟨w,sub h,k⟩
  rintro v ⟨z,hz,lt⟩
  by_cases i : v ∈ Box m
  · obtain ⟨w,h,k⟩ := den v i
    exact M.join z (cl z hz) v w (by linarith)
      (by linarith [dist_triangle_left (G H a w) z (G H a v)]) (sub h)
  exact valid.2.1 _ i

def centers (d u v : ℝ) := Set.range fun w : V => (u,v) + pt (64*d) w

theorem centers_sep (dp : 0 < d) (u v : ℝ) :
    ∀ z ∈ centers d u v, ∀ z' ∈ centers d u v, dist z z' < 48*d → z = z' := by
  rintro _ ⟨w,rfl⟩ _ ⟨w',rfl⟩ h
  rw [dist_add_left,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
  have aux (i j : ℤ) (e : |64*d*i - 64*d*j| < 48*d) : i = j := by
    have l := show |64*d*i - 64*d*j| < 64*d by linarith
    have pos : 0 < 64*d := by positivity
    rw [← mul_sub,abs_mul,abs_of_pos pos,mul_lt_iff_lt_one_right pos,abs_lt] at l
    norm_cast at l
    omega
  rw [show w = w' from Prod.ext (aux _ _ h.1) (aux _ _ h.2)]

theorem centers_cover (dp : 0 < d) (x : P) :
    ∃ u ∈ ({0,32*d} : Set ℝ), ∃ v ∈ ({0,32*d} : Set ℝ),
      ∃ z ∈ centers d u v, dist x z ≤ 16*d := by
  let w := rnd (32*d) x
  have aux (i : ℤ) : ∃ u ∈ ({0,32*d} : Set ℝ), u+64*d*(↑(i/2) : ℝ) = 32*d*i := by
    rcases (show i = 2*(i/2) ∨ i = 1+2*(i/2) by omega) with h|h
    · refine ⟨0,by simp,?_⟩
      have e : (i:ℝ) = 2*↑(i/2) := by exact_mod_cast h
      linear_combination -32*d*e
    · refine ⟨32*d,by simp,?_⟩
      have e : (i:ℝ) = 1+2*↑(i/2) := by exact_mod_cast h
      linear_combination -32*d*e
  obtain ⟨u,hu,eu⟩ := aux w.1
  obtain ⟨v,hv,ev⟩ := aux w.2
  refine ⟨u,hu,v,hv,pt (32*d) w,⟨(w.1/2,w.2/2),Prod.ext eu ev⟩,?_⟩
  rw [dist_comm]
  unfold w
  linarith [rnd_bound (show 0 < 32*d by positivity) x]

theorem Mesh.solve (M : Mesh H a d m) (hd : d < 1/8) (hd' : ∃ n : ℤ, d = a*n) :
    ∃ f, Std f a m ∧ Good f ∧ ∀ v, dist (G H a v) (f v) < 194*d := by
  have dp := M.ha.trans_le M.ad
  obtain ⟨S,h0,d0⟩ := M.seed hd hd'
  obtain ⟨A,_,h1,d1,c1⟩ := M.grow h0 d0 _ (centers_sep dp 0 0)
  obtain ⟨B,s2,h2,d2,c2⟩ := M.grow h1 d1 _ (centers_sep dp 0 (32*d))
  obtain ⟨C,s3,h3,d3,c3⟩ := M.grow h2 d2 _ (centers_sep dp (32*d) 0)
  obtain ⟨T,s4,⟨f,l,h,ne⟩,_,c4⟩ := M.grow h3 d3 _ (centers_sep dp (32*d) (32*d))
  have all (v) : v ∈ T := by
    obtain ⟨u,hu,w,hw,e⟩ := centers_cover dp (G H a v)
    simp only [mem_insert_iff,mem_singleton_iff] at hu hw
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
    · exact s4 (s3 (s2 (c1 _ e)))
    · exact s4 (s3 (c2 _ e))
    · exact s4 (c3 _ e)
    exact c4 _ e
  obtain ⟨r,hr,hf⟩ := h.rules all
  obtain ⟨g,g1,g2,g3⟩ := perturb hr h.1 hf M.ha dp
  exact ⟨g,g1,g2,fun v => by
    linarith [ne v (all v),g3 v,dist_triangle_right (G H a v) (g v) (f v)]⟩
open Real in
def sig (t x : ℝ) := smoothTransition ((x+t)/(2*t))
def ramp (t x : ℝ) := if 0 < t then ∫ u in (0:ℝ)..x, sig t u else max 0 x
def cum (t x : ℝ) := ramp t x - ramp t (x-1)
def hat (t x : ℝ) := cum t (x+1) - cum t x
def bar (t x : ℝ) := sig t x - sig t (x-1)

variable {x y t : ℝ}
theorem sig_sm (t : ℝ) : ContDiff ℝ ∞ (sig t) :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x+t)/(2*t)) by fun_prop)

theorem sig_zero (ht : 0 < t) (h : x ≤ -t) : sig t x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
theorem sig_one (ht : 0 < t) (h : t ≤ x) : sig t x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith))

theorem bar_nn (ht : 0 < t) (x : ℝ) : 0 ≤ bar t x :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith)
    (by positivity : 0 ≤ 2*t)))
theorem bar_supp (ht : 0 < t) (h : bar t x ≠ 0) : -t < x ∧ x < 1+t := by
  constructor
  · by_contra! l; exact h (by rw [bar,sig_zero ht l,sig_zero ht (by linarith),sub_self])
  · by_contra! l; exact h (by rw [bar,sig_one ht (by linarith),sig_one ht (by linarith),sub_self])

theorem ramp_der (ht : 0 < t) (x : ℝ) : HasDerivAt (ramp t) (sig t x) x := by
  have c := (sig_sm t).continuous
  unfold ramp; simp only [if_pos ht]
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem ramp_sm (ht : 0 < t) : ContDiff ℝ ∞ (ramp t) := by
  rw [show (∞ : ℕ∞ω) = ∞ + 1 from rfl,contDiff_succ_iff_deriv]
  exact ⟨fun x => (ramp_der ht x).differentiableAt,by simp,
    (show deriv (ramp t) = sig t from funext fun x => (ramp_der ht x).deriv).symm ▸ sig_sm t⟩

theorem ramp_const (ht : 0 < t) (a b c : ℝ) (h : ∀ u ∈ uIcc a b, sig t u = c) :
    ramp t b - ramp t a = (b-a)*c := by
  have cc := (sig_sm t).continuous
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ramp_der ht x)
    (cc.intervalIntegrable a b),intervalIntegral.integral_congr (g := fun _ => c) h]
  simp

theorem cum_left (ht : 0 < t) (h : x ≤ -t) : cum t x = 0 := by
  rw [cum,ramp_const ht _ _ 0, mul_zero]
  intro u hu
  rw [uIcc_of_le (by linarith : x-1 ≤ x)] at hu
  exact sig_zero ht (hu.2.trans h)

theorem cum_right (ht : 0 < t) (h : 1+t ≤ x) : cum t x = 1 := by
  rw [cum,ramp_const ht _ _ 1]
  · ring
  intro u hu
  rw [uIcc_of_le (by linarith : x-1 ≤ x)] at hu
  exact sig_one ht (by linarith [hu.1])

theorem cum_der (ht : 0 < t) (x : ℝ) : HasDerivAt (cum t) (bar t x) x := by
  have h := (ramp_der ht (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  rw [mul_one] at h
  exact (ramp_der ht x).sub h

theorem hat_nn (ht : 0 ≤ t) (x : ℝ) : 0 ≤ hat t x := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [hat,cum,ramp]; grind
  exact sub_nonneg.mpr (monotone_of_hasDerivAt_nonneg (cum_der ht) (bar_nn ht) (by linarith : x ≤ x+1))

theorem hat_supp (ht : 0 ≤ t) (h : hat t x ≠ 0) : |x| < 1+t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [hat,cum,ramp,abs_lt] at *; grind
  rw [abs_lt]
  constructor
  · by_contra! l; exact h (by rw [hat,cum_left ht (by linarith),cum_left ht (by linarith),sub_self])
  · by_contra! l; exact h (by rw [hat,cum_right ht (by linarith),cum_right ht l,sub_self])

theorem hat_der (ht : 0 < t) (x : ℝ) :
    HasDerivAt (hat t) (bar t (x+1)-bar t x) x := by
  have h := (cum_der ht (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  rw [mul_one] at h
  exact h.sub (cum_der ht x)

theorem hat_sm (ht : 0 < t) : ContDiff ℝ ∞ (hat t) := by
  have hc : ContDiff ℝ ∞ (cum t) := (ramp_sm ht).sub ((ramp_sm ht).comp
    (show ContDiff ℝ ∞ (fun x : ℝ => x-1) by fun_prop))
  exact (hc.comp (show ContDiff ℝ ∞ (fun x : ℝ => x+1) by fun_prop)).sub hc

theorem ramp_bound (t x : ℝ) : |ramp t x - max 0 x| ≤ |t| := by
  by_cases ht : 0 < t
  · rw [abs_of_pos ht,abs_le]
    have h0 : ramp t 0 = 0 := by simp [ramp,ht]
    have m : Monotone (ramp t) := monotone_of_hasDerivAt_nonneg (ramp_der ht)
      (fun _ => Real.smoothTransition.nonneg _)
    have n : Monotone (fun x => x-ramp t x) :=
      monotone_of_hasDerivAt_nonneg (f' := fun x => 1-sig t x)
      (fun x => (hasDerivAt_id' x).sub (ramp_der ht x))
      (fun _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
    rcases le_total x 0 with h|h
    · rw [max_eq_left h]
      have j : ramp t (-t) ≤ ramp t x := by
        rcases le_total (-t) x with k|k
        · exact m k
        have e := ramp_const ht x (-t) 0 (fun u hu => sig_zero ht
          (by rw [uIcc_of_le k] at hu; exact hu.2))
        linarith
      constructor <;> linarith [m h,n (show -t ≤ 0 by linarith)]
    rw [max_eq_right h]
    have j : x-ramp t x ≤ t-ramp t t := by
      rcases le_total x t with k|k
      · exact n k
      have e := ramp_const ht t x 1 (fun u hu => sig_one ht
        (by rw [uIcc_of_le k] at hu; exact hu.1))
      linarith
    constructor <;> linarith [n h,m ht.le]
  simp [ramp,ht]

theorem hat_lim {α : Type} {l : Filter α} {t x : α → ℝ} {b : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 b)) :
    Tendsto (fun i => hat (t i) (x i)) l (𝓝 (hat 0 b)) := by
  have R {u : α → ℝ} {z} (h : Tendsto u l (𝓝 z)) :
      Tendsto (fun i => ramp (t i) (u i)) l (𝓝 (ramp 0 z)) := by
    have h0 : Tendsto (fun i => ramp (t i) (u i) - max 0 (u i)) l (𝓝 0) :=
      squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (ramp_bound (t i) (u i))) (by simpa using ht.abs)
    simpa [ramp,sub_add_cancel] using h0.add ((tendsto_const_nhds (x := (0:ℝ))).max h)
  exact ((R (hx.add_const 1)).sub (R ((hx.add_const 1).sub_const 1))).sub
    ((R hx).sub (R (hx.sub_const 1)))

def seg (k : ℤ) := Finset.Icc (-k) k

theorem tele {B : Type} [AddCommGroup B] (F : ℤ → B) {l k : ℤ} (h : l ≤ k) :
    ∑ i ∈ Finset.Icc l k, (F (i-1)-F i) = F (l-1) - F k := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, k = l+n := ⟨(k-l).toNat,by omega⟩
  subst k
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp),ih,add_sub_cancel_right]; abel

variable {k : ℤ}
def Inside (k : ℤ) (x : ℝ) := |x| ≤ (k:ℝ)-2

theorem hat_sum (ht : 0 ≤ t) (h : t < 1) (hx : Inside k x) :
    ∑ i ∈ seg k, hat t (x-i) = 1 := by
  unfold Inside at hx
  have hk : -k ≤ k := by exact_mod_cast (show -(k:ℝ) ≤ k by linarith [abs_nonneg x])
  have e := tele (fun i => cum t (x-i)) hk
  simp only [Int.cast_sub,Int.cast_one,show ∀ z : ℝ, x-(z-1) = x+1-z by intro; ring,Int.cast_neg] at e
  have e' (i : ℤ) : x+1-i = x-i+1 := by ring
  simp only [e'] at e
  have l : 1+t ≤ x+1-(-↑k) := by linarith [(abs_le.mp hx).1]
  have r : x-(k:ℝ) ≤ -t := by linarith [(abs_le.mp hx).2]
  unfold seg hat
  rw [e]
  rcases ht.eq_or_lt with rfl|ht
  · simp [cum,ramp]; grind
  rw [cum_right ht l,cum_left ht r,sub_zero]

theorem bar_sum (ht : 0 < t) (h : t < 1) (hx : Inside k x) :
    ∑ i ∈ seg k, bar t (x-i) = 1 := by
  unfold Inside at hx
  have hk : -k ≤ k := by exact_mod_cast (show -(k:ℝ) ≤ k by linarith [abs_nonneg x])
  have e := tele (fun i => sig t (x-i-1)) hk
  simp only [Int.cast_sub,Int.cast_one,Int.cast_neg,
    show ∀ z : ℝ, x-(z-1)-1 = x-z by intro; ring] at e
  unfold seg bar
  rw [e,sig_one ht (by linarith [(abs_le.mp hx).1]),
    sig_zero ht (by linarith [(abs_le.mp hx).2]),sub_zero]

theorem byParts (g : ℤ → P) (ht : 0 < t) (h : t < 1) (hx : Inside k x) :
    (∑ i ∈ seg k, (bar t (x-i+1)-bar t (x-i)) • g i) =
    ∑ i ∈ seg k, bar t (x-i) • (g (i+1) - g i) := by
  unfold Inside at hx
  have hk : -k ≤ k := by exact_mod_cast (show -(k:ℝ) ≤ k by linarith [abs_nonneg x])
  have e := tele (fun i => bar t (x-i) • g (i+1)) hk
  have z : bar t (x-(-k-1 : ℤ)) = 0 := by
    by_contra ne
    have b := (bar_supp ht ne).2
    push_cast at b; linarith [(abs_le.mp hx).1]
  have z' : bar t (x-k) = 0 := by
    by_contra ne; linarith [(bar_supp ht ne).1,(abs_le.mp hx).2]
  rw [z,z',zero_smul,zero_smul,sub_zero] at e
  simp only [Int.cast_sub,Int.cast_one,sub_add_cancel,
    show ∀ z : ℝ, x-(z-1) = x-z+1 by intro; ring,Finset.sum_sub_distrib,sub_eq_zero] at e
  simp only [seg,sub_smul,smul_sub,Finset.sum_sub_distrib,e]
variable {f : V → P} {a : ℝ} {m : ℤ}

def mix (k : ℤ) (w : ℝ → ℝ) (x : ℝ) (g : ℤ → P) :=
  ∑ i ∈ seg k, w (x-i) • g i

theorem mix_const {w : ℝ → ℝ} (hs : ∑ i ∈ seg k, w (x-i) = 1) (p : P) :
    mix k w x (fun _ => p) = p := by
  unfold mix
  rw [← Finset.sum_smul,hs,one_smul]

theorem mix_sub (k) (w) (x) (g h : ℤ → P) :
    mix k w x (fun i => g i - h i) = mix k w x g - mix k w x h := by
  simp [mix,smul_sub,Finset.sum_sub_distrib]

theorem mix_comm (k) (w w') (x y) (f : ℤ → ℤ → P) :
    mix k w x (fun i => mix k w' y (f i)) =
    mix k w' y (fun j => mix k w x (fun i => f i j)) := by
  unfold mix
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul,mul_comm]

theorem mixed_pos {w w' : ℝ → ℝ} {g h : ℤ → P}
    (p : ∀ z, 0 ≤ w z) (q : ∀ z, 0 ≤ w' z)
    (s : ∑ i ∈ seg k, w (x-i) = 1) (s' : ∑ j ∈ seg k, w' (y-j) = 1)
    (hpos : ∀ i ∈ seg k, ∀ j ∈ seg k, w (x-i) ≠ 0 → w' (y-j) ≠ 0 → 0 < cr (g i) (h j)) :
    0 < cr (mix k w x g) (mix k w' y h) := by
  have pos {u b : ℤ → ℝ} (pu : ∀ i, 0 ≤ u i) (e : ∑ i ∈ seg k, u i = 1)
      (pb : ∀ i ∈ seg k, u i ≠ 0 → 0 < b i) : 0 < ∑ i ∈ seg k, u i * b i := by
    obtain ⟨i,hi,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
    apply Finset.sum_pos'
    · intro j hj
      by_cases l : u j = 0
      · simp [l]
      exact mul_nonneg (pu _) (pb j hj l).le
    exact ⟨i,hi,mul_pos (lt_of_le_of_ne (pu _) ne.symm) (pb _ hi ne)⟩
  have L (g : ℤ → P) (z : P) : cr (mix k w x g) z = ∑ i ∈ seg k, w (x-i) * cr (g i) z := by
    simp only [mix,cr,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Finset.sum_mul,← Finset.sum_sub_distrib,mul_sub,mul_assoc]
  have R (z : P) : cr z (mix k w' y h) = ∑ j ∈ seg k, w' (y-j) * cr z (h j) := by
    simp only [mix,cr,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_sub_distrib,mul_sub,mul_left_comm]
  rw [L]
  refine pos (fun _ => p _) s (fun i hi ei => ?_)
  rw [R]
  exact pos (fun _ => q _) s' (fun j hj ej => hpos i hi j hj ei ej)
def Ux (f : V → P) (k : ℤ) (t : ℝ) (z : P) (i : ℤ) :=
  mix k (hat t) z.2 (fun j => dx f (i,j))
def Uy (f : V → P) (k : ℤ) (t : ℝ) (z : P) (j : ℤ) :=
  mix k (hat t) z.1 (fun i => dy f (i,j))

def InSq (k : ℤ) (z : P) := Inside k z.1 ∧ Inside k z.2

theorem hat_index {i j : ℤ} (h : hat 0 (x-j) ≠ 0)
    (l : (i:ℝ) ≤ x) (r : x ≤ i+1) : j = i ∨ j = i+1 := by
  have b := abs_lt.mp (hat_supp le_rfl h)
  have e : (i:ℝ)-1 < j ∧ (j:ℝ) < i+2 := ⟨by linarith,by linarith⟩
  norm_cast at e
  omega

theorem corner (hf : Good f) {z : P} (hz : InSq k z) {i j : ℤ}
    (a1 : (i:ℝ) ≤ z.1) (a2 : z.1 ≤ i+1) (b1 : (j:ℝ) ≤ z.2) (b2 : z.2 ≤ j+1) :
    0 < cr (Ux f k 0 z i) (Uy f k 0 z j) := by
  refine mixed_pos (hat_nn le_rfl) (hat_nn le_rfl)
    (hat_sum le_rfl zero_lt_one hz.2) (hat_sum le_rfl zero_lt_one hz.1)
    (fun p _ q _ ep eq => hf (q,p) (i,p) ?_ (q,j) ?_)
  · rcases hat_index eq a1 a2 with rfl|rfl <;> simp [X]
  · rcases hat_index ep b1 b2 with rfl|rfl <;> simp [Y]

theorem mix_lim {α : Type} {l : Filter α} {t x : α → ℝ} {b : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 b)) (g : ℤ → P) (k : ℤ) :
    Tendsto (fun a => mix k (hat (t a)) (x a) g) l (𝓝 (mix k (hat 0) b g)) :=
  tendsto_finsetSum _ fun i _ => (hat_lim ht (hx.sub_const (i:ℝ))).smul tendsto_const_nhds

theorem chooseWidth (hf : Good f) (k : ℤ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ z, InSq k z →
      0 < cr (mix k (bar t) z.1 (Ux f k t z)) (mix k (bar t) z.2 (Uy f k t z)) := by
  let K := Metric.closedBall (0:P) ((k:ℝ)-2)
  have mem (z : P) : z ∈ K ↔ InSq k z := by simp [K,Prod.norm_def,InSq,Inside]
  let R := fun t (z : P) (i j : ℤ) =>
    0 < t → bar t (z.1-i) ≠ 0 → bar t (z.2-j) ≠ 0 → 0 < cr (Ux f k t z i) (Uy f k t z j)
  have ev (i j : ℤ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ K, R t z i j := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z hz
    have p : Continuous (fun w : ℝ × P => w.2.1) := by fun_prop
    have q : Continuous (fun w : ℝ × P => w.2.2) := by fun_prop
    have bare {u : ℝ × P → ℝ} (c : Continuous u) (n : ℤ)
        (h : ¬ ((n:ℝ) ≤ u (0,z) ∧ u (0,z) ≤ n+1)) :
        ∀ᶠ w : ℝ × P in 𝓝 (0,z), 0 < w.1 → bar w.1 (u w-n) = 0 := by
      by_cases hn : u (0,z) < n
      · filter_upwards [((c.add continuous_fst).continuousAt (x := ((0:ℝ),z))).eventually
          (gt_mem_nhds (show u (0,z) + 0 < n by simpa))] with w e lt
        change u w + w.1 < n at e
        by_contra ne
        linarith [(bar_supp lt ne).1]
      have hr : (n:ℝ)+1 < u (0,z) := by push Not at h; exact h (le_of_not_gt hn)
      filter_upwards [((c.sub continuous_fst).continuousAt (x := ((0:ℝ),z))).eventually
        (lt_mem_nhds (show (n:ℝ)+1 < u (0,z) - 0 by simpa))] with w e lt
      change (n:ℝ)+1 < u w - w.1 at e
      by_contra ne
      linarith [(bar_supp lt ne).2]
    by_cases hi : (i:ℝ) ≤ z.1 ∧ z.1 ≤ i+1
    · by_cases hj : (j:ℝ) ≤ z.2 ∧ z.2 ≤ j+1
      · have ht : Tendsto (fun w : ℝ × P => w.1) (𝓝 (0,z)) (𝓝 0) := continuous_fst.tendsto _
        have u : Tendsto (fun w : ℝ × P => Ux f k w.1 w.2 i) (𝓝 (0,z))
            (𝓝 (Ux f k 0 z i)) := mix_lim ht (q.tendsto _) _ _
        have v : Tendsto (fun w : ℝ × P => Uy f k w.1 w.2 j) (𝓝 (0,z))
            (𝓝 (Uy f k 0 z j)) := mix_lim ht (p.tendsto _) _ _
        have l := (((continuous_fst.tendsto _).comp u).mul ((continuous_snd.tendsto _).comp v)).sub
          (((continuous_snd.tendsto _).comp u).mul ((continuous_fst.tendsto _).comp v))
        filter_upwards [l.eventually (lt_mem_nhds (corner hf ((mem _).mp hz) hi.1 hi.2 hj.1 hj.2))]
          with w h using fun _ _ _ => h
      filter_upwards [bare q j hj] with w e using fun lt _ ne => (ne (e lt)).elim
    filter_upwards [bare p i hi] with w e using fun lt ne => (ne (e lt)).elim
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ seg k, ∀ j ∈ seg k, ∀ z ∈ K, R t z i j := by
    simp only [eventually_all_finset]; exact fun i _ j _ => ev i j
  obtain ⟨t,lt,gt,h⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).and all).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,lt,gt,fun z hz => mixed_pos (bar_nn lt) (bar_nn lt)
    (bar_sum lt gt hz.1) (bar_sum lt gt hz.2) (fun i hi j hj => h i hi j hj z ((mem _).mpr hz) lt)⟩

def blend (k : ℤ) (t : ℝ) (f : V → P) (z : P) :=
  mix k (hat t) z.1 (fun i => mix k (hat t) z.2 fun j => f (i,j))

def smooth (k : ℤ) (t a : ℝ) (f : V → P) (z : P) :=
  a • z + blend k t (f - pt a) z

theorem smooth_sm (ht : 0 < t) (k : ℤ) (a : ℝ) (f : V → P) :
    ContDiff ℝ ∞ (smooth k t a f) := by
  have h := hat_sm ht
  unfold smooth blend mix
  fun_prop

theorem mix_der (ht : 0 < t) (h : t < 1) (hx : Inside k x) (g : ℤ → P) :
    HasDerivAt (fun u => mix k (hat t) u g)
      (mix k (bar t) x (fun i => g (i+1)-g i)) x := by
  unfold mix
  rw [← byParts g ht h hx]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have e := (hat_der ht (x-i)).comp x ((hasDerivAt_id' x).sub_const (i:ℝ))
  rw [mul_one] at e
  exact e.smul_const _

theorem blend_der (ht : 0 < t) (h : t < 1) {z : P} (hz : InSq k z) (f : V → P) :
    HasDerivAt (fun x => blend k t f (x,z.2)) (mix k (bar t) z.1 (Ux f k t z)) z.1 ∧
    HasDerivAt (fun y => blend k t f (z.1,y)) (mix k (bar t) z.2 (Uy f k t z)) z.2 := by
  constructor
  · have l := mix_der ht h hz.1 (fun i => mix k (hat t) z.2 fun j => f (i,j))
    simp only [← mix_sub] at l
    unfold Ux; simpa [blend,dx,X] using l
  have l := mix_der ht h hz.2 (fun j => mix k (hat t) z.1 fun i => f (i,j))
  simp only [← mix_sub] at l
  unfold blend
  simp_rw [mix_comm k (hat t) (hat t) z.1]
  unfold Uy; simpa [dy,Y] using l

theorem smooth_der (ht : 0 < t) (h : t < 1) {z : P} (hz : InSq k z) (a : ℝ) (f : V → P) :
    fderiv ℝ (smooth k t a f) z (1,0) = mix k (bar t) z.1 (Ux f k t z) ∧
    fderiv ℝ (smooth k t a f) z (0,1) = mix k (bar t) z.2 (Uy f k t z) := by
  have dx0 (v : V) : dx (f-pt a) v = dx f v - (a,0) := by
    ext <;> simp [dx,pt,X]; ring
  have dy0 (v : V) : dy (f-pt a) v = dy f v - (0,a) := by
    ext <;> simp [dy,pt,Y]; ring
  obtain ⟨d1,d2⟩ := blend_der ht h hz (f-pt a)
  unfold Ux at d1
  unfold Uy at d2
  simp only [dx0,mix_sub,mix_const (hat_sum ht.le h hz.2),mix_const (bar_sum ht h hz.1)] at d1
  simp only [dy0,mix_sub,mix_const (hat_sum ht.le h hz.1),mix_const (bar_sum ht h hz.2)] at d2
  have h1 : HasDerivAt (fun x : ℝ => ((x,z.2):P)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun y : ℝ => ((z.1,y):P)) (0,1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have D := ((smooth_sm ht k a f).differentiable (by decide) z).hasFDerivAt
  unfold Ux Uy
  constructor
  · have e := (D.comp_hasDerivAt z.1 h1).unique ((h1.const_smul a).add d1)
    rw [e,show a • ((1,0):P) = (a,0) by ext <;> simp,add_sub_cancel]
  have e := (D.comp_hasDerivAt z.2 h2).unique ((h2.const_smul a).add d2)
  rw [e,show a • ((0,1):P) = (0,a) by ext <;> simp,add_sub_cancel]
section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem globalInv (F : B → B) (sm : ContDiff ℝ ∞ F)
    (reg : ∀ x y, fderiv ℝ F x y = 0 → y = 0)
    (prop : ∀ ε : ℝ, ∃ r : ℝ, ∀ x, r < ‖x‖ → ε < ‖F x‖)
    (one : ∃ x, ∀ y, F y = F x → y = x) :
    ∃ H : B ≃ₜ B, (H : B → B) = F ∧ ContDiff ℝ ∞ (H.symm : B → B) := by
  have aux (x : B) : ∃ D : B ≃L[ℝ] B, HasFDerivAt F (D : B →L[ℝ] B) x := by
    let L := (fderiv ℝ F x).toLinearMap
    have hi : Function.Injective L := by
      intro y z e
      exact sub_eq_zero.mp (reg x _ (by rw [map_sub]; exact sub_eq_zero.mpr e))
    have b : Function.Bijective L := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    exact ⟨(LinearEquiv.ofBijective L b).toContinuousLinearEquiv,
      (sm.differentiable (by decide) x).hasFDerivAt⟩
  choose D hD using aux
  have l : IsLocalHomeomorph F := fun x =>
    ⟨sm.contDiffAt.toOpenPartialHomeomorph F (hD x) (by decide),
      sm.contDiffAt.mem_toOpenPartialHomeomorph_source (hD x) (by decide),rfl⟩
  have cl : IsClosedMap F := (isProperMap_iff_tendsto_cocompact.mpr
    ⟨sm.continuous,tendsto_cocompact_cocompact_of_norm prop⟩).isClosedMap
  let S := {x | ∀ y, F y = F x → y = x}
  have opS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U,o,i,j⟩ := l.isLocallyInjective x
    have b : F x ∈ (F '' Uᶜ)ᶜ := by
      rintro ⟨y,hy,e⟩
      exact hy ((hx y e).symm ▸ i)
    filter_upwards [o.mem_nhds i,sm.continuous.continuousAt
      ((cl _ o.isClosed_compl).isOpen_compl.mem_nhds b)] with u hu ho
    exact fun v e => j (by by_contra h; exact ho ⟨v,h,e⟩) hu e
  have cs : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    change ¬∀ y, F y = F x → y = x at hx
    push Not at hx
    obtain ⟨y,he,ne⟩ := hx
    obtain ⟨U,W,o,p,i,j,d⟩ := t2_separation ne
    have b : F x ∈ F '' U := ⟨_,i,he⟩
    filter_upwards [p.mem_nhds j,sm.continuous.continuousAt
      ((l.isOpenMap U o).mem_nhds b)] with u hu ho
    obtain ⟨w,hw,eq⟩ := ho
    exact fun k => (Set.disjoint_left.mp d hw) ((k w eq).symm ▸ hu)
  have inj : Function.Injective F := by
    have e := IsClopen.eq_univ (show IsClopen S from ⟨cs,opS⟩) one
    intro x y h
    exact (show y ∈ S by rw [e]; trivial) x h
  have surj : Function.Surjective F := by
    have e : IsClopen (F '' Set.univ) := ⟨cl _ isClosed_univ,l.isOpenMap _ isOpen_univ⟩
    exact Set.range_eq_univ.mp (by simpa using e.eq_univ (Set.univ_nonempty.image F))
  let H := l.toHomeomorphOfBijective ⟨inj,surj⟩
  exact ⟨H,rfl,H.contDiff_symm (f₀' := D) hD sm⟩
end

theorem cr_inj (L : P →L[ℝ] P) (h : 0 < cr (L (1,0)) (L (0,1))) (y : P) (e : L y = 0) :
    y = 0 := by
  have k : y.1 • L (1,0) + y.2 • L (0,1) = 0 := by
    rw [← map_smul,← map_smul,← map_add,show y.1 • ((1,0):P) + y.2 • ((0,1):P) = y by ext <;> simp,e]
  have u := congrArg Prod.fst k
  have v := congrArg Prod.snd k
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at u v
  ext
  · apply (mul_eq_zero.mp (show y.1 * cr (L (1,0)) (L (0,1)) = 0 from ?_)).resolve_right h.ne'
    unfold cr
    linear_combination (L (0,1)).2*u - (L (0,1)).1*v
  apply (mul_eq_zero.mp (show y.2 * cr (L (1,0)) (L (0,1)) = 0 from ?_)).resolve_right h.ne'
  unfold cr
  linear_combination (L (1,0)).1*v - (L (1,0)).2*u

theorem smooth_out (ht : 0 < t) (h : t < 1) (std : Std f a m)
    {z : P} (hz : (m:ℝ)+2 ≤ ‖z‖) (k : ℤ) :
    smooth k t a f z = a • z := by
  simp only [smooth,blend,mix,add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  by_cases ei : hat t (z.1-i) = 0
  · rw [ei,zero_smul]
  rw [Finset.sum_eq_zero,smul_zero]
  intro j _
  by_cases ej : hat t (z.2-j) = 0
  · rw [ej,zero_smul]
  have o : (i,j) ∉ Box m := by
    intro b
    simp [Box] at b
    have c : -(m:ℝ) < i ∧ (i:ℝ) < m ∧ -(m:ℝ) < j ∧ (j:ℝ) < m := by exact_mod_cast b
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,le_max_iff] at hz
    have ex := abs_lt.mp (hat_supp ht.le ei)
    have ey := abs_lt.mp (hat_supp ht.le ej)
    rcases hz with l|l <;> rw [le_abs] at l <;> rcases l with l|l <;> linarith
  simp [std _ o]

theorem mix_ball (ht : 0 < t) (h : t < 1) (hx : Inside k x) (g : ℤ → P) (p : P) {e : ℝ}
    (hg : ∀ i : ℤ, |x-i| < 2 → dist (g i) p ≤ e) : dist (mix k (hat t) x g) p ≤ e := by
  have hs := hat_sum ht.le h hx
  calc
    _ = ‖∑ i ∈ seg k, hat t (x-i) • (g i-p)‖ := by
      change dist _ _ = ‖mix k (hat t) x (fun i => g i - p)‖
      rw [dist_eq_norm,
        mix_sub,mix_const hs]
    _ ≤ ∑ i ∈ seg k, ‖hat t (x-i) • (g i-p)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ seg k, hat t (x-i) * e := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases z : hat t (x-i) = 0
      · simp [z]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hat_nn ht.le _),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hg _ (by linarith [hat_supp ht.le z])) (hat_nn ht.le _)
    _ = e := by rw [← Finset.sum_mul,hs,one_mul]

theorem sq {z : P} : InSq (m+4) z ↔ ‖z‖ ≤ (m:ℝ)+2 := by
  simp [InSq,Inside,Prod.norm_def,show (m:ℝ)+4-2 = m+2 by ring]

theorem Mesh.err (M : Mesh H a d m) (ht : 0 < t) (h : t < 1)
    (std : Std f a m) (close : ∀ v, dist (G H a v) (f v) < 194*d) (z : P) :
    dist (smooth (m+4) t a f z) (H (a • z)) ≤ 200*d := by
  have ha := M.ha
  have ad := M.ad
  by_cases i : InSq (m+4) z
  · rw [smooth,add_comm,← dist_sub_right _ _ (a • z),add_sub_cancel_right]
    apply mix_ball ht h i.1
    intro u hu
    apply mix_ball ht h i.2
    intro v hv
    have e : dist (pt a (u,v)) (a • z) ≤ 2*a := by
      simp only [pt,Prod.dist_eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Real.dist_eq,
        ← mul_sub,abs_mul,abs_of_pos ha,max_le_iff]
      rw [abs_sub_comm,abs_sub_comm (v:ℝ)]
      constructor <;> nlinarith
    have e' : dist (G H a (u,v)) (H (a • z)) < d/8 := M.fine _ _ e
    simp only [Pi.sub_apply]
    rw [sub_eq_add_neg,sub_eq_add_neg]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_neg_neg]
    exact (by linarith [close (u,v),
      dist_triangle_left (f (u,v)) (H (a • z)) (G H a (u,v))])
  have b := le_of_not_ge (mt sq.mpr i)
  rw [smooth_out ht h std b, M.fix,dist_self]
  · linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  nlinarith [M.size]

theorem Mesh.approx (M : Mesh H a d m) (hd : d < 1/8) (hd' : ∃ n : ℤ, d = a*n) :
    ∃ F : P ≃ₜ P, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ x, 3/4 ≤ ‖x‖ → F x = x) ∧ ∀ x, dist (F x) (H x) ≤ 200*d := by
  obtain ⟨f,hf,good,near⟩ := M.solve hd hd'
  obtain ⟨t,ht,h,p⟩ := chooseWidth good (m+4)
  let F := smooth (m+4) t a f
  have sm : ContDiff ℝ ∞ F := smooth_sm ht _ _ _
  have ha := M.ha
  have out (z : P) (hz : (m:ℝ)+2 ≤ ‖z‖) : F z = a • z := smooth_out ht h hf hz _
  have reg (z w : P) (e : fderiv ℝ F z w = 0) : w = 0 := by
    by_cases i : InSq (m+4) z
    · refine cr_inj _ ?_ w e
      obtain ⟨e1,e2⟩ := smooth_der ht h i a f
      unfold F; rw [e1,e2]; exact p _ i
    have hl := lt_of_not_ge (mt sq.mpr i)
    have hloc : F =ᶠ[𝓝 z] fun x => a • x := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hl)] with x hx
      exact out x (le_of_lt hx)
    have D := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).congr_of_eventuallyEq hloc
    rw [D.fderiv] at e
    exact (smul_eq_zero.mp (show a • w = 0 from e)).resolve_left ha.ne'
  have prop (b : ℝ) : ∃ r : ℝ, ∀ x, r < ‖x‖ → b < ‖F x‖ := by
    refine ⟨max ((m:ℝ)+2) (b/a),fun x hx => ?_⟩
    obtain ⟨i,j⟩ := max_lt_iff.mp hx
    rw [out _ i.le,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_comm]
    exact (div_lt_iff₀ ha).mp j
  obtain ⟨u,hu⟩ := ((isCompact_closedBall (0:P) ((m:ℝ)+2)).image sm.continuous).isBounded.exists_norm_le
  obtain ⟨b,hb⟩ := prop u
  let z : P := (max b ((m:ℝ)+2)+1,0)
  have nz : max b ((m:ℝ)+2) < ‖z‖ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_abs_self _) (le_max_left _ _))
  have one (w) (ew : F w = F z) : w = z := by
    obtain ⟨bz,mz⟩ := max_lt_iff.mp nz
    have l : (m:ℝ)+2 ≤ ‖w‖ := by
      by_contra! e
      exact (hb z bz).not_ge (hu _ ⟨w,by simpa using e.le,ew⟩)
    rw [out _ l,out _ mz.le] at ew
    exact (smul_right_injective _ ha.ne') ew
  obtain ⟨J,eq,si⟩ := globalInv F sm reg prop ⟨z,one⟩
  let s : P ≃ₜ P := Homeomorph.smulOfNeZero a ha.ne'
  refine ⟨s.symm.trans J,?_,?_,?_,?_⟩
  · have sm' : ContDiff ℝ ∞ J := eq.symm ▸ sm
    exact sm'.comp (show ContDiff ℝ ∞ (fun x : P => a⁻¹ • x) from contDiff_id.const_smul _)
  · exact si.const_smul a
  · intro x hx
    change J (a⁻¹ • x) = x
    rw [eq,out,smul_inv_smul₀ ha.ne']
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ha,inv_mul_eq_div,le_div_iff₀ ha]
    nlinarith [M.small,M.size]
  intro x
  have e := M.err ht h hf near (a⁻¹ • x)
  rw [smul_inv_smul₀ ha.ne'] at e
  change dist (J (a⁻¹ • x)) _ ≤ _
  rwa [eq]

theorem divide (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ a : ℝ, 0 < a ∧ a < y ∧ ∃ n : ℤ, x = a*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x/y)
  have hn' : (0:ℝ) < n := (div_pos hx hy).trans hn
  exact ⟨x/n,div_pos hx hn',(div_lt_iff₀ hn').mpr
    (by linarith [(div_lt_iff₀ hy).mp hn]),n,by push_cast; rw [div_mul_cancel₀ _ hn'.ne']⟩

theorem plane (H : P ≃ₜ P) (h : ∀ z, 1/4 ≤ ‖z‖ → H z = z) (e : ℝ) (he : 0 < e) :
    ∃ F : P ≃ₜ P, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ x, 3/4 ≤ ‖x‖ → F x = x) ∧ ∀ x, dist (F x) (H x) < e := by
  obtain ⟨d,dp,hd,k,hk⟩ := divide (1/2) (min (1/8) (e/200)) (by norm_num) (by positivity)
  obtain ⟨hd,ed⟩ := lt_min_iff.mp hd
  obtain ⟨δ,ds,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:P) 2).uniformContinuousOn_of_continuous H.continuous.continuousOn)
    (d/8) (by positivity)
  obtain ⟨a,ha,ad,n,hn⟩ := divide d (min (d/32) (δ/2)) dp (by positivity)
  obtain ⟨ad,da⟩ := lt_min_iff.mp ad
  have M : Mesh H a d (n*k) := by
    refine ⟨ha,by linarith,by linarith,?_,h,?_⟩
    · rw [Int.cast_mul,← mul_assoc,← hn,hk.symm]
    intro x y l
    have r := dist_triangle x y 0
    have s := dist_triangle y x 0
    rw [dist_comm y x] at s
    simp only [dist_zero_right] at r s
    by_cases i : ‖x‖ ≤ 1
    · exact hu x (by simp; linarith) y (by simp; linarith) (by linarith)
    rw [h x (by linarith),h y (by linarith)]
    linarith
  obtain ⟨F,sm,si,hf,c⟩ := M.approx hd ⟨n,hn⟩
  exact ⟨F,sm,si,hf,fun x => (c x).trans_lt (by linarith)⟩

end Net
open scoped ContDiff
open OMA.S_mo_171633 Filter Topology
namespace DiskApprox

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev D := Disk 2

/-- 在闭圆盘外恒等的平面微分同胚。使用全平面上的光滑性来处理缩放后的接缝。 -/
structure A where
  h : E ≃ₜ E
  sm : ContDiff ℝ ∞ h
  si : ContDiff ℝ ∞ h.symm
  fix : ∀ x, 1 ≤ ‖x‖ → h x = x

def A.inv (a : A) : A :=
  ⟨a.h.symm, a.si, a.sm, fun x hx => a.h.symm_apply_eq.mpr (a.fix x hx).symm⟩

def A.thenA (a b : A) : A where
  h := a.h.trans b.h
  sm := b.sm.comp a.sm
  si := a.si.comp b.si
  fix x hx := by change b.h (a.h x) = x; rw [a.fix x hx, b.fix x hx]

theorem A.maps (a : A) (x : E) : ‖x‖ ≤ 1 → ‖a.h x‖ ≤ 1 := by
  intro hx
  by_contra! he
  have h : a.h x = x := a.h.injective (a.fix _ he.le)
  exact he.not_ge (h.symm ▸ hx : ‖a.h x‖ ≤ 1)

theorem A.bound (a : A) (x : E) : dist (a.h x) x ≤ 2 := by
  rcases le_total 1 ‖x‖ with h | h
  · rw [a.fix _ h, dist_self]; norm_num
  · linarith [dist_le_norm_add_norm (a.h x) x, a.maps x h]

def A.disk (a : A) : D ≃ₜ D :=
  a.h.subtype (p := fun x => x ∈ Metric.closedBall (0 : E) 1)
    (q := fun x => x ∈ Metric.closedBall (0 : E) 1) fun x => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact ⟨a.maps x, fun h => by simpa [A.inv] using a.inv.maps (a.h x) h⟩

theorem A.disk_ok (a : A) :
    FixesBoundary a.disk ∧ SmoothOnDisk a.disk ∧ SmoothOnDisk a.disk.symm :=
  ⟨fun x hx => Subtype.ext (a.fix x hx.ge),
   ⟨a.h, a.sm.contDiffOn, fun _ => rfl⟩,
   ⟨a.h.symm, a.si.contDiffOn, fun _ => rfl⟩⟩

def A.scale (a : A) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : A :=
  if hz : t = 0 then ⟨Homeomorph.refl E, contDiff_id, contDiff_id, fun _ _ => rfl⟩
  else
    let s : E ≃ₜ E := Homeomorph.smulOfNeZero t hz
    { h := (s.symm.trans a.h).trans s
      sm := (ContDiff.const_smul t (a.sm.comp (ContDiff.const_smul t⁻¹ contDiff_id)) :
        ContDiff ℝ ∞ fun x : E => t • a.h (t⁻¹ • x))
      si := (ContDiff.const_smul t (a.si.comp (ContDiff.const_smul t⁻¹ contDiff_id)) :
        ContDiff ℝ ∞ fun x : E => t • a.h.symm (t⁻¹ • x))
      fix := fun x hx => by
        change t • a.h (t⁻¹ • x) = x
        rw [a.fix, smul_inv_smul₀ hz]
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg ht.1,
          inv_mul_eq_div, le_div_iff₀ (lt_of_le_of_ne ht.1 (Ne.symm hz)), one_mul]
        exact ht.2.trans hx }

theorem A.scale_dist (a : A) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    dist (a.scale t ht |>.h x) x = t * dist (a.h (t⁻¹ • x)) (t⁻¹ • x) := by
  by_cases h : t = 0
  · subst t; simp [A.scale]
  simp only [A.scale, dif_neg h]
  change dist (t • a.h (t⁻¹ • x)) x = _
  conv => lhs; rhs; rw [← smul_inv_smul₀ h x]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht.1]

variable {P : Type} [TopologicalSpace P]

structure Fam (P : Type) [TopologicalSpace P] where
  a : P → A
  cf : Continuous (fun z : P × E => (a z.1).h z.2)
  ci : Continuous (fun z : P × E => (a z.1).h.symm z.2)

def Fam.inv (f : Fam P) : Fam P := ⟨fun p => (f.a p).inv, f.ci, f.cf⟩
def Fam.comp (g f : Fam P) : Fam P :=
  ⟨fun p => (f.a p).thenA (g.a p),
    g.cf.comp (continuous_fst.prodMk f.cf), f.ci.comp (continuous_fst.prodMk g.ci)⟩

theorem Fam.cscale (f : Fam P) (t : P → ℝ) (ct : Continuous t)
    (ht : ∀ p, t p ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun z : P × E => ((f.a z.1).scale (t z.1) (ht z.1)).h z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have c : Continuous (fun w : P × E => t w.1) := ct.comp continuous_fst
  by_cases hz : t z.1 = 0
  · unfold ContinuousAt
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz' : ((f.a z.1).scale (t z.1) (ht z.1)).h z.2 = z.2 := by
      simp [A.scale, hz]
    simp only [hz']
    refine squeeze_zero (fun w => dist_nonneg)
      (g := fun w : P × E => t w.1 * 2 + dist w.2 z.2) (fun w => ?_) ?_
    · apply (dist_triangle _ w.2 _).trans
      rw [A.scale_dist]
      exact add_le_add (mul_le_mul_of_nonneg_left ((f.a w.1).bound _) (ht w.1).1) le_rfl
    · have h : Continuous (fun w : P × E => t w.1 * 2 + dist w.2 z.2) :=
        (c.mul continuous_const).add (continuous_snd.dist continuous_const)
      simpa [hz] using (h.tendsto z)
  · have c' : ContinuousAt (fun w : P × E =>
        t w.1 • (f.a w.1).h ((t w.1)⁻¹ • w.2)) z :=
      c.continuousAt.smul (f.cf.continuousAt.comp (f := fun w : P × E =>
        (w.1, (t w.1)⁻¹ • w.2)) (continuousAt_fst.prodMk
          ((c.continuousAt.inv₀ hz).smul continuousAt_snd)))
    apply c'.congr
    filter_upwards [c.continuousAt.eventually_ne hz] with w hw
    rw [A.scale, dif_neg hw]
    rfl

def Fam.scale (f : Fam P) (t : P → ℝ) (ct : Continuous t)
    (ht : ∀ p, t p ∈ Set.Icc (0 : ℝ) 1) : Fam P where
  a p := (f.a p).scale (t p) (ht p)
  cf := f.cscale t ct ht
  ci := by
    convert f.inv.cscale t ct ht using 1
    funext w
    by_cases h : t w.1 = 0 <;> simp only [A.scale, h, ↓reduceDIte] <;> rfl

def Fam.join (f g : Fam P) (t : P → ℝ) (ct : Continuous t)
    (ht : ∀ p, t p ∈ Set.Icc (0 : ℝ) 1) : Fam P :=
  ((g.comp f.inv).scale t ct ht).comp f

def Near (a : A) (u : D → D) (e : ℝ) : Prop :=
  ∀ x : D, dist (a.h x) (u x : E) < e

/-- 对相对映射作 Alexander 收缩，再复合回去。两端误差小于 e 时，中间误差小于 3e。 -/
theorem Fam.interpolate (f g : Fam P) (u : P → D → D) (t : P → ℝ) (ct : Continuous t)
    (ht : ∀ p, t p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fam P, ∀ p,
      (t p = 0 → ∀ x, (k.a p).h x = (f.a p).h x) ∧
      (t p = 1 → ∀ x, (k.a p).h x = (g.a p).h x) ∧
      ∀ e, 0 < e → Near (f.a p) (u p) e → Near (g.a p) (u p) e →
        Near (k.a p) (u p) (3 * e) := by
  refine ⟨f.join g t ct ht, fun p => ?_⟩
  let a := f.a p
  let b := g.a p
  let r := a.inv.thenA b
  have he (x : E) : ((f.join g t ct ht).a p).h x =
      (r.scale (t p) (ht p)).h (a.h x) := rfl
  refine ⟨fun h x => ?_, fun h x => ?_, fun e ep hf hg x => ?_⟩
  · rw [he]; simp [A.scale, h, a]
  · rw [he]; simp [A.scale, h, r, A.thenA, A.inv, a, b]
  · have hb (y : E) : dist (r.h y) y ≤ 2 * e := by
      rcases le_total 1 ‖y‖ with hy|hy
      · rw [r.fix y hy, dist_self]; positivity
      let z : D := ⟨a.h.symm y, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact a.inv.maps y hy⟩
      have H : dist (b.h z) (a.h z) ≤ 2 * e := by
        linarith [dist_triangle_right (b.h z) (a.h z) (u p z : E),
          show dist (a.h z) (u p z : E) < e from hf z,
          show dist (b.h z) (u p z : E) < e from hg z]
      change dist (b.h (a.h.symm y)) (a.h (a.h.symm y)) ≤ _ at H
      rw [Homeomorph.apply_symm_apply] at H
      exact H
    rw [he]
    apply lt_of_le_of_lt (dist_triangle _ (a.h x) _)
    rw [A.scale_dist]
    have H := mul_le_mul_of_nonneg_left (hb ((t p)⁻¹ • a.h x)) (ht p).1
    linarith [mul_le_mul_of_nonneg_right (ht p).2 (show 0 ≤ 2 * e by positivity),
      show dist (a.h x) (u p x : E) < e from hf x]

def OnSet (u : P → D → D) (s : Set P) (e : ℝ) :=
  ∃ f : Fam P, ∀ p ∈ s, Near (f.a p) (u p) e

/-- 沿单个坐标拼接。保留最右侧条带上的原误差界，使误差因子与条带数无关。 -/
theorem slabs (u : P → D → D) (s : Set P) {e d : ℝ} (ep : 0 < e) (dp : 0 < d)
    (c : P → ℝ) (hc : Continuous c) (bd : ∀ p, |c p| ≤ 1)
    (localH : ∀ a : ℝ, OnSet u {p | p ∈ s ∧ a - d ≤ c p ∧ c p ≤ a + d} e) :
    OnSet u s (3 * e) := by
  have step (n : ℕ) : ∃ f : Fam P, ∀ p ∈ s, c p ≤ n * d - 1 →
      Near (f.a p) (u p) (3 * e) ∧ (n * d - 1 - d ≤ c p → Near (f.a p) (u p) e) := by
    induction n with
    | zero =>
      obtain ⟨f, hf⟩ := localH (-1)
      refine ⟨f, fun p hp h => ?_⟩
      rw [Nat.cast_zero] at h
      have h' := hf p ⟨hp, by linarith [(abs_le.mp (bd p)).1], by linarith⟩
      exact ⟨fun x => (h' x).trans (by linarith), fun _ => h'⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      let a : ℝ := n * d - 1
      obtain ⟨g, hg⟩ := localH a
      let t := fun p => min 1 (max 0 ((c p - (a - d)) / d))
      have ct : Continuous t := by unfold t; fun_prop
      have ht (p) : t p ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      obtain ⟨k, hk⟩ := f.interpolate g u t ct ht
      refine ⟨k, fun p hp h => ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
      by_cases ha : a ≤ c p
      · have h1 : t p = 1 := min_eq_left (le_max_of_le_right
          ((le_div_iff₀ dp).mpr (by linarith)))
        have h' : Near (k.a p) (u p) e := by
          intro x
          rw [(hk p).2.1 h1]
          exact hg p ⟨hp, by linarith, by unfold a; linarith⟩ x
        exact ⟨fun x => (h' x).trans (by linarith), fun _ => h'⟩
      have hl := hf p hp (le_of_not_ge ha)
      refine ⟨?_, fun h' => False.elim (ha (by unfold a; linarith))⟩
      rcases le_total (c p) (a - d) with hb|hb
      · have h0 : t p = 0 := by
          unfold t
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) dp.le),
            min_eq_right zero_le_one]
        intro x
        rw [(hk p).1 h0]
        exact hl.1 x
      exact (hk p).2.2 e ep (hl.2 hb) (hg p ⟨hp, hb, by linarith⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / d)
  obtain ⟨f, hf⟩ := step n
  exact ⟨f, fun p hp => (hf p hp (by linarith [(div_lt_iff₀ dp).mp hn,
    (abs_le.mp (bd p)).2])).1⟩

def PlanarDensity : Prop :=
  ∀ (h : D ≃ₜ D), FixesBoundary h → ∀ e : ℝ, 0 < e → ∃ a : A, Near a h e

def constFam (P : Type) [TopologicalSpace P] (a : A) : Fam P :=
  ⟨fun _ => a, a.h.continuous.comp continuous_snd, a.h.symm.continuous.comp continuous_snd⟩

theorem reduction (density : PlanarDensity) : type_of% @OMA.S_mo_171633.main := by
  intro n f cf bf ε ep
  let u : Disk n → D → D := fun p => f p
  let e := ε / 3 ^ n
  have he : 0 < e := by unfold e; positivity
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨δ, hd, H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) (e / 2) (half_pos he)
  obtain ⟨r, hr, R⟩ := Metric.uniformContinuous_iff.mp
    (PiLp.uniformContinuous_toLp 2 (fun _ : Fin n => ℝ)) δ hd
  let c := fun (i : Fin n) (p : Disk n) => p.val i
  have hc (i) : Continuous (c i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val
  have bd (i) (p : Disk n) : |c i p| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le p.val i).trans (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.property)
  have aux (I : Finset (Fin n)) (s : Set (Disk n))
      (hs : ∀ i, i ∉ I → ∀ p ∈ s, ∀ q ∈ s, |c i p - c i q| < r) :
      OnSet u s (3 ^ I.card * e) := by
    induction I using Finset.induction_on generalizing s with
    | empty =>
      rw [Finset.card_empty, pow_zero, one_mul]
      by_cases h : s.Nonempty
      · obtain ⟨p, hp⟩ := h
        obtain ⟨a, ha⟩ := density (f p) (bf p) _ (half_pos he)
        refine ⟨constFam _ a, fun q hq x => ?_⟩
        have hq' : dist p q < δ := by
          apply R (a := p.val.ofLp) (b := q.val.ofLp)
          exact (dist_pi_lt_iff hr).mpr fun i => by
            rw [Real.dist_eq]; exact hs i (by simp) p hp q hq
        have H' : dist (u p x : E) (u q x : E) < e / 2 :=
          H (a := (p,x)) (b := (q,x)) (by
            rw [Prod.dist_eq]
            exact max_lt hq' (by simpa using hd))
        apply lt_of_le_of_lt (dist_triangle _ (u p x : E) _)
        exact (add_lt_add (ha x) H').trans_eq (add_halves e)
      exact ⟨constFam _ ⟨Homeomorph.refl E, contDiff_id, contDiff_id, fun _ _ => rfl⟩,
        fun p hp => (h ⟨p,hp⟩).elim⟩
    | @insert i I hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      refine slabs u s (by positivity) (show 0 < r / 3 by positivity) (c i) (hc i) (bd i)
        (fun a => ih _ ?_)
      rintro j hj p ⟨hp, hpl, hpr⟩ q ⟨hq, hql, hqr⟩
      by_cases hji : j = i
      · subst j; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hs j (by simp [hji, hj]) p hp q hq
  have goal := aux Finset.univ Set.univ (by simp)
  rw [Finset.card_univ, Fintype.card_fin, show 3 ^ n * e = ε by
    unfold e; field_simp] at goal
  obtain ⟨g, hg⟩ := goal
  refine ⟨fun p => (g.a p).disk, ?_, fun p => (g.a p).disk_ok, fun p => hg p trivial⟩
  have hv : Continuous (fun z : Disk n × D => (z.1, z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (g.cf.comp hv).subtype_mk (fun z => ((g.a z.1).disk z.2).property)


open Classical in
def extD (h : D ≃ₜ D) (x : E) : E :=
  if hx : x ∈ Metric.closedBall (0 : E) 1 then h ⟨x,hx⟩ else x

theorem extD_val (h : D ≃ₜ D) (x : D) : extD h x = (h x : E) := by
  simp [extD, x.property]

theorem extD_fix (h : D ≃ₜ D) (hb : FixesBoundary h) (x : E) (hx : 1 ≤ ‖x‖) :
    extD h x = x := by
  unfold extD
  split
  next hy =>
    have hy' : ‖x‖ ≤ 1 := by simpa using hy
    exact congrArg Subtype.val (hb ⟨x,hy⟩ (le_antisymm hy' hx))
  next => rfl

theorem extD_cont (h : D ≃ₜ D) (hb : FixesBoundary h) : Continuous (extD h) := by
  have h1 : ContinuousOn (extD h) (Metric.closedBall (0 : E) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp h.continuous).congr fun x => (extD_val h x).symm
  have h2 : ContinuousOn (extD h) {x | 1 ≤ ‖x‖} :=
    continuousOn_id.congr fun x hx => extD_fix h hb x hx
  apply continuousOn_univ.mp
  apply (h1.union_of_isClosed h2 Metric.isClosed_closedBall
    (isClosed_le continuous_const continuous_norm)).mono
  intro x _
  simpa using le_total ‖x‖ 1

theorem extD_left (h : D ≃ₜ D) : Function.LeftInverse (extD h.symm) (extD h) := by
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · let z : D := ⟨x,hx⟩
    change extD h.symm (extD h z) = z.val
    rw [extD_val, extD_val, Homeomorph.symm_apply_apply]
  simp [extD, hx]

/-- 无参数情形。输入在圆盘边界的一个邻域上恒等。 -/
def interiorDensity : Prop :=
  ∀ (H : E ≃ₜ E) (t : ℝ), 0 < t → t < 1 → (∀ x, t ≤ ‖x‖ → H x = x) →
    ∀ e : ℝ, 0 < e → ∃ a : A, ∀ x : D, dist (a.h x) (H x) < e

theorem planar (hd : interiorDensity) : PlanarDensity := by
  intro h hb e he
  let H : E ≃ₜ E :=
    { toFun := extD h
      invFun := extD h.symm
      left_inv := extD_left h
      right_inv := extD_left h.symm
      continuous_toFun := extD_cont h hb
      continuous_invFun := extD_cont h.symm fun x hx =>
        h.symm_apply_eq.mpr (hb x hx).symm }
  let J := Set.Icc (1/2 : ℝ) 1
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := fun z : J × D => z.1.val • H (z.1.val⁻¹ • z.2.val)
  have cf : Continuous F := by
    have c : Continuous (fun z : J × D => z.1.val) := continuous_subtype_val.comp continuous_fst
    have nz (z : J × D) : z.1.val ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) z.1.property.1)
    exact c.smul (H.continuous.comp ((c.inv₀ nz).smul
      (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) _ (half_pos he)
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1)
    (show 1 - δ < 1 by linarith))
  obtain ⟨ht2, ht3⟩ := max_lt_iff.mp ht
  have tp : 0 < t := by linarith
  let s : E ≃ₜ E := Homeomorph.smulOfNeZero t tp.ne'
  let K := (s.symm.trans H).trans s
  have kfix (x : E) (hx : t ≤ ‖x‖) : K x = x := by
    change t • extD h (t⁻¹ • x) = x
    rw [extD_fix h hb, smul_inv_smul₀ tp.ne']
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos tp, inv_mul_eq_div,
      le_div_iff₀ tp, one_mul]
    exact hx
  obtain ⟨a, ha⟩ := hd K t tp ht1 kfix _ (half_pos he)
  refine ⟨a, fun x => ?_⟩
  let v : J := ⟨t,ht2.le,ht1.le⟩
  let w : J := ⟨1, by constructor <;> norm_num⟩
  have hdist : dist (v,x) (w,x) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simpa using hδ)
    change dist t (1:ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hnear := hu hdist
  have hw : F (w,x) = (h x : E) := by
    change (1:ℝ) • extD h ((1:ℝ)⁻¹ • x.val) = _
    rw [inv_one, one_smul, one_smul, extD_val]
  rw [hw] at hnear
  apply lt_of_le_of_lt (dist_triangle _ (K x) _)
  exact (add_lt_add (ha x) hnear).trans_eq (add_halves e)

theorem reduction_interior (hd : interiorDensity) : type_of% @OMA.S_mo_171633.main :=
  reduction (planar hd)

end DiskApprox
namespace DiskApprox
open Net
open scoped RealInnerProductSpace

def axes : E ≃L[ℝ] P :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

theorem axes_norm (x : E) : ‖axes x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ‖axes x‖ := by
  change ‖((x 0,x 1) : P)‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ‖((x 0,x 1) : P)‖
  have e := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at e
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have aux (j : Fin 2) : |x j| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
  refine ⟨max_le (aux _) (aux _),?_⟩
  have s : ‖x‖ ≤ |x 0| + |x 1| := by
    nlinarith [sq_abs (x 0),sq_abs (x 1),mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
      abs_nonneg (x 0),abs_nonneg (x 1)]
  linarith [le_max_left |x 0| |x 1|,le_max_right |x 0| |x 1|]

theorem radial (n : ℕ) :
    ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      ∀ x : E, ‖F x‖ = (1/8 + 2*(‖x‖^2)^n)*‖x‖ := by
  let c := fun x : E => 1/8 + 2*(‖x‖^2)^n
  let f := fun x : E => c x • x
  have pos (x : E) : 0 < c x := by unfold c; positivity
  have ne (x : E) : ‖f x‖ = c x*‖x‖ := by
    rw [show f x = c x • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (pos _)]
  have sm : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_const.mul ((contDiff_norm_sq ℝ).pow n))).smul contDiff_id
  have reg (x y : E) (h : fderiv ℝ f x y = 0) : y = 0 := by
    have d := ((hasFDerivAt_const (𝕜 := ℝ) (1/8:ℝ) x).add
      ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.pow n).const_smul (2:ℝ)))).smul
      (hasFDerivAt_id (𝕜 := ℝ) x)
    rw [show fderiv ℝ f x = _ from d.fderiv] at h
    have i := congrArg (fun u : E => ⟪u,y⟫) h
    simp [inner_add_left,real_inner_smul_left,
      innerSL_apply_apply,nsmul_eq_mul] at i
    have k : (1/8 + 2*(‖x‖^2)^n)*‖y‖^2 +
        (4*(n:ℝ)*(‖x‖^2)^(n-1))*⟪x,y⟫^2 = 0 := by linarith
    by_contra hy
    have l := mul_pos (pos x) (sq_pos_of_pos (norm_pos_iff.mpr hy))
    exact (add_pos_of_pos_of_nonneg l (by positivity : 0 ≤
      (4*(n:ℝ)*(‖x‖^2)^(n-1))*⟪x,y⟫^2)).ne' k
  have prop (ε : ℝ) : ∃ r : ℝ, ∀ x, r < ‖x‖ → ε < ‖f x‖ := by
    refine ⟨8*ε,fun x hx => ?_⟩
    rw [ne]; unfold c
    nlinarith [show 0 ≤ (‖x‖^2)^n*‖x‖ by positivity]
  have one : ∀ y, f y = f 0 → y = 0 := by
    intro y e
    have k := congrArg norm e
    rw [ne,ne,norm_zero,mul_zero] at k
    exact norm_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (pos y).ne')
  obtain ⟨F,e,i⟩ := globalInv f sm reg prop ⟨0,one⟩
  exact ⟨F,by rwa [e],i,by rw [e];exact ne⟩

theorem chart (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ∃ R : E ≃ₜ P, ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ R.symm ∧
      (∀ x, ‖x‖ ≤ t → ‖R x‖ < 1/4) ∧ (∀ x, 1 ≤ ‖x‖ → 3/4 ≤ ‖R x‖) := by
  have ht : t^2 < 1 := by nlinarith
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg t) ht).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))).exists
  change (t^2)^n < 1/16 at hn
  obtain ⟨F,sm,si,e⟩ := radial n
  refine ⟨F.trans axes.toHomeomorph,axes.contDiff.comp sm,si.comp axes.symm.contDiff,?_,?_⟩
  · intro x hx
    apply lt_of_le_of_lt (axes_norm (F x)).1
    rw [e]
    have l := pow_le_pow_left₀ (sq_nonneg ‖x‖) (show ‖x‖^2 ≤ t^2 by
      nlinarith [norm_nonneg x]) n
    have b : 1/8 + 2*(‖x‖^2)^n < 1/4 := by linarith
    nlinarith [norm_nonneg x]
  intro x hx
  have h := (axes_norm (F x)).2
  rw [e] at h
  have k := one_le_pow₀ (show 1 ≤ ‖x‖^2 by nlinarith) (n := n)
  change 3/4 ≤ ‖axes (F x)‖
  nlinarith

theorem density : interiorDensity := by
  intro H t h0 h1 hfix e he
  obtain ⟨R,sm,si,small,large⟩ := chart t h0 h1
  let T := (R.symm.trans H).trans R
  have fix (z : P) (hz : 1/4 ≤ ‖z‖) : T z = z := by
    have l : t ≤ ‖R.symm z‖ := by
      by_contra! lt
      have k := small _ lt.le
      rw [Homeomorph.apply_symm_apply] at k
      exact hz.not_gt k
    change R (H (R.symm z)) = z
    rw [hfix _ l,Homeomorph.apply_symm_apply]
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:P) 1).uniformContinuousOn_of_continuous R.symm.continuous.continuousOn) e he
  obtain ⟨G,gs,gi,gfix,near⟩ := Net.plane T fix δ hd
  let J := (R.trans G).trans R.symm
  have jf (x : E) (hx : 1 ≤ ‖x‖) : J x = x := by
    change R.symm (G (R x)) = x
    rw [gfix _ (large _ hx),Homeomorph.symm_apply_apply]
  refine ⟨⟨J,si.comp (gs.comp sm),si.comp (gi.comp sm),jf⟩,fun x => ?_⟩
  change dist (R.symm (G (R x))) (H x) < e
  have j : R.symm (T (R x)) = H x := by
    change R.symm (R (H (R.symm (R x)))) = H x
    simp
  rw [← j]
  by_cases hz : 3/4 ≤ ‖R x‖
  · rw [gfix _ hz,fix _ (by linarith),dist_self]; exact he
  have bound (L : P ≃ₜ P) (l : ∀ z, 3/4 ≤ ‖z‖ → L z = z) :
      L (R x) ∈ Metric.closedBall (0:P) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! lt
    have h : L (R x) = R x := L.injective (l _ (by linarith))
    rw [h] at lt
    linarith
  exact hu _ (bound G gfix) _ (bound T (fun z hz => fix z (by linarith))) (near _)

end DiskApprox

theorem OMA.solution : type_of% @OMA.S_mo_171633.main :=
  DiskApprox.reduction_interior DiskApprox.density

import OMAStatements.S_e_deg3_emst_ratio

-- Credit: @Qwert-ly

namespace OMA.S_e_deg3_emst_ratio

/- A stronger rooted path theorem is proved first. All lists are labeled
by their positions, so repeated entries require no perturbation. -/

private lemma liftOrder {α β : Type} {f : α → β} {l : List α} {w : List β}
    (h : w.Perm (l.map f)) : ∃ z : List α, z.Perm l ∧ z.map f = w := by
  have hm := List.mem_permutations.mpr h
  rw [← List.map_permutations] at hm
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
  exact ⟨z, List.mem_permutations.mp hz, he⟩

section Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def route : E → List E → ℝ
  | _, [] => 0
  | b, x :: l => dist b x + route x l

private noncomputable def radii (l : List E) : ℝ :=
  (l.map (fun x => ‖x‖)).sum

private noncomputable def credit (l : List E) : ℝ :=
  2 * ‖(l.drop 2).headD 0‖ + radii (l.drop 2)

private def Fails (b : E) (l : List E) : Prop :=
  ∀ w : List E, w.Perm l → 3 / 2 * radii l - credit l / 10000 < route b w

/- Each contracted point carries its restoration distance. Traversing a
vertex costs two restorations except at the last vertex, where it costs one. -/

private noncomputable def lastFee : ℝ → List (E × ℝ) → ℝ
  | s, [] => s
  | _, x :: l => lastFee x.2 l

private def Over (b : E) (l : List (E × ℝ)) : Prop :=
  ∀ w : List (E × ℝ), w.Perm l →
    14999 / 10000 * radii (l.map Prod.fst) + lastFee 0 w <
      route b (w.map Prod.fst) + (l.map Prod.snd).sum / 2

private def MoveOK (x : E × E × ℝ) : Prop :=
  dist x.1 x.2.1 ≤ x.2.2 ∧ ‖x.1‖ = ‖x.2.1‖ + x.2.2

private lemma stayPut (x : E) : MoveOK (x, x, 0) := by
  simp [MoveOK]

private lemma contractTo (x : E) (r : ℝ) (hr : 0 ≤ r) (h : r ≤ ‖x‖) :
    ∃ y : E, ‖y‖ = r ∧ MoveOK (x, y, ‖x‖ - r) := by
  by_cases he : ‖x‖ = 0
  · have hr0 : r = 0 := by linarith
    refine ⟨x, he.trans hr0.symm, ?_⟩
    rw [he, hr0, sub_zero]
    exact stayPut x
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm he)
  let t := r / ‖x‖
  have ht : 0 ≤ t := div_nonneg hr hp.le
  have h1 : t ≤ 1 := (div_le_one hp).mpr h
  have ht' : t * ‖x‖ = r := div_mul_cancel₀ r he
  have hy : ‖t • x‖ = r := by rw [norm_smul, Real.norm_of_nonneg ht, ht']
  refine ⟨t • x, hy, ?_⟩
  unfold MoveOK
  constructor
  · change dist x (t • x) ≤ ‖x‖ - r
    have hs : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    apply le_of_eq
    rw [sub_mul, one_mul, ht']
  · change ‖x‖ = ‖t • x‖ + (‖x‖ - r)
    rw [hy]
    ring

private lemma restoreCost (l : List (E × E × ℝ)) :
    (∀ x ∈ l, MoveOK x) → ∀ (v w : E) (s : ℝ), dist v w ≤ s →
    route v (l.map Prod.fst) ≤ route w ((l.map Prod.snd).map Prod.fst) + s +
      2 * ((l.map Prod.snd).map Prod.snd).sum - lastFee s (l.map Prod.snd) := by
  induction l with
  | nil =>
    intro _ v w s _
    simp [route, lastFee]
  | cons x l ih =>
    intro h v w s hs
    have hx : dist x.1 x.2.1 ≤ x.2.2 := (h x (by simp)).1
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x.1 x.2.1 x.2.2 hx
    simp only [List.map_cons, List.sum_cons, route, lastFee]
    linarith only [hh, hs, hx, dist_triangle v w x.1, dist_triangle_right w x.1 x.2.1]

private lemma restoreRadii (l : List (E × E × ℝ)) :
    (∀ x ∈ l, MoveOK x) →
    radii (l.map Prod.fst) = radii ((l.map Prod.snd).map Prod.fst) +
      ((l.map Prod.snd).map Prod.snd).sum := by
  induction l with
  | nil => simp [radii]
  | cons x l ih =>
    intro h
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx : ‖x.1‖ = ‖x.2.1‖ + x.2.2 := (h x (by simp)).2
    simp only [radii, List.map_cons, List.sum_cons] at hh ⊢
    linarith only [hh, hx]

private lemma restoreOrders {b : E} {l : List (E × E × ℝ)}
    (h : ∀ x ∈ l, MoveOK x) (hf : Fails b (l.map Prod.fst))
    (hd : credit (l.map Prod.fst) ≤ radii ((l.map Prod.snd).map Prod.fst)) :
    Over b (l.map Prod.snd) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := liftOrder hw
  have ho := hf (z.map Prod.fst) (hz.map Prod.fst)
  have hc := restoreCost z (fun y hy => h y (hz.mem_iff.mp hy)) b b 0 (dist_self b).le
  have hr := restoreRadii l h
  have he : ((z.map Prod.snd).map Prod.snd).sum = ((l.map Prod.snd).map Prod.snd).sum :=
    ((hz.map Prod.snd).map Prod.snd).sum_eq
  linarith only [ho, hc, hr, he, hd]

private lemma moveTwo {u x y a b : E} {s t : ℝ} {l : List E}
    (hx : MoveOK (x, a, s)) (hy : MoveOK (y, b, t)) (hf : Fails u (x :: y :: l))
    (hl : 2 * ‖l.headD 0‖ ≤ ‖a‖ + ‖b‖) :
    Over u ((a, s) :: (b, t) :: l.map (fun z => (z, 0))) := by
  let items : List (E × E × ℝ) :=
    (x, a, s) :: (y, b, t) :: l.map (fun z => (z, z, 0))
  have good : ∀ w ∈ items, MoveOK w := by
    intro w hw
    simp only [items, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | rfl | ⟨z, _, rfl⟩
    · exact hx
    · exact hy
    · exact stayPut z
  have bad : Fails u (items.map Prod.fst) := by
    simpa [items, Function.comp_def] using hf
  have hd : credit (items.map Prod.fst) ≤ radii ((items.map Prod.snd).map Prod.fst) := by
    simp [items, credit, radii, Function.comp_def] at hl ⊢
    linarith only [hl]
  simpa [items, Function.comp_def] using (restoreOrders good bad hd)

/- The Cauchy inequality is assembled edge by edge. The three arguments
are the linear cost, quadratic energy, and sum of squared weights divided
by energy coefficients. -/

private def CS (w e q : ℝ) : Prop := 0 ≤ e ∧ 0 ≤ q ∧ w ^ 2 ≤ e * q

private lemma oneEdge (d w p : ℝ) (hp : 0 < p) :
    CS (w * d) (p * d ^ 2) (w ^ 2 / p) := by
  refine ⟨mul_nonneg hp.le (sq_nonneg d), div_nonneg (sq_nonneg w) hp.le, ?_⟩
  apply le_of_eq
  field_simp <;> ring

private lemma fuse {w e q x f s : ℝ} (a : CS w e q) (b : CS x f s) :
    CS (w + x) (e + f) (q + s) := by
  obtain ⟨he, hq, hw⟩ := a
  obtain ⟨hf, hs, hx⟩ := b
  have h : (w * x) ^ 2 ≤ (e * s) * (f * q) := by
    rw [mul_pow]
    calc
      _ ≤ (e * q) * (f * s) := mul_le_mul hw hx (sq_nonneg x) (mul_nonneg he hq)
      _ = _ := by ring
  have ht := two_mul_le_add_of_sq_le_mul (mul_nonneg he hs) (mul_nonneg hf hq) h
  refine ⟨add_nonneg he hf, add_nonneg hq hs, ?_⟩
  linear_combination hw + hx + ht

private lemma exclude {w e q : ℝ} (h : CS w e q) (T V K : ℝ) (hq : q ≤ K)
    (he : e ≤ V) (hv : V * K ≤ T ^ 2) (ht : 0 ≤ T) (hw : T < w) : False := by
  have hb := h.2.2.trans ((mul_le_mul he hq h.2.1 (h.1.trans he)).trans hv)
  exact (not_lt_of_ge hb) ((sq_lt_sq₀ ht (ht.trans hw.le)).mpr hw)

private lemma radiusSquare {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : x ^ 2 ≤ y ^ 2 :=
  (sq_le_sq₀ hx (hx.trans hy)).mpr hy

/- Work with integer weights throughout. A list denotes a finite linear
combination. Combine equal keys before applying Cauchy to the undirected
edges shared by the different candidate paths. -/
namespace Estimate
noncomputable section

abbrev Terms (α : Type) := List (ℤ × α)
abbrev Link := ℕ × ℕ

variable {α β : Type}

def val (a : Terms α) (f : α → ℝ) : ℝ :=
  (a.map fun p => (p.1 : ℝ) * f p.2).sum

@[simp] lemma val_nil (f : α → ℝ) : val [] f = 0 := rfl
@[simp] lemma val_cons (w : ℤ) (x : α) (a : Terms α) (f : α → ℝ) :
    val ((w,x)::a) f = w * f x + val a f := by simp [val]
@[simp] lemma val_cat (a b : Terms α) (f : α → ℝ) :
    val (a++b) f = val a f + val b f := by simp [val]

def scale (w : ℤ) (a : Terms α) : Terms α :=
  a.map fun p => (w*p.1,p.2)

def join (a : Terms α) (g : α → Terms β) : Terms β :=
  a.flatMap fun p => scale p.1 (g p.2)

def dot (a : Terms α) (f : α → ℤ) : ℤ :=
  (a.map fun p => p.1 * f p.2).sum

@[simp] lemma val_scale (w : ℤ) (a : Terms α) (f : α → ℝ) :
    val (scale w a) f = w * val a f := by
  induction a with
  | nil => simp [scale]
  | cons p a ih =>
    rcases p with ⟨v,x⟩
    rw [show scale w ((v,x)::a) = (w*v,x)::scale w a from rfl]
    simp [ih,mul_add,mul_assoc]

@[simp] lemma val_join (a : Terms α) (g : α → Terms β) (f : β → ℝ) :
    val (join a g) f = val a (fun x => val (g x) f) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨w,x⟩
    rw [show join ((w,x)::a) g = scale w (g x) ++ join a g from rfl]
    simp [ih]

lemma val_over {a : Terms α} (f g : α → ℝ)
    (h : ∀ p ∈ a, 0 < p.1 ∧ f p.2 < g p.2) (ne : a ≠ []) : val a f < val a g := by
  induction a with
  | nil => contradiction
  | cons p a ih =>
    rcases p with ⟨w,x⟩
    obtain ⟨hw,hx⟩ := h _ List.mem_cons_self
    rw [val_cons,val_cons]
    refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (Int.cast_pos.mpr hw)) ?_
    by_cases e : a = []
    · simp [e]
    exact (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) e).le

variable [DecidableEq α]

def gather (key : α → ℕ) (p : ℤ × α) : Terms α → Terms α
  | [] => [p]
  | q::a => if p.2=q.2 then (p.1+q.1,p.2)::a else
    if key p.2 < key q.2 then p::q::a else q::gather key p a

def collect (key : α → ℕ) (a : Terms α) : Terms α :=
  (a.foldr (gather key) []).filter fun p => p.1 != 0

lemma val_gather (key : α → ℕ) (p : ℤ × α) (a : Terms α) (f : α → ℝ) :
    val (gather key p a) f = p.1 * f p.2 + val a f := by
  rcases p with ⟨w,x⟩
  induction a with
  | nil => simp [gather]
  | cons q a ih =>
    obtain ⟨v,y⟩ := q
    rw [gather]
    by_cases h : x=y
    · simp [h,add_mul,add_assoc]
    by_cases k : key x < key y <;> simp [h,k,ih,add_left_comm]

@[simp] lemma val_collect (key : α → ℕ) (a : Terms α) (f : α → ℝ) :
    val (collect key a) f = val a f := by
  have ha (v : Terms α) : val (v.foldr (gather key) []) f = val v f := by
    induction v with
    | nil => rfl
    | cons p v ih => cases p; rw [List.foldr_cons,val_gather,ih,val_cons]
  have hb (v : Terms α) : val (v.filter (fun p => p.1 != 0)) f = val v f := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      rcases p with ⟨w,x⟩
      by_cases h : w=0 <;> simp [h,ih]
  rw [collect,hb,ha]

def arc (i j : ℕ) := (min i j, max i j)
def number (p : Link) : ℕ := 16*p.1+p.2

def len (P : ℕ → E) (p : Link) := dist (P p.1) (P p.2)
def sq (r : ℕ → ℝ) (p : Link) := r p.1 * r p.2

@[simp] lemma len_arc (P : ℕ → E) (i j : ℕ) :
    len P (arc i j) = dist (P i) (P j) := by
  rcases le_total i j with h|h <;> simp [len,arc,h,dist_comm]

@[simp] lemma sq_arc (r : ℕ → ℝ) (i j : ℕ) : sq r (arc i j) = r i * r j := by
  rcases le_total i j with h|h <;> simp [sq,arc,h,mul_comm]

/- Cross-multiply the remaining allowance n/d at each step. No rational
rounding is needed, even when a route mixture uses two different cliques. -/
def budget (n d : ℤ) : Terms Link → Terms Link → Bool
  | [], [] => decide (0 ≤ n)
  | (w,i)::a, (p,j)::b => decide (i=j ∧ 0<p) && budget (n*p-w*w*d) (d*p) a b
  | _, _ => false

lemma checked {a b : Terms Link} {n d : ℤ} (hd : 0 < d) (h : budget n d a b)
    (f : Link → ℝ) : CS (val a f) (val b fun x => f x ^ 2) (n / (d : ℝ)) := by
  induction a generalizing n d b with
  | nil =>
    cases b with
    | nil =>
      have hn : 0 ≤ n := by simpa [budget] using h
      simp [CS,div_nonneg (show (0:ℝ) ≤ n by exact_mod_cast hn) (show (0:ℝ) ≤ d by exact_mod_cast hd.le)]
    | cons => simp [budget] at h
  | cons q a ih =>
    rcases q with ⟨w,i⟩
    cases b with
    | nil => simp [budget] at h
    | cons t b =>
      rcases t with ⟨p,j⟩
      simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,hp⟩,ht⟩ := h
      rw [val_cons,val_cons]
      have hh := fuse (oneEdge (f i) w p (Int.cast_pos.mpr hp)) (ih (mul_pos hd hp) ht)
      have e : (w : ℝ)^2/p + ((n*p-w*w*d : ℤ) : ℝ) / ((d*p : ℤ) : ℝ) = n / (d : ℝ) := by
        push_cast
        field_simp
        ring
      rwa [e] at hh


/- The variance identity holds for an arbitrary weighted configuration.
Its remainder is the square of the weighted barycentric sum. -/
def rays (i : ℕ) (a : Terms ℕ) : Terms Link := a.map fun p => (p.1,arc i p.2)
def edges : Terms ℕ → Terms Link
  | [] => []
  | (w,i)::a => scale w (rays i a) ++ edges a

def mass (a : Terms ℕ) : ℤ := (a.map Prod.fst).sum
def vertices (a : Terms ℕ) := scale (mass a) a

variable (P : ℕ → E)

def bary : Terms ℕ → E
  | [] => 0
  | (w,i)::a => (w : ℝ) • P i + bary a

lemma ray_sum (i) (a : Terms ℕ) :
    val (rays i a) (fun z => len P z ^ 2) =
      mass a * ‖P i‖ ^ 2 + val a (fun j => ‖P j‖ ^ 2) -
        2 * inner ℝ (P i) (bary P a) := by
  induction a with
  | nil => simp [rays,mass,bary]
  | cons p a ih =>
    obtain ⟨w,j⟩ := p
    have h : mass ((w,j)::a) = w + mass a := by simp [mass]
    rw [show rays i ((w,j)::a) = (w,arc i j)::rays i a from rfl,
      val_cons,len_arc,dist_eq_norm,norm_sub_sq_real,ih,h,val_cons,bary,
      inner_add_right,real_inner_smul_right,Int.cast_add]
    ring

lemma variance (a : Terms ℕ) :
    val (edges a) (fun z => len P z ^ 2) + ‖bary P a‖^2 =
      val (vertices a) (fun j => ‖P j‖ ^ 2) := by
  simp only [vertices,val_scale]
  induction a with
  | nil => simp [edges,bary]
  | cons p a ih =>
    obtain ⟨w,i⟩ := p
    have h : mass ((w,i)::a) = w + mass a := by simp [mass]
    rw [edges,val_cat,val_scale,ray_sum,bary,norm_add_sq_real,
      real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      h,Int.cast_add,val_cons]
    linear_combination ih

lemma energy (a : List (Terms ℕ)) :
    val (a.flatMap edges) (fun z => len P z ^ 2) ≤
      val (a.flatMap vertices) (fun j => ‖P j‖ ^ 2) := by
  induction a with
  | nil => exact le_rfl
  | cons c a ih =>
    rw [List.flatMap_cons,List.flatMap_cons,val_cat,val_cat]
    exact add_le_add ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (variance P c)) ih


/- A trip records the incoming point, the size of the prefix, and an
ordering of that prefix. All endpoint fees are accounted for together. -/
abbrev Trip := ℕ × ℕ × List ℕ

def book (i n : ℕ) (w : Terms (List ℕ)) : Terms Trip :=
  w.map fun q => (q.1,i,n,q.2)

def legal (a : Terms Trip) : Prop :=
  a ≠ [] ∧ ∀ p ∈ a, 0 < p.1 ∧ p.2.2.2.Perm (List.range p.2.2.1)

instance (a : Terms Trip) : Decidable (legal a) := by unfold legal; infer_instance

def legs : ℕ → List ℕ → Terms Link
  | _, [] => []
  | i, j::t => (1,arc i j)::legs j t

def tip : Terms ℕ → List ℕ → Terms ℕ
  | a, [] => a
  | _, j::t => tip [(1,j)] t

def points (q : Trip) : Terms ℕ := (List.range q.2.1).map fun x => (1,x)
def loss (q : Trip) := scale 2 (tip [] q.2.2) ++ scale (-1) (points q)
def path (q : Trip) := legs q.1 q.2.2

variable (F : ℕ → ℝ)

def mark (j : ℕ) := (P j,F j)
def denies (w : Terms Trip) : Prop :=
  ∀ p ∈ w, Over (P p.2.1) ((List.range p.2.2.1).map (mark P F))

lemma in_book {i n : ℕ} {w : Terms (List ℕ)}
    (h : Over (P i) ((List.range n).map (mark P F))) :
    denies P F (book i n w) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact h

lemma both_books {a b : Terms Trip} (h : denies P F a) (k : denies P F b) :
    denies P F (a++b) := by
  intro p hp; exact (List.mem_append.mp hp).elim (h p) (k p)

lemma end_fee (a : Terms ℕ) (w : List ℕ) :
    lastFee (val a F) (w.map (mark P F)) = val (tip a w) F := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih => simpa [mark,tip,lastFee] using ih [(1,i)]

lemma val_legs (i : ℕ) (w : List ℕ) :
    route (P i) ((w.map (mark P F)).map Prod.fst) = val (legs i w) (len P) := by
  induction w generalizing i with
  | nil => rfl
  | cons j w ih =>
    rw [List.map_cons,List.map_cons,route,legs,val_cons,len_arc,show (mark P F j).1 = P j from rfl,ih]
    simp

lemma val_points (q : Trip) (f : ℕ → ℝ) :
    val (points q) f = ((List.range q.2.1).map f).sum := by
  simp [val,points,Function.comp_def]

lemma combine {a : Terms Trip} (ok : legal a) (h : denies P F a)
    (fee : 0 ≤ val (join a loss) F) :
    14999/10000 * val (join a points) (fun i => ‖P i‖) < val (join a path) (len P) := by
  let R (q : Trip) := val (points q) (fun i => ‖P i‖)
  let B (q : Trip) := val (loss q) F
  have hsum : val a (fun q => 14999/10000 * R q + B q / 2) <
      val a (fun q => val (path q) (len P)) := by
    apply val_over _ _ _ ok.1
    rintro ⟨v,i,n,w⟩ hm
    obtain ⟨hv,hp⟩ := ok.2 _ hm
    refine ⟨hv,?_⟩
    have t := h _ hm _ (hp.map (mark P F))
    have e := end_fee P F [] w
    rw [val_nil] at e
    change 14999/10000 * radii (((List.range n).map (mark P F)).map Prod.fst) +
      lastFee 0 (w.map (mark P F)) < route (P i) ((w.map (mark P F)).map Prod.fst) +
      (((List.range n).map (mark P F)).map Prod.snd).sum/2 at t
    rw [e,val_legs] at t
    simp only [R,B,loss,path,val_cat,val_scale,val_points,radii,List.map_map,
      Function.comp_def,mark,Int.cast_ofNat,Int.cast_neg,Int.cast_one] at t ⊢
    linarith
  have linear (l : Terms Trip) : val l (fun q => 14999/10000 * R q + B q / 2) =
      14999/10000 * val l R + val l B / 2 := by
    induction l with
    | nil => simp
    | cons p l ih => cases p; simp only [val_cons,ih]; ring
  rw [linear] at hsum
  rw [val_join] at fee
  rw [val_join,val_join]
  exact (le_add_of_nonneg_right (div_nonneg fee (by norm_num : (0:ℝ) ≤ 2))).trans_lt hsum



structure Data where
  trips : Terms Trip
  blocks : List (Terms ℕ)
  num : ℤ
  den : ℤ
  visits : Terms ℕ
  bounds : Terms ℕ
  fees : Terms ℕ

def Data.OK (D : Data) : Prop :=
  legal D.trips ∧ 0 < D.den ∧ 0 < D.num ∧
  collect id (join D.trips points) = D.visits ∧
  collect id (D.blocks.flatMap vertices) = D.bounds ∧
  collect id (join D.trips loss) = D.fees ∧
  budget D.num D.den (collect number (join D.trips path))
    (collect number (D.blocks.flatMap edges)) = true

instance (D : Data) : Decidable D.OK := by unfold Data.OK; infer_instance

def radiiAt (j : ℕ) := ‖P j‖

lemma Data.reject {D : Data} (ok : D.OK) (h : denies P F D.trips)
    (hf : 0 ≤ val D.fees F)
    (ht : 0 ≤ val D.visits (radiiAt P))
    (hv : val D.bounds (fun j => radiiAt P j ^ 2) * (D.num / (D.den : ℝ)) ≤
      (14999/10000 * val D.visits (radiiAt P))^2) : False := by
  obtain ⟨ha,hd,_,ht',hv',hf',hb⟩ := ok
  have hw := checked hd hb (len P)
  rw [val_collect,val_collect] at hw
  rw [← hf',val_collect] at hf
  rw [← ht',val_collect] at ht
  rw [← ht',val_collect,← hv',val_collect] at hv
  exact exclude hw _ _ _ le_rfl (energy P D.blocks) hv
    (mul_nonneg (by norm_num) ht) (combine P F ha h hf)


/- A quadratic estimate is supplied as a nonnegative sum of products
of linear inequalities. We expand the two sides over the integers and
compare all coefficients, collecting the unordered pairs of indices. -/
variable (R : ℕ → ℝ)

lemma val_scale_fun (a : Terms α) (f : α → ℝ) (c : ℝ) :
    val a (fun i => c * f i) = c * val a f := by
  induction a with
  | nil => simp
  | cons p a ih => cases p; rw [val_cons,val_cons,ih]; ring

def cross (a b : Terms ℕ) : Terms Link := join a (fun i => rays i b)

lemma val_cross (a b : Terms ℕ) :
    val (cross a b) (sq R) = val a R * val b R := by
  have step (i : ℕ) : val (rays i b) (sq R) = R i * val b R := by
    induction b with
    | nil => simp [rays]
    | cons p b ih =>
      obtain ⟨w,j⟩ := p
      rw [show rays i ((w,j)::b) = (w,arc i j)::rays i b from rfl,
        val_cons,sq_arc,val_cons,ih]
      ring
  rw [cross,val_join]
  simp only [step,mul_comm _ (val b R),val_scale_fun]

lemma positive_sum {a : Terms α} {f : α → ℝ}
    (h : ∀ p ∈ a, 0 ≤ p.1 ∧ 0 ≤ f p.2) : 0 ≤ val a f := by
  refine List.sum_nonneg fun v hv => ?_
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hw,he⟩ := h p hp
  exact mul_nonneg (by exact_mod_cast hw) he

lemma val_eq {a : Terms α} {f g : α → ℝ}
    (h : ∀ p ∈ a, f p.2 = g p.2) : val a f = val a g := by
  unfold val
  congr 1
  exact List.map_congr_left fun p hp => congrArg _ (h p hp)

lemma val_le {a : Terms α} {f g : α → ℝ}
    (h : ∀ p ∈ a, 0 ≤ p.1 ∧ f p.2 ≤ g p.2) : val a f ≤ val a g := by
  induction a with
  | nil => exact le_rfl
  | cons p a ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨hv,hi⟩ := h _ List.mem_cons_self
    rw [val_cons,val_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (by exact_mod_cast hv))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

structure Cert where
  unit : ℤ
  factor : ℤ
  subs : Terms ℕ
  gaps : List (Terms ℕ)
  terms : Terms Link

def Cert.image (C : Cert) (i : ℕ) : Terms ℕ := [C.subs.getD i (0,0)]
def Cert.gap (C : Cert) (i : ℕ) : Terms ℕ := C.gaps.getD i []

def Cert.expansion (C : Cert) (D : Data) : Terms Link :=
  let U := join D.visits C.image
  let V := join D.bounds (fun i => cross (C.image i) (C.image i))
  let G := join C.terms (fun p => cross (C.gap p.1) (C.gap p.2))
  scale (C.factor * D.den * 14999^2) (cross U U) ++
  scale (-(C.factor * D.num * 10000^2)) V ++ scale (-1) G

def Cert.OK (C : Cert) (D : Data) : Prop :=
  0 < C.unit ∧ 0 < C.factor ∧ (∀ p ∈ C.terms, 0 ≤ p.1) ∧
    collect number (C.expansion D) = []

instance (C : Cert) (D : Data) : Decidable (C.OK D) := by unfold Cert.OK; infer_instance

def Fits (D : Data) (C : Cert) : Prop :=
  (∀ p ∈ D.visits, 0 ≤ p.1 ∧ val (C.image p.2) R = C.unit * R p.2) ∧
  (∀ p ∈ D.bounds, 0 ≤ p.1 ∧ C.unit * R p.2 ≤ val (C.image p.2) R) ∧
  (∀ g ∈ C.gaps, 0 ≤ val g R)

lemma Cert.account {C : Cert} {D : Data} (ok : C.OK D)
    (h : ∀ g ∈ C.gaps, 0 ≤ val g R) :
    (C.factor:ℝ) * D.num * (10000:ℝ)^2 *
      val D.bounds (fun i => (val (C.image i) R)^2) ≤
    C.factor * (D.den:ℝ) * (14999:ℝ)^2 * val (join D.visits C.image) R ^ 2 := by
  have gap (i) : 0 ≤ val (C.gap i) R := by
    rw [Cert.gap,List.getD_eq_getElem?_getD]
    by_cases t : i < C.gaps.length
    · rw [List.getElem?_eq_getElem t]
      exact h _ (List.getElem_mem _)
    · rw [List.getElem?_eq_none (by omega)]
      exact le_rfl
  have hg : 0 ≤ val C.terms (fun p => val (C.gap p.1) R * val (C.gap p.2) R) :=
    positive_sum fun p hp => ⟨ok.2.2.1 p hp,mul_nonneg (gap _) (gap _)⟩
  have eq := congrArg (fun l => val l (sq R)) ok.2.2.2
  change val (collect number (C.expansion D)) (sq R) = 0 at eq
  rw [val_collect,Cert.expansion] at eq
  simp only [val_cat,val_scale,val_cross,val_join,Int.cast_neg,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Int.cast_one] at eq
  rw [val_join]
  simp only [pow_two]
  linarith only [hg,eq]

lemma algebra {h n d m T V : ℝ} (hh : 0 < h) (hd : 0 < d) (hm : 0 < m)
    (e : m*n*10000^2 * (h^2*V) ≤ m*d*14999^2 * (h*T)^2) :
    V * (n/d) ≤ (14999/10000*T)^2 := by
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hm (sq_pos_of_pos hh))
  linarith only [e]

lemma reject {D : Data} {C : Cert} (hd : D.OK) (hc : C.OK D)
    (h : denies P F D.trips) (hf : 0 ≤ val D.fees F)
    (fit : Fits (radiiAt P) D C) : False := by
  obtain ⟨ht,hv,hg⟩ := fit
  have hu : (0:ℝ) < C.unit := by exact_mod_cast hc.1
  have hm : (0:ℝ) < C.factor := by exact_mod_cast hc.2.1
  have hn : (0:ℝ) < D.num := by exact_mod_cast hd.2.2.1
  have hden : (0:ℝ) < D.den := by exact_mod_cast hd.2.1
  refine Data.reject P F hd h hf (positive_sum fun p hp =>
    ⟨(ht _ hp).1,norm_nonneg _⟩) (algebra hu hden hm ?_)
  have e := Cert.account (radiiAt P) hc hg
  have t : val (join D.visits C.image) (radiiAt P) =
      C.unit * val D.visits (radiiAt P) := by
    rw [val_join,← val_scale_fun]
    exact val_eq fun p hp => (ht p hp).2
  rw [t] at e
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) e
  rw [← val_scale_fun]
  refine val_le fun p hp => ⟨(hv p hp).1,?_⟩
  rw [← mul_pow]
  exact radiusSquare (mul_nonneg hu.le (norm_nonneg _)) (hv p hp).2


def dataA : Data :=
  ⟨book 3 3 [(10,[0,1,2]),(11,[1,2,0]),(10,[2,0,1]),(1,[2,1,0])],
    [[(21,0),(22,1),(22,2),(18,3)]], 299, 79,
    [(32,0),(32,1),(32,2)], [(1743,0),(1826,1),(1826,2),(1494,3)], [(-8,0),(-12,1),(-12,2)]⟩

lemma okA : dataA.OK := by decide +kernel

def boxA0 : Cert :=
  ⟨200, 1, [(200,0),(200,1),(200,2),(47,2)],
    [[(9,2),(-8,0)],[(1,0),(-1,1)],[(1,1),(-1,2)],[(1,2)]],
    [(169582633995520000,0,1),(169582035982080000,0,2),(1455929071964160000,1,2),(28962934219520000,1,3),(28973100448000000,2,3),(604996922560000,3,3)]⟩

lemma checkA0 : boxA0.OK dataA := by decide +kernel

private lemma rowA (a b c u : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖) (g3 : 0 ≤ ‖c‖)
    (hu : ‖u‖ ≤ 47 * ‖c‖ / 200)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([] : List ℝ).getD i 0
  have bad : denies P F dataA.trips := by
    apply in_book (i:=3) (n:=3); exact h3
  have bill : 0 ≤ val dataA.fees F := by
    norm_num [dataA,F,List.getD]
  refine reject P F okA checkA0 bad bill ?_
  simp only [Fits,dataA,boxA0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hu,g0,g1,g2,g3]
def dataB : Data :=
  ⟨book 4 3 [(22,[0,1,2]),(3,[0,2,1]),(16,[1,0,2]),(10,[1,2,0]),(27,[2,0,1])] ++
    book 5 4 [(19,[0,2,3,1]),(19,[1,2,3,0]),(20,[2,1,3,0]),(1,[3,0,2,1]),(3,[3,1,0,2]),(6,[3,2,1,0])],
    [[(46,0),(48,1),(50,2),(70,4)],[(60,0),(62,1),(66,2),(87,3),(41,5)]], 502, 101,
    [(146,0),(146,1),(146,2),(68,3)], [(28804,0),(29864,1),(31556,2),(27492,3),(14980,4),(12956,5)], [(-36,0),(-46,1),(-64,2),(-68,3)]⟩

lemma okB : dataB.OK := by decide +kernel

def boxB0 : Cert :=
  ⟨1, 2500, [(1,0),(1,1),(1,2),(1,3),(1,3),(1,3)],
    [[(9,2),(-8,0)],[(1,0),(-1,1)],[(1,1),(-1,2)],[(200,3),(-47,2)],[(27,2),(-100,3)]],
    [(103500473674701,0,0),(302035597688740616,0,1),(336355187798686016,0,2),(17570172482689,0,3),(5612537877034064,1,1),(2707489369998211328,1,2),(5780154358929712,1,3),(164798618803467264,2,2),(11419747337997912,2,3),(334677401281622,3,4)]⟩

lemma checkB0 : boxB0.OK dataB := by decide +kernel

private lemma rowB (a b c d u v : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 200 * ‖d‖ - 47 * ‖c‖) (g4 : 0 ≤ 27 * ‖c‖ - 100 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (hv : ‖v‖ ≤ ‖d‖)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u,v].getD idx 0
  let F : ℕ → ℝ := fun i => ([] : List ℝ).getD i 0
  have bad : denies P F dataB.trips := by
    apply both_books
    · apply in_book (i:=4) (n:=3); exact h3
    · apply in_book (i:=5) (n:=4); exact h4
  have bill : 0 ≤ val dataB.fees F := by
    norm_num [dataB,F,List.getD]
  refine reject P F okB checkB0 bad bill ?_
  simp only [Fits,dataB,boxB0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hu,hv,g0,g1,g2,g3,g4]
def dataC : Data :=
  ⟨book 4 3 [(8,[0,1,2]),(5,[1,0,2]),(4,[1,2,0]),(9,[2,0,1])] ++
    book 5 4 [(9,[0,2,3,1]),(7,[0,3,1,2]),(13,[1,2,3,0]),(3,[1,3,0,2]),(17,[2,3,1,0]),(11,[3,0,2,1])],
    [[(21,0),(22,1),(23,2),(40,4)],[(45,0),(47,1),(50,2),(81,3),(37,5)]], 91, 25,
    [(86,0),(86,1),(86,2),(60,3)], [(13926,0),(14552,1),(15438,2),(21060,3),(4240,4),(9620,5)], [(-18,0),(-28,1),(-40,2),(-60,3)]⟩

lemma okC : dataC.OK := by decide +kernel

def boxC0 : Cert :=
  ⟨1, 2, [(1,0),(1,1),(1,2),(1,3),(1,3),(1,3)],
    [[(9,2),(-8,0)],[(1,0),(-1,1)],[(1,1),(-1,2)],[(100,3),(-27,2)],[(63,2),(-200,3)]],
    [(123317699282,0,0),(25572941946632,0,1),(26386400704752,0,2),(1496626533,0,3),(26431909188808,1,1),(225759301182176,1,2),(1172818217424,1,3),(17674898363168,2,2),(2333663422584,2,3),(29752469991,3,4)]⟩

lemma checkC0 : boxC0.OK dataC := by decide +kernel

private lemma rowC (a b c d u v : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 100 * ‖d‖ - 27 * ‖c‖) (g4 : 0 ≤ 63 * ‖c‖ - 200 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (hv : ‖v‖ ≤ ‖d‖)
    (h3 : Over u [(a, 0), (b, 0), (c, 0)])
    (h4 : Over v [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u,v].getD idx 0
  let F : ℕ → ℝ := fun i => ([] : List ℝ).getD i 0
  have bad : denies P F dataC.trips := by
    apply both_books
    · apply in_book (i:=4) (n:=3); exact h3
    · apply in_book (i:=5) (n:=4); exact h4
  have bill : 0 ≤ val dataC.fees F := by
    norm_num [dataC,F,List.getD]
  refine reject P F okC checkC0 bad bill ?_
  simp only [Fits,dataC,boxC0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hu,hv,g0,g1,g2,g3,g4]
def dataD : Data :=
  ⟨book 4 4 [(4,[0,1,3,2]),(5,[0,3,2,1]),(3,[1,3,0,2]),(6,[1,3,2,0]),(9,[2,1,3,0]),(1,[2,3,0,1]),(3,[3,0,1,2]),(7,[3,2,0,1])],
    [[(26,0),(27,1),(29,2),(56,3),(25,4)]], 304, 125,
    [(38,0),(38,1),(38,2),(38,3)], [(4238,0),(4401,1),(4727,2),(9128,3),(4075,4)], [(-8,0),(-12,1),(-18,2),(-38,3)]⟩

lemma okD : dataD.OK := by decide +kernel

def boxD0 : Cert :=
  ⟨1, 80, [(1,0),(1,1),(1,2),(1,3),(1,3)],
    [[(9,2),(-8,0)],[(1,0),(-1,1)],[(1,1),(-1,2)],[(200,3),(-63,2)],[(9,2),(-25,3)]],
    [(7035065814409,0,0),(1036927032767744,0,1),(1168461012504944,0,2),(50693431935,0,3),(786922864459776,1,1),(9123251195697152,1,2),(32891215599880,1,3),(881663145677376,2,2),(65376883744280,2,3),(5772225837112,3,4)]⟩

lemma checkD0 : boxD0.OK dataD := by decide +kernel

private lemma rowD (a b c d u : E)
    (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖a‖) (g1 : 0 ≤ ‖a‖ - ‖b‖) (g2 : 0 ≤ ‖b‖ - ‖c‖)
    (g3 : 0 ≤ 200 * ‖d‖ - 63 * ‖c‖) (g4 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, 0), (b, 0), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([] : List ℝ).getD i 0
  have bad : denies P F dataD.trips := by
    apply in_book (i:=4) (n:=4); exact h4
  have bill : 0 ≤ val dataD.fees F := by
    norm_num [dataD,F,List.getD]
  refine reject P F okD checkD0 bad bill ?_
  simp only [Fits,dataD,boxD0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hu,g0,g1,g2,g3,g4]
def dataE : Data :=
  ⟨book 3 3 [(3,[0,1,2]),(1,[0,2,1]),(5,[1,2,0]),(3,[2,0,1]),(2,[2,1,0])],
    [[(5,0),(6,1),(7,2),(5,3)]], 238, 25,
    [(14,0),(14,1),(14,2)], [(115,0),(138,1),(161,2),(115,3)], [(-6,1),(-8,2)]⟩

lemma okE : dataE.OK := by decide +kernel

def boxE0 : Cert :=
  ⟨8, 1, [(9,2),(8,1),(8,2),(2,2)],
    [[(9,2),(-8,1)],[(1,1),(-1,2)]],
    [(888828062500,0,0),(34759250960000,0,1),(81538003993600,1,1)]⟩

lemma checkE0 : boxE0.OK dataE := by decide +kernel

private lemma rowE (a b c u : E) (s : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖b‖) (g1 : 0 ≤ ‖b‖ - ‖c‖)
    (hu : ‖u‖ ≤ ‖c‖ / 4)
    (h3 : Over u [(a, s), (b, 0), (c, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s] : List ℝ).getD i 0
  have bad : denies P F dataE.trips := by
    apply in_book (i:=3) (n:=3); exact h3
  have bill : 0 ≤ val dataE.fees F := by
    norm_num [dataE,F,List.getD]
  refine reject P F okE checkE0 bad bill ?_
  simp only [Fits,dataE,boxE0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hu,g0,g1]
def dataF : Data :=
  ⟨book 4 4 [(3,[0,2,3,1]),(2,[0,3,2,1]),(6,[1,3,2,0]),(5,[2,1,3,0]),(3,[2,3,0,1]),(1,[3,0,2,1]),(4,[3,2,1,0])],
    [[(8,0),(10,1),(13,2),(24,3),(11,4)]], 177, 28,
    [(24,0),(24,1),(24,2),(24,3)], [(528,0),(660,1),(858,2),(1584,3),(726,4)], [(6,0),(-6,1),(-24,2),(-24,3)]⟩

lemma okF : dataF.OK := by decide +kernel

def boxF0 : Cert :=
  ⟨8, 275, [(9,2),(8,1),(8,2),(8,3),(8,3)],
    [[(9,2),(-8,1)],[(1,1),(-1,2)],[(4,3),(-1,2)],[(9,2),(-25,3)]],
    [(17718104412518400,0,1),(2845445208567552,0,2),(491049239731200,0,3),(59509692453666816,1,2),(4699105667481600,1,3),(6557528353001472,2,3)]⟩

lemma checkF0 : boxF0.OK dataF := by decide +kernel

private lemma rowF (a b c d u : E) (s : ℝ) (hs : 0 ≤ s)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 9 * ‖c‖ - 8 * ‖b‖) (g1 : 0 ≤ ‖b‖ - ‖c‖)
    (g2 : 0 ≤ 4 * ‖d‖ - ‖c‖) (g3 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, s), (b, 0), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s] : List ℝ).getD i 0
  have bad : denies P F dataF.trips := by
    apply in_book (i:=4) (n:=4); exact h4
  have bill : 0 ≤ val dataF.fees F := by
    norm_num [dataF,F,List.getD] <;> linarith only [hs]
  refine reject P F okF checkF0 bad bill ?_
  simp only [Fits,dataF,boxF0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hu,g0,g1,g2,g3]
def dataG : Data :=
  ⟨book 3 3 [(6,[0,2,1]),(6,[1,2,0]),(5,[2,0,1]),(5,[2,1,0])],
    [[(7,0),(7,1),(11,2),(7,3)]], 234, 19,
    [(22,0),(22,1),(22,2)], [(224,0),(224,1),(352,2),(224,3)], [(-22,2)]⟩

lemma okG : dataG.OK := by decide +kernel

def boxG0 : Cert :=
  ⟨8, 1, [(9,2),(9,2),(8,2),(2,2)],
    [[(1,2)]],
    [(1264311336496,0,0)]⟩

lemma checkG0 : boxG0.OK dataG := by decide +kernel

private lemma rowG (a b c u : E) (s t : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (hrb : ‖b‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 4)
    (h3 : Over u [(a, s), (b, t), (c, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataG.trips := by
    apply in_book (i:=3) (n:=3); exact h3
  have bill : 0 ≤ val dataG.fees F := by
    norm_num [dataG,F,List.getD]
  refine reject P F okG checkG0 bad bill ?_
  simp only [Fits,dataG,boxG0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0]
def dataH : Data :=
  ⟨book 4 4 [(2,[0,2,3,1]),(3,[0,3,2,1]),(5,[1,2,3,0]),(3,[2,0,3,1]),(4,[2,3,1,0]),(2,[3,1,2,0]),(3,[3,2,0,1])],
    [[(4,0),(4,1),(6,2),(11,3),(5,4)]], 207, 8,
    [(22,0),(22,1),(22,2),(22,3)], [(120,0),(120,1),(180,2),(330,3),(150,4)], [(-22,2),(-22,3)]⟩

lemma okH : dataH.OK := by decide +kernel

def boxH0 : Cert :=
  ⟨8, 121, [(9,2),(9,2),(8,2),(8,3),(8,3)],
    [[(4,3),(-1,2)],[(9,2),(-25,3)]],
    [(2028846468971648,0,0),(1257975901730816,0,1),(37019737530368,1,1)]⟩

lemma checkH0 : boxH0.OK dataH := by decide +kernel

private lemma rowH (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = 9 * ‖c‖ / 8) (hrb : ‖b‖ = 9 * ‖c‖ / 8) (g0 : 0 ≤ 4 * ‖d‖ - ‖c‖)
    (g1 : 0 ≤ 9 * ‖c‖ - 25 * ‖d‖) (hu : ‖u‖ ≤ ‖d‖)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataH.trips := by
    apply in_book (i:=4) (n:=4); exact h4
  have bill : 0 ≤ val dataH.fees F := by
    norm_num [dataH,F,List.getD]
  refine reject P F okH checkH0 bad bill ?_
  simp only [Fits,dataH,boxH0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1]
def dataI : Data :=
  ⟨book 4 4 [(5,[0,2,3,1]),(5,[1,2,3,0]),(1,[2,3,0,1]),(6,[2,3,1,0]),(5,[3,0,2,1])],
    [[(6,0),(6,1),(8,2),(13,3),(6,4)]], 99, 7,
    [(22,0),(22,1),(22,2),(22,3)], [(234,0),(234,1),(312,2),(507,3),(234,4)], [(-22,2),(-22,3)]⟩

lemma okI : dataI.OK := by decide +kernel

def boxI0 : Cert :=
  ⟨10, 841, [(10,2),(10,2),(10,2),(10,3),(3,2)],
    [[(25,3),(-9,2)],[(13,2),(-20,3)]],
    [(165183113978608,0,0),(970362114361728,0,1),(59798408262912,1,1)]⟩

lemma checkI0 : boxI0.OK dataI := by decide +kernel

private lemma rowI (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 25 * ‖d‖ - 9 * ‖c‖)
    (g1 : 0 ≤ 13 * ‖c‖ - 20 * ‖d‖) (hu : ‖u‖ ≤ 3 * ‖c‖ / 10)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataI.trips := by
    apply in_book (i:=4) (n:=4); exact h4
  have bill : 0 ≤ val dataI.fees F := by
    norm_num [dataI,F,List.getD]
  refine reject P F okI checkI0 bad bill ?_
  simp only [Fits,dataI,boxI0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1]
def dataJ : Data :=
  ⟨book 4 4 [(7,[0,2,3,1]),(7,[1,2,3,0]),(11,[2,3,1,0]),(10,[3,0,2,1]),(1,[3,2,0,1])],
    [[(14,0),(14,1),(19,2),(20,3),(13,4)]], 1012, 119,
    [(36,0),(36,1),(36,2),(36,3)], [(1120,0),(1120,1),(1520,2),(1600,3),(1040,4)], [(-36,2),(-36,3)]⟩

lemma okJ : dataJ.OK := by decide +kernel

def boxJ0 : Cert :=
  ⟨50, 49, [(50,2),(50,2),(50,2),(50,3),(17,2)],
    [[(20,3),(-13,2)],[(1,2),(-1,3)]],
    [(1334265368960000,0,0),(863162333967040000,0,1),(1144572777449240000,1,1)]⟩

lemma checkJ0 : boxJ0.OK dataJ := by decide +kernel

private lemma rowJ (a b c d u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 20 * ‖d‖ - 13 * ‖c‖) (g1 : 0 ≤ ‖c‖ - ‖d‖)
    (hu : ‖u‖ ≤ 17 * ‖c‖ / 50)
    (h4 : Over u [(a, s), (b, t), (c, 0), (d, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataJ.trips := by
    apply in_book (i:=4) (n:=4); exact h4
  have bill : 0 ≤ val dataJ.fees F := by
    norm_num [dataJ,F,List.getD]
  refine reject P F okJ checkJ0 bad bill ?_
  simp only [Fits,dataJ,boxJ0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1]
def dataK : Data :=
  ⟨book 5 5 [(4,[0,4,2,3,1]),(1,[1,3,2,4,0]),(1,[1,3,4,2,0]),(2,[1,4,2,3,0]),(5,[2,0,3,4,1]),(1,[2,1,3,4,0]),(3,[3,2,4,0,1]),(2,[3,4,1,2,0]),(2,[4,2,1,3,0]),(3,[4,3,2,1,0])],
    [[(9,0),(9,1),(13,2),(20,3),(21,4),(10,5)]], 81, 14,
    [(24,0),(24,1),(24,2),(24,3),(24,4)], [(738,0),(738,1),(1066,2),(1640,3),(1722,4),(820,5)], [(-24,2),(-24,3),(-24,4)]⟩

lemma okK : dataK.OK := by decide +kernel

def boxK0 : Cert :=
  ⟨1, 35525, [(1,2),(1,2),(1,2),(1,3),(1,4),(1,4)],
    [[(25,3),(-9,2)],[(13,2),(-20,3)],[(10,4),(-3,2)],[(1,3),(-1,4)],[(11,2),(-25,4)]],
    [(608639807064576,0,1),(3494309966259840,0,3),(38065661248896,1,1),(10286512202264640,1,3),(1052343726815040,2,3),(2625981806613504,2,4)]⟩

lemma checkK0 : boxK0.OK dataK := by decide +kernel

def boxK1 : Cert :=
  ⟨25, 1421, [(25,2),(25,2),(25,2),(25,3),(25,4),(11,2)],
    [[(25,3),(-9,2)],[(13,2),(-20,3)],[(10,4),(-3,2)],[(1,3),(-1,4)],[(25,4),(-11,2)]],
    [(15323423328642240,0,1),(5673057190617600,0,2),(126247084185852000,1,3),(22994707300971840,1,4),(282841391149956000,2,3),(317925282461544000,3,4)]⟩

lemma checkK1 : boxK1.OK dataK := by decide +kernel

private lemma rowK (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 25 * ‖d‖ - 9 * ‖c‖)
    (g1 : 0 ≤ 13 * ‖c‖ - 20 * ‖d‖) (g2 : 0 ≤ 10 * ‖e‖ - 3 * ‖c‖) (g3 : 0 ≤ ‖d‖ - ‖e‖)
    (hu : ‖u‖ ≤ ‖e‖) (hcap : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataK.trips := by
    apply in_book (i:=5) (n:=5); exact h5
  have bill : 0 ≤ val dataK.fees F := by
    norm_num [dataK,F,List.getD]
  rcases le_total (25 * ‖e‖) (11 * ‖c‖) with side | side
  · refine reject P F okK checkK0 bad bill ?_
    simp only [Fits,dataK,boxK0,List.forall_mem_cons,List.forall_mem_nil,and_true]
    norm_num [Cert.image,radiiAt,P,List.getD]
    all_goals repeat' apply And.intro
    all_goals linarith only [hra,hrb,hu,hcap,side,g0,g1,g2,g3]
  · refine reject P F okK checkK1 bad bill ?_
    simp only [Fits,dataK,boxK1,List.forall_mem_cons,List.forall_mem_nil,and_true]
    norm_num [Cert.image,radiiAt,P,List.getD]
    all_goals repeat' apply And.intro
    all_goals linarith only [hra,hrb,hu,hcap,side,g0,g1,g2,g3]
def dataL : Data :=
  ⟨book 5 5 [(10,[0,4,3,2,1]),(6,[1,3,4,2,0]),(4,[1,4,2,3,0]),(11,[2,0,3,4,1]),(4,[2,4,3,1,0]),(2,[3,1,4,2,0]),(3,[3,2,1,4,0]),(10,[3,2,4,0,1]),(3,[4,1,3,2,0]),(7,[4,2,1,3,0]),(2,[4,3,2,1,0])],
    [[(29,0),(29,1),(40,2),(41,3),(61,4),(28,5)]], 378, 79,
    [(62,0),(62,1),(62,2),(62,3),(62,4)], [(6612,0),(6612,1),(9120,2),(9348,3),(13908,4),(6384,5)], [(-62,2),(-62,3),(-62,4)]⟩

lemma okL : dataL.OK := by decide +kernel

def boxL0 : Cert :=
  ⟨1, 81375, [(1,2),(1,2),(1,2),(1,3),(1,4),(1,4)],
    [[(20,3),(-13,2)],[(1,2),(-1,3)],[(50,4),(-17,2)],[(13,2),(-20,4)],[(11,2),(-25,4)]],
    [(1159741893091168275,0,1),(343474368659373,0,3),(12339148647784535,1,3),(440374386034453100,1,4),(826749870491253,2,3),(44825246713065690,2,4)]⟩

lemma checkL0 : boxL0.OK dataL := by decide +kernel

def boxL1 : Cert :=
  ⟨25, 868, [(25,2),(25,2),(25,2),(25,3),(25,4),(11,2)],
    [[(20,3),(-13,2)],[(1,2),(-1,3)],[(50,4),(-17,2)],[(13,2),(-20,4)],[(25,4),(-11,2)]],
    [(7731612620607788500,0,1),(807818931959019,0,2),(151313048665151282,0,4),(46786481776924000,1,2),(7371061690830803,2,3),(481541661442649934,3,4)]⟩

lemma checkL1 : boxL1.OK dataL := by decide +kernel

private lemma rowL (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ 20 * ‖d‖ - 13 * ‖c‖) (g1 : 0 ≤ ‖c‖ - ‖d‖)
    (g2 : 0 ≤ 50 * ‖e‖ - 17 * ‖c‖) (g3 : 0 ≤ 13 * ‖c‖ - 20 * ‖e‖) (hu : ‖u‖ ≤ ‖e‖)
    (hcap : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataL.trips := by
    apply in_book (i:=5) (n:=5); exact h5
  have bill : 0 ≤ val dataL.fees F := by
    norm_num [dataL,F,List.getD]
  rcases le_total (25 * ‖e‖) (11 * ‖c‖) with side | side
  · refine reject P F okL checkL0 bad bill ?_
    simp only [Fits,dataL,boxL0,List.forall_mem_cons,List.forall_mem_nil,and_true]
    norm_num [Cert.image,radiiAt,P,List.getD]
    all_goals repeat' apply And.intro
    all_goals linarith only [hra,hrb,hu,hcap,side,g0,g1,g2,g3]
  · refine reject P F okL checkL1 bad bill ?_
    simp only [Fits,dataL,boxL1,List.forall_mem_cons,List.forall_mem_nil,and_true]
    norm_num [Cert.image,radiiAt,P,List.getD]
    all_goals repeat' apply And.intro
    all_goals linarith only [hra,hrb,hu,hcap,side,g0,g1,g2,g3]
def dataM : Data :=
  ⟨book 5 5 [(1,[0,3,4,2,1]),(5,[0,4,2,3,1]),(4,[1,3,2,4,0]),(1,[1,3,4,2,0]),(1,[1,4,2,3,0]),(8,[2,0,3,4,1]),(4,[3,2,4,0,1]),(4,[3,4,1,2,0]),(3,[4,2,1,3,0]),(5,[4,3,2,1,0])],
    [[(17,0),(17,1),(23,2),(24,3),(26,4),(15,5)]], 70, 13,
    [(36,0),(36,1),(36,2),(36,3),(36,4)], [(2074,0),(2074,1),(2806,2),(2928,3),(3172,4),(1830,5)], [(-36,2),(-36,3),(-36,4)]⟩

lemma okM : dataM.OK := by decide +kernel

def boxM0 : Cert :=
  ⟨2, 49, [(2,2),(2,2),(2,2),(2,3),(2,4),(1,2)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(20,4),(-13,2)]],
    [(258074761471232,0,0),(3849120205042432,0,1),(296933344357120,0,2),(316727180633408,1,1),(210439825874560,1,2),(707457684800,2,2)]⟩

lemma checkM0 : boxM0.OK dataM := by decide +kernel

private lemma rowM (a b c d e u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ 20 * ‖e‖ - 13 * ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 2)
    (h5 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataM.trips := by
    apply in_book (i:=5) (n:=5); exact h5
  have bill : 0 ≤ val dataM.fees F := by
    norm_num [dataM,F,List.getD]
  refine reject P F okM checkM0 bad bill ?_
  simp only [Fits,dataM,boxM0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2]
def dataN : Data :=
  ⟨book 6 6 [(3,[0,2,5,3,4,1]),(3,[0,3,2,4,5,1]),(5,[0,5,3,2,4,1]),(4,[1,3,2,5,4,0]),(7,[1,5,3,4,2,0]),(6,[2,3,5,1,4,0]),(6,[2,4,5,0,3,1]),(3,[2,5,4,3,0,1]),(5,[3,2,0,5,4,1]),(3,[3,4,0,5,2,1]),(7,[3,5,4,0,2,1]),(3,[4,0,3,2,5,1]),(5,[4,1,2,5,3,0]),(5,[4,3,2,1,5,0]),(12,[5,2,4,3,1,0]),(1,[5,4,0,3,2,1])],
    [[(12,0),(12,1),(16,2),(19,3),(25,4),(25,5),(12,6)]], 227, 6,
    [(78,0),(78,1),(78,2),(78,3),(78,4),(78,5)], [(1452,0),(1452,1),(1936,2),(2299,3),(3025,4),(3025,5),(1452,6)], [(-78,2),(-78,3),(-78,4),(-78,5)]⟩

lemma okN : dataN.OK := by decide +kernel

def boxN0 : Cert :=
  ⟨25, 7, [(25,2),(25,2),(25,2),(25,3),(25,4),(25,5),(11,2)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(1,4),(-1,5)],[(13,2),(-20,4)],[(25,5),(-11,2)]],
    [(4473612636220000,0,0),(204490119636460000,0,1),(225071806442328000,0,2),(11367702078155000,0,4),(7625903509945000,1,1),(107691161845168000,1,2),(9546783015045000,1,4),(8221311007753600,2,3),(10579659139611800,2,4),(452163234190000,3,4)]⟩

lemma checkN0 : boxN0.OK dataN := by decide +kernel

private lemma rowN (a b c d e f u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ 13 * ‖c‖ - 20 * ‖e‖) (g4 : 0 ≤ 25 * ‖f‖ - 11 * ‖c‖)
    (hu : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,f,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataN.trips := by
    apply in_book (i:=6) (n:=6); exact h6
  have bill : 0 ≤ val dataN.fees F := by
    norm_num [dataN,F,List.getD]
  refine reject P F okN checkN0 bad bill ?_
  simp only [Fits,dataN,boxN0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2,g3,g4]
def dataO : Data :=
  ⟨book 6 6 [(3,[0,2,5,3,4,1]),(3,[0,3,2,4,5,1]),(2,[1,2,5,4,3,0]),(1,[1,3,2,5,4,0]),(3,[1,4,2,3,5,0]),(4,[2,3,5,4,1,0]),(4,[2,4,3,1,5,0]),(3,[3,2,0,5,4,1]),(1,[3,4,5,1,2,0]),(3,[3,5,0,4,2,1]),(1,[3,5,4,2,0,1]),(5,[4,0,3,2,5,1]),(3,[4,5,2,1,3,0]),(4,[5,2,4,3,1,0]),(4,[5,3,4,0,2,1])],
    [[(9,0),(9,1),(12,2),(13,3),(15,4),(16,5),(8,6)]], 176, 7,
    [(44,0),(44,1),(44,2),(44,3),(44,4),(44,5)], [(738,0),(738,1),(984,2),(1066,3),(1230,4),(1312,5),(656,6)], [(-44,2),(-44,3),(-44,4),(-44,5)]⟩

lemma okO : dataO.OK := by decide +kernel

def boxO0 : Cert :=
  ⟨25, 1, [(25,2),(25,2),(25,2),(25,3),(25,4),(25,5),(11,2)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(1,4),(-1,5)],[(2,5),(-1,2)]],
    [(829098186070000,0,0),(12505122724600000,0,1),(19744049077060000,0,2),(12589487714760000,0,3),(1855520447000000,1,1),(14760959063400000,1,2),(12003438616400000,1,3),(1280934524870000,2,2),(7809389518040000,2,3),(452835104920000,3,3)]⟩

lemma checkO0 : boxO0.OK dataO := by decide +kernel

private lemma rowO (a b c d e f u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ 2 * ‖f‖ - ‖c‖) (hu : ‖u‖ ≤ 11 * ‖c‖ / 25)
    (h6 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,f,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataO.trips := by
    apply in_book (i:=6) (n:=6); exact h6
  have bill : 0 ≤ val dataO.fees F := by
    norm_num [dataO,F,List.getD]
  refine reject P F okO checkO0 bad bill ?_
  simp only [Fits,dataO,boxO0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2,g3]
def dataP : Data :=
  ⟨book 7 7 [(4,[0,6,2,4,5,3,1]),(11,[0,6,4,3,2,5,1]),(4,[1,3,5,2,6,4,0]),(1,[1,4,2,3,5,6,0]),(10,[1,6,5,4,3,2,0]),(8,[2,4,6,1,5,3,0]),(2,[2,5,3,4,0,6,1]),(10,[2,5,6,3,0,4,1]),(2,[3,2,1,5,4,6,0]),(4,[3,5,6,1,4,2,0]),(14,[3,6,2,4,5,0,1]),(7,[4,3,1,2,6,5,0]),(4,[4,5,2,3,0,6,1]),(3,[4,6,2,0,5,3,1]),(6,[4,6,3,5,2,1,0]),(7,[5,1,4,3,6,2,0]),(7,[5,2,0,6,4,3,1]),(2,[5,3,2,6,4,1,0]),(3,[5,6,1,3,2,4,0]),(3,[6,2,3,1,5,4,0]),(7,[6,3,2,1,4,5,0]),(9,[6,5,3,0,4,2,1])],
    [[(42,0),(42,1),(57,2),(64,3),(71,4),(78,5),(85,6),(40,7)]], 278, 33,
    [(128,0),(128,1),(128,2),(128,3),(128,4),(128,5),(128,6)], [(20118,0),(20118,1),(27303,2),(30656,3),(34009,4),(37362,5),(40715,6),(19160,7)], [(-128,2),(-128,3),(-128,4),(-128,5),(-128,6)]⟩

lemma okP : dataP.OK := by decide +kernel

def boxP0 : Cert :=
  ⟨20, 49, [(20,2),(20,2),(20,2),(20,3),(20,4),(20,5),(20,6),(9,2)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(1,4),(-1,5)],[(1,5),(-1,6)],[(25,6),(-11,2)]],
    [(141403007069619200,0,0),(14562688036979148800,0,1),(25971597339819059200,0,2),(34509533922658969600,0,3),(1607059911419955200,0,4),(101489365370700800,1,1),(16379979264503654400,1,2),(29686007078265907200,1,3),(1604842486881126400,1,4),(131711594594124800,2,2),(18337542233872844800,2,3),(1341627542342297600,2,4),(232069694739891200,3,3),(817415077803468800,3,4),(644101865292800,4,4)]⟩

lemma checkP0 : boxP0.OK dataP := by decide +kernel

private lemma rowP (a b c d e f g u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ 25 * ‖g‖ - 11 * ‖c‖)
    (hu : ‖u‖ ≤ 9 * ‖c‖ / 20)
    (h7 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,f,g,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataP.trips := by
    apply in_book (i:=7) (n:=7); exact h7
  have bill : 0 ≤ val dataP.fees F := by
    norm_num [dataP,F,List.getD]
  refine reject P F okP checkP0 bad bill ?_
  simp only [Fits,dataP,boxP0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2,g3,g4]
def dataQ : Data :=
  ⟨book 8 8 [(6,[0,2,4,6,7,5,3,1]),(5,[0,3,4,7,2,5,6,1]),(7,[1,2,6,5,7,3,4,0]),(3,[1,6,4,2,7,5,3,0]),(1,[1,7,6,4,3,2,5,0]),(7,[2,1,6,7,5,4,3,0]),(4,[2,3,6,0,4,7,5,1]),(4,[2,6,3,5,7,1,4,0]),(3,[3,2,6,5,4,7,1,0]),(4,[3,7,2,6,0,5,4,1]),(8,[3,7,6,4,0,2,5,1]),(1,[4,1,2,5,7,6,3,0]),(7,[4,1,3,6,5,2,7,0]),(2,[4,2,3,5,6,0,7,1]),(2,[4,3,6,7,2,0,5,1]),(3,[4,6,7,3,2,5,0,1]),(3,[5,1,3,4,2,7,6,0]),(8,[5,3,6,4,7,2,1,0]),(4,[5,4,7,0,3,2,6,1]),(6,[6,0,2,5,4,3,7,1]),(7,[6,2,4,7,1,3,5,0]),(1,[6,5,1,4,7,3,2,0]),(1,[6,7,2,3,5,4,0,1]),(3,[7,0,3,2,6,4,5,1]),(7,[7,0,5,6,3,2,4,1]),(4,[7,3,2,4,5,1,6,0]),(1,[7,4,3,5,2,6,0,1])],
    [[(34,0),(34,1),(45,2),(50,3),(55,4),(60,5),(65,6),(67,7),(31,8)]], 341, 35,
    [(112,0),(112,1),(112,2),(112,3),(112,4),(112,5),(112,6),(112,7)], [(14994,0),(14994,1),(19845,2),(22050,3),(24255,4),(26460,5),(28665,6),(29547,7),(13671,8)], [(-112,2),(-112,3),(-112,4),(-112,5),(-112,6),(-112,7)]⟩

lemma okQ : dataQ.OK := by decide +kernel

def boxQ0 : Cert :=
  ⟨2, 121, [(2,2),(2,2),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(1,2)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(1,4),(-1,5)],[(1,5),(-1,6)],[(1,6),(-1,7)],[(20,7),(-9,2)]],
    [(3346362641664000,0,0),(323826427452057600,0,1),(581409253620787200,0,2),(779441203789516800,0,3),(917922277958246400,0,4),(51629150086348800,0,5),(4363126162088960,1,1),(361919241196298240,1,2),(655561354068418560,1,3),(889652590940538880,1,4),(54996173870632960,1,5),(5046974385904640,2,2),(399346224347320320,2,3),(729047623922831360,2,4),(51746433654917120,2,5),(5397907313111040,3,3),(436107376905123840,3,4),(41879929439201280,3,5),(5415924943708160,4,4),(25396661223485440,4,5),(156667185194240,5,5)]⟩

lemma checkQ0 : boxQ0.OK dataQ := by decide +kernel

private lemma rowQ (a b c d e f g h u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ ‖g‖ - ‖h‖)
    (g5 : 0 ≤ 20 * ‖h‖ - 9 * ‖c‖) (hu : ‖u‖ ≤ ‖c‖ / 2)
    (h8 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,f,g,h,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataQ.trips := by
    apply in_book (i:=8) (n:=8); exact h8
  have bill : 0 ≤ val dataQ.fees F := by
    norm_num [dataQ,F,List.getD]
  refine reject P F okQ checkQ0 bad bill ?_
  simp only [Fits,dataQ,boxQ0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2,g3,g4,g5]
def dataR : Data :=
  ⟨book 9 9 [(2,[0,3,7,2,8,5,6,4,1]),(4,[0,4,6,3,5,2,8,7,1]),(5,[0,6,2,5,4,7,8,3,1]),(3,[1,3,8,2,7,6,4,5,0]),(3,[1,4,2,6,5,7,3,8,0]),(5,[1,7,2,3,4,8,5,6,0]),(2,[2,1,4,5,8,7,6,3,0]),(3,[2,4,5,3,7,1,8,6,0]),(5,[2,5,4,7,3,6,0,8,1]),(4,[2,6,4,3,5,8,1,7,0]),(2,[3,2,7,0,4,8,6,5,1]),(2,[3,4,2,8,0,5,6,7,1]),(9,[3,5,8,7,4,6,1,2,0]),(1,[3,6,2,8,5,4,1,7,0]),(10,[4,2,7,5,1,6,3,8,0]),(3,[4,3,2,5,7,6,8,1,0]),(1,[4,8,2,6,5,3,7,0,1]),(6,[5,1,8,4,2,6,3,7,0]),(6,[5,2,8,6,7,4,1,3,0]),(3,[5,7,3,2,6,4,8,0,1]),(7,[6,7,2,8,3,5,4,0,1]),(1,[6,7,4,8,3,2,5,0,1]),(6,[6,8,4,3,7,5,0,2,1]),(1,[6,8,5,1,2,3,7,4,0]),(3,[7,1,2,5,6,4,8,3,0]),(1,[7,5,3,4,8,2,1,6,0]),(3,[7,5,8,4,2,6,0,3,1]),(8,[7,8,6,5,0,2,3,4,1]),(1,[8,1,3,7,2,6,5,4,0]),(1,[8,2,5,1,4,3,7,6,0]),(3,[8,2,6,3,0,4,7,5,1]),(5,[8,5,6,7,0,4,2,3,1]),(2,[8,6,2,7,4,3,5,0,1]),(3,[8,7,0,3,2,5,4,6,1])],
    [[(21,0),(21,1),(28,2),(28,3),(30,4),(32,5),(32,6),(32,7),(32,8),(15,9)]], 343, 9,
    [(124,0),(124,1),(124,2),(124,3),(124,4),(124,5),(124,6),(124,7),(124,8)], [(5691,0),(5691,1),(7588,2),(7588,3),(8130,4),(8672,5),(8672,6),(8672,7),(8672,8),(4065,9)], [(-124,2),(-124,3),(-124,4),(-124,5),(-124,6),(-124,7),(-124,8)]⟩

lemma okR : dataR.OK := by decide +kernel

def boxR0 : Cert :=
  ⟨1, 1, [(1,2),(1,2),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,8)],
    [[(1,2),(-1,3)],[(1,3),(-1,4)],[(1,4),(-1,5)],[(1,5),(-1,6)],[(1,6),(-1,7)],[(1,7),(-1,8)],[(2,8),(-1,2)]],
    [(12004501047296,0,0),(250646168935808,0,1),(440102135777024,0,2),(592376902618240,0,3),(744651669459456,0,4),(896926436300672,0,5),(385171101570944,0,6),(9505516506896,1,1),(270731497091776,1,2),(485270761169760,1,3),(699810025247744,1,4),(914349289325728,1,5),(425014776701856,1,6),(13499229203264,2,2),(303802219721280,2,3),(580605981036032,2,4),(857409742350784,2,5),(427677251832768,2,6),(23985639136400,3,3),(387039536824320,3,4),(726107795375840,3,5),(393158526963680,3,6),(96736546306304,4,4),(594805848400896,4,5),(358639802094592,4,6),(231751950712976,5,5),(324121077225504,5,6),(2685838089104,6,6)]⟩

lemma checkR0 : boxR0.OK dataR := by decide +kernel

private lemma rowR (a b c d e f g h i u : E) (s t : ℝ)
    (hra : ‖a‖ = ‖c‖) (hrb : ‖b‖ = ‖c‖) (g0 : 0 ≤ ‖c‖ - ‖d‖) (g1 : 0 ≤ ‖d‖ - ‖e‖)
    (g2 : 0 ≤ ‖e‖ - ‖f‖) (g3 : 0 ≤ ‖f‖ - ‖g‖) (g4 : 0 ≤ ‖g‖ - ‖h‖) (g5 : 0 ≤ ‖h‖ - ‖i‖)
    (g6 : 0 ≤ 2 * ‖i‖ - ‖c‖) (hu : ‖u‖ ≤ ‖i‖)
    (h9 : Over u [(a, s), (b, t), (c, 0), (d, 0), (e, 0), (f, 0), (g, 0), (h, 0), (i, 0)]) : False := by
  let P : ℕ → E := fun idx => [a,b,c,d,e,f,g,h,i,u].getD idx 0
  let F : ℕ → ℝ := fun i => ([s,t] : List ℝ).getD i 0
  have bad : denies P F dataR.trips := by
    apply in_book (i:=9) (n:=9); exact h9
  have bill : 0 ≤ val dataR.fees F := by
    norm_num [dataR,F,List.getD]
  refine reject P F okR checkR0 bad bill ?_
  simp only [Fits,dataR,boxR0,List.forall_mem_cons,List.forall_mem_nil,and_true]
  norm_num [Cert.image,radiiAt,P,List.getD]
  all_goals repeat' apply And.intro
  all_goals linarith only [hra,hrb,hu,g0,g1,g2,g3,g4,g5,g6]

end
end Estimate

open Estimate (rowA rowB rowC rowD rowE rowF rowG rowH rowI rowJ rowK rowL rowM rowN rowO rowP rowQ rowR)


/- If a list is a counterexample, each available block has an incoming
point for which every order fails. No relation between the different
incoming points is needed apart from their individual radius bounds. -/

private def Denied (l : List E) (r : E) : Prop :=
  ∃ u : E, ‖u‖ ≤ ‖r‖ ∧ Fails u l

private lemma smallFourth (a b c d e : E)
    (hab : ‖b‖ ≤ ‖a‖) (hbc : ‖c‖ ≤ ‖b‖) (hde : ‖e‖ ≤ ‖d‖)
    (hd : 25 * ‖d‖ ≤ 9 * ‖c‖)
    (bad3 : Denied [a, b, c] d) (bad4 : 0 < ‖d‖ → Denied [a, b, c, d] e) : False := by
  obtain ⟨u, hu, h3⟩ := bad3
  have nc := norm_nonneg c
  have start : 2 * ‖c‖ ≤ ‖a‖ + ‖b‖ := by linarith only [hab, hbc]
  by_cases ha : 8 * ‖a‖ ≤ 9 * ‖c‖
  · have g0 := sub_nonneg.mpr ha
    have g1 := sub_nonneg.mpr hab
    have g2 := sub_nonneg.mpr hbc
    have t3 := moveTwo (stayPut a) (stayPut b) h3 start
    by_cases hA : 200 * ‖d‖ ≤ 47 * ‖c‖
    · exact rowA a b c u g0 g1 g2 nc (by linarith only [hu, hA]) t3
    obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hA])
    have t4 := moveTwo (stayPut a) (stayPut b) h4 start
    by_cases hB : 100 * ‖d‖ ≤ 27 * ‖c‖
    · exact rowB a b c d u v g0 g1 g2 (by linarith only [hA]) (sub_nonneg.mpr hB)
        hu (hv.trans hde) t3 t4
    by_cases hC : 200 * ‖d‖ ≤ 63 * ‖c‖
    · exact rowC a b c d u v g0 g1 g2 (by linarith only [hB]) (sub_nonneg.mpr hC)
        hu (hv.trans hde) t3 t4
    exact rowD a b c d v g0 g1 g2 (by linarith only [hC]) (sub_nonneg.mpr hd)
      (hv.trans hde) t4
  have hax : 9 * ‖c‖ / 8 ≤ ‖a‖ := by linarith only [ha]
  obtain ⟨x, hx, mx⟩ := contractTo a (9 * ‖c‖ / 8) (by positivity) hax
  have left : 2 * ‖c‖ ≤ ‖x‖ + ‖b‖ := by linarith only [hx, hbc, nc]
  by_cases hb : 8 * ‖b‖ ≤ 9 * ‖c‖
  · have g0 := sub_nonneg.mpr hb
    have g1 := sub_nonneg.mpr hbc
    by_cases hE : 4 * ‖d‖ ≤ ‖c‖
    · exact rowE x b c u _ hx g0 g1 (by linarith only [hu, hE])
        (moveTwo mx (stayPut b) h3 left)
    obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hE])
    exact rowF x b c d v _ (sub_nonneg.mpr hax) hx g0 g1 (by linarith only [hE])
      (sub_nonneg.mpr hd) (hv.trans hde) (moveTwo mx (stayPut b) h4 left)
  obtain ⟨y, hy, my⟩ := contractTo b (9 * ‖c‖ / 8) (by positivity) (by linarith only [hb])
  have both : 2 * ‖c‖ ≤ ‖x‖ + ‖y‖ := by linarith only [hx, hy, nc]
  by_cases hG : 4 * ‖d‖ ≤ ‖c‖
  · exact rowG x y c u _ _ hx hy nc (by linarith only [hu, hG]) (moveTwo mx my h3 both)
  obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [nc, hG])
  exact rowH x y c d v _ _ hx hy (by linarith only [hG]) (sub_nonneg.mpr hd)
    (hv.trans hde) (moveTwo mx my h4 both)

private lemma largeFourth (x y c d e f g h i : E)
    (hxy : ‖y‖ ≤ ‖x‖) (hyc : ‖c‖ ≤ ‖y‖) (hcd : ‖d‖ ≤ ‖c‖)
    (hde : ‖e‖ ≤ ‖d‖) (hef : ‖f‖ ≤ ‖e‖) (hfg : ‖g‖ ≤ ‖f‖)
    (hgh : ‖h‖ ≤ ‖g‖) (hhi : ‖i‖ ≤ ‖h‖)
    (hd : 9 * ‖c‖ < 25 * ‖d‖)
    (bad4 : 0 < ‖d‖ → Denied [x, y, c, d] e)
    (bad5 : 0 < ‖e‖ → Denied [x, y, c, d, e] f)
    (bad6 : 0 < ‖f‖ → Denied [x, y, c, d, e, f] g)
    (bad7 : 0 < ‖g‖ → Denied [x, y, c, d, e, f, g] h)
    (bad8 : 0 < ‖h‖ → Denied [x, y, c, d, e, f, g, h] i)
    (bad9 : 0 < ‖i‖ → Denied [x, y, c, d, e, f, g, h, i] i) : False := by
  have nc := norm_nonneg c
  obtain ⟨a, ha, ma⟩ := contractTo x ‖c‖ nc (hyc.trans hxy)
  obtain ⟨b, hb, mb⟩ := contractTo y ‖c‖ nc hyc
  have both : 2 * ‖c‖ ≤ ‖a‖ + ‖b‖ := by linarith only [ha, hb]
  have cd := sub_nonneg.mpr hcd
  have de := sub_nonneg.mpr hde
  have ef := sub_nonneg.mpr hef
  have fg := sub_nonneg.mpr hfg
  have gh := sub_nonneg.mpr hgh
  have hi := sub_nonneg.mpr hhi
  by_cases many : 11 * ‖c‖ < 25 * ‖g‖
  · by_cases hP : 20 * ‖h‖ ≤ 9 * ‖c‖
    · obtain ⟨u, hu, h7⟩ := bad7 (by linarith only [many, nc])
      exact rowP a b c d e f g u _ _ ha hb cd de ef fg (by linarith only [many])
        (by linarith only [hu, hP]) (moveTwo ma mb h7 both)
    by_cases hQ : 2 * ‖i‖ ≤ ‖c‖
    · obtain ⟨u, hu, h8⟩ := bad8 (by linarith only [hP, nc])
      exact rowQ a b c d e f g h u _ _ ha hb cd de ef fg gh (by linarith only [hP])
        (by linarith only [hu, hQ]) (moveTwo ma mb h8 both)
    obtain ⟨u, hu, h9⟩ := bad9 (by linarith only [hQ, nc])
    exact rowR a b c d e f g h i u _ _ ha hb cd de ef fg gh hi (by linarith only [hQ])
      hu (moveTwo ma mb h9 both)
  obtain ⟨v, hv, h4⟩ := bad4 (by linarith only [hd, nc])
  have t4 := moveTwo ma mb h4 both
  by_cases small : 10 * ‖e‖ ≤ 3 * ‖c‖
  · by_cases hI : 20 * ‖d‖ ≤ 13 * ‖c‖
    · exact rowI a b c d v _ _ ha hb (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hI)
        (by linarith only [hv, small]) t4
    exact rowJ a b c d v _ _ ha hb (by linarith only [hI]) cd
      (by linarith only [hv, small, nc]) t4
  obtain ⟨u, hu, h5⟩ := bad5 (by linarith only [small, nc])
  have t5 := moveTwo ma mb h5 both
  by_cases mid : 20 * ‖e‖ ≤ 13 * ‖c‖
  · by_cases hkl : 25 * ‖f‖ ≤ 11 * ‖c‖
    · have cap : ‖u‖ ≤ 11 * ‖c‖ / 25 := by linarith only [hu, hkl]
      by_cases hK : 20 * ‖d‖ ≤ 13 * ‖c‖
      · exact rowK a b c d e u _ _ ha hb (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hK)
          (by linarith only [small]) de (hu.trans hef) cap t5
      by_cases hJ : 50 * ‖e‖ ≤ 17 * ‖c‖
      · exact rowJ a b c d v _ _ ha hb (by linarith only [hK]) cd
          (by linarith only [hv, hJ]) t4
      exact rowL a b c d e u _ _ ha hb (by linarith only [hK]) cd (by linarith only [hJ])
        (sub_nonneg.mpr mid) (hu.trans hef) cap t5
    obtain ⟨w, hw, h6⟩ := bad6 (by linarith only [hkl, nc])
    exact rowN a b c d e f w _ _ ha hb cd de ef (sub_nonneg.mpr mid) (by linarith only [hkl])
      (by linarith only [hw, many]) (moveTwo ma mb h6 both)
  by_cases hM : 2 * ‖f‖ ≤ ‖c‖
  · exact rowM a b c d e u _ _ ha hb cd de (by linarith only [mid])
      (by linarith only [hu, hM]) t5
  obtain ⟨w, hw, h6⟩ := bad6 (by linarith only [hM, nc])
  exact rowO a b c d e f w _ _ ha hb cd de ef (by linarith only [hM])
    (by linarith only [hw, many]) (moveTwo ma mb h6 both)

/- The induction uses one path on each smaller list. Its last label
supplies the incoming point. On an empty list this is the origin. -/

private noncomputable def pathBudget (l : List E) : ℝ :=
  3 / 2 * radii l - radii (l.drop 2) / 10000

private def Affordable (l : List E) : Prop :=
  ∃ w : List E, w.Perm l ∧ route 0 w ≤ pathBudget l

private lemma radiiAppend (l w : List E) : radii (l ++ w) = radii l + radii w := by
  simp only [radii, List.map_append, List.sum_append]

private lemma firstTwo (v : E) (l : List E) (h : ∀ x ∈ l, ‖x‖ ≤ ‖v‖) :
    radii l ≤ 2 * ‖v‖ + radii (l.drop 2) := by
  cases l with
  | nil =>
    simp only [radii, List.drop_nil, List.map_nil, List.sum_nil]
    linarith only [norm_nonneg v]
  | cons x t =>
    have hx := h x (by simp)
    cases t with
    | nil =>
      change radii [x] ≤ 2 * ‖v‖ + radii ([] : List E)
      simp only [radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith only [hx, norm_nonneg v]
    | cons y t =>
      have hy := h y (by simp)
      change radii (x :: y :: t) ≤ 2 * ‖v‖ + radii t
      simp only [radii, List.map_cons, List.sum_cons]
      linarith only [hx, hy]

private lemma splitCredit (s t : List E) (hl : 3 ≤ s.length)
    (hs : (s ++ t).Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) :
    radii ((s ++ t).drop 2) ≤ credit s + radii (t.drop 2) := by
  cases s with
  | nil => simp at hl
  | cons a s =>
    cases s with
    | nil => simp at hl
    | cons b s =>
      cases s with
      | nil => simp at hl
      | cons c l =>
        have ht : ∀ x ∈ t, ‖x‖ ≤ ‖c‖ := by
          intro x hx
          have h : (c :: (l ++ t)).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := hs.tail.tail
          exact (List.pairwise_cons.mp h).1 x (List.mem_append_right l hx)
        change radii ((c :: l) ++ t) ≤ 2 * ‖c‖ + radii (c :: l) + radii (t.drop 2)
        rw [radiiAppend]
        linarith only [firstTwo c t ht]

private def finishAt : E → List E → E
  | b, [] => b
  | _, x :: l => finishAt x l

private lemma routeAppend (x : E) (l w : List E) :
    route x (l ++ w) = route x l + route (finishAt x l) w := by
  induction l generalizing x with
  | nil => simp [route, finishAt]
  | cons y l ih => simp only [List.cons_append, route, finishAt, ih, add_assoc]

private lemma finishMem (x : E) (l : List E) : finishAt x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [finishAt]
  | cons y l ih => exact List.mem_cons_of_mem x (ih y)

private lemma tailRadius {t w : List E}
    (hs : t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) (hw : w.Perm t) :
    ‖finishAt 0 w‖ ≤ ‖t.headD 0‖ := by
  have hm := (hw.cons (0 : E)).mem_iff.mp (finishMem 0 w)
  rcases List.mem_cons.mp hm with hz | hz
  · rw [hz, norm_zero]
    exact norm_nonneg _
  cases t with
  | nil => simp at hz
  | cons x l =>
    rw [List.headD_cons]
    rcases List.mem_cons.mp hz with he | he
    · exact le_of_eq (congrArg (fun z : E => ‖z‖) he)
    · exact (List.pairwise_cons.mp hs).1 _ he

private def sampleAt (l : List E) (k : ℕ) : E := l.getD k 0

private lemma sampleHead (l : List E) (k : ℕ) :
    sampleAt l k = (l.drop k).headD 0 := by
  simp only [sampleAt, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

private lemma sampleOrder {l : List E} (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) (k : ℕ) :
    ‖sampleAt l (k + 1)‖ ≤ ‖sampleAt l k‖ := by
  rw [sampleHead, sampleHead, List.drop_add_one_eq_tail_drop]
  have h : (l.drop k).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := hs.drop
  generalize l.drop k = t at h ⊢
  cases t with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t => exact (List.pairwise_cons.mp h).1 b (by simp)

private lemma actualLabel {l : List E} {k : ℕ} (h : 0 < ‖sampleAt l k‖) :
    k + 1 ≤ l.length := by
  by_contra ht
  have hh : l.length ≤ k := by omega
  rw [sampleAt, List.getD_eq_default l 0 hh, norm_zero] at h
  exact (lt_irrefl _ h)

private lemma takeSamples (l : List E) (k : ℕ) :
    k ≤ l.length → l.take k = (List.range k).map (sampleAt l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    have hk : k < l.length := h
    rw [List.take_succ_eq_append_getElem hk, List.range_succ, List.map_append, ih hk.le]
    have he : sampleAt l k = l[k] := List.getD_eq_getElem l 0 hk
    rw [List.map_cons, List.map_nil, he]

private lemma denial {l : List E} (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖))
    (hf : ∀ w : List E, w.Perm l → pathBudget l < route 0 w)
    (ih : ∀ t : List E, t.length < l.length →
      t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable t)
    (k : ℕ) (hk : 3 ≤ k) (hl : k ≤ l.length) :
    Denied ((List.range k).map (sampleAt l)) (sampleAt l k) := by
  have ht : (l.drop k).length < l.length := by rw [List.length_drop]; omega
  obtain ⟨w, hw, hc⟩ := ih (l.drop k) ht hs.drop
  rw [← takeSamples l k hl, sampleHead]
  refine ⟨finishAt 0 w, tailRadius hs.drop hw, ?_⟩
  intro z hz
  have hperm := (hw.append hz).trans List.perm_append_comm
  rw [List.take_append_drop] at hperm
  have bad := hf (w ++ z) hperm
  rw [routeAppend] at bad
  have hr := radiiAppend (l.take k) (l.drop k)
  have hd := splitCredit (l.take k) (l.drop k) (by rwa [List.length_take_of_le hl])
    (by rwa [List.take_append_drop])
  rw [List.take_append_drop] at hr hd
  unfold pathBudget at bad hc
  linarith only [bad, hc, hr, hd]

private lemma longerPath (l : List E) (hl : 3 ≤ l.length)
    (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖))
    (ih : ∀ t : List E, t.length < l.length →
      t.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable t) :
    Affordable l := by
  by_contra hn
  have hf : ∀ w : List E, w.Perm l → pathBudget l < route 0 w := by
    intro w hw
    exact lt_of_not_ge (fun h => hn ⟨w, hw, h⟩)
  let x := sampleAt l
  have step := denial hs hf ih
  have ord := sampleOrder hs
  have d3 : Denied [x 0, x 1, x 2] (x 3) := step 3 (by decide) hl
  have d4 : 0 < ‖x 3‖ → Denied [x 0, x 1, x 2, x 3] (x 4) :=
    fun h => step 4 (by decide) (actualLabel (l := l) (k := 3) h)
  rcases le_or_gt (25 * ‖x 3‖) (9 * ‖x 2‖) with hd | hd
  · exact smallFourth (x 0) (x 1) (x 2) (x 3) (x 4)
      (ord 0) (ord 1) (ord 3) hd d3 d4
  have d5 : 0 < ‖x 4‖ → Denied [x 0, x 1, x 2, x 3, x 4] (x 5) :=
    fun h => step 5 (by decide) (actualLabel (l := l) (k := 4) h)
  have d6 : 0 < ‖x 5‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5] (x 6) :=
    fun h => step 6 (by decide) (actualLabel (l := l) (k := 5) h)
  have d7 : 0 < ‖x 6‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6] (x 7) :=
    fun h => step 7 (by decide) (actualLabel (l := l) (k := 6) h)
  have d8 : 0 < ‖x 7‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] (x 8) :=
    fun h => step 8 (by decide) (actualLabel (l := l) (k := 7) h)
  have d9 : 0 < ‖x 8‖ → Denied [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] (x 8) := by
    intro h
    obtain ⟨u, hu, bad⟩ := step 9 (by decide) (actualLabel (l := l) (k := 8) h)
    exact ⟨u, hu.trans (ord 8), bad⟩
  exact largeFourth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    (ord 0) (ord 1) (ord 2) (ord 3) (ord 4) (ord 5) (ord 6) (ord 7)
    hd d4 d5 d6 d7 d8 d9

private lemma shorterPath (l : List E) (hl : ¬ 3 ≤ l.length)
    (hs : l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖)) : Affordable l := by
  cases l with
  | nil => exact ⟨[], List.Perm.refl _, by simp [route, pathBudget, radii]⟩
  | cons a l =>
    cases l with
    | nil =>
      refine ⟨[a], List.Perm.refl _, ?_⟩
      change route 0 [a] ≤ 3 / 2 * radii [a] - radii ([] : List E) / 10000
      simp only [route, radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        dist_zero_left]
      linarith only [norm_nonneg a]
    | cons b l =>
      cases l with
      | nil =>
        have hba : ‖b‖ ≤ ‖a‖ := (List.pairwise_cons.mp hs).1 _ (by simp)
        have ht : dist b a ≤ ‖b‖ + ‖a‖ := by
          simpa only [dist_zero_right, dist_zero_left] using dist_triangle b (0 : E) a
        refine ⟨[b, a], List.Perm.swap a b [], ?_⟩
        change route 0 [b, a] ≤ 3 / 2 * radii [a, b] - radii ([] : List E) / 10000
        simp only [route, radii, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          dist_zero_left]
        linarith only [hba, ht]
      | cons c t =>
        simp only [List.length_cons] at hl
        omega

private lemma boundedPaths (n : ℕ) :
    ∀ l : List E, l.length ≤ n → l.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) → Affordable l := by
  induction n with
  | zero =>
    intro l h hs
    exact shorterPath l (by omega) hs
  | succ n ih =>
    intro l h hs
    by_cases h3 : 3 ≤ l.length
    · exact longerPath l h3 hs (fun t ht st => ih t (by omega) st)
    · exact shorterPath l h3 hs

private lemma radialSort (l : List E) :
    ∃ q : List E, q.Perm l ∧ q.Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := by
  let rel : E → E → Bool := fun x y => decide (‖y‖ ≤ ‖x‖)
  have tr : ∀ a b c, rel a b → rel b c → rel a c := by
    intro a b c hab hbc
    simp only [rel, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have tot : ∀ a b, (rel a b || rel b a) = true := by
    intro a b
    simpa only [rel, Bool.or_eq_true, decide_eq_true_eq] using le_total ‖b‖ ‖a‖
  have hs : (l.mergeSort rel).Pairwise (fun a b => ‖b‖ ≤ ‖a‖) := by
    apply (List.pairwise_mergeSort (le := rel) tr tot l).imp
    intro a b hab
    exact of_decide_eq_true (show decide (‖b‖ ≤ ‖a‖) = true from hab)
  exact ⟨_, List.mergeSort_perm l rel, hs⟩

end Geometry

/- In the new tree, the parent of each child is the preceding vertex in
its original star order. The old parent precedes the first child. -/

section Orders

variable {α : Type} [DecidableEq α]

private def preceding : α → List α → α → α
  | v, [], _ => v
  | v, x :: l, y => if y = x then v else preceding x l y

private lemma precedingMem (v : α) (l : List α) (x : α) : preceding v l x ∈ v :: l := by
  induction l generalizing v with
  | nil => simp [preceding]
  | cons y l ih =>
    rw [preceding]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem v (ih y)

private lemma precedingInj (l : List α) :
    ∀ v : α, (v :: l).Nodup → ∀ x ∈ l, ∀ y ∈ l,
      preceding v l x = preceding v l y → x = y := by
  induction l with
  | nil => simp
  | cons z l ih =>
    intro v hd x hx y hy h
    obtain ⟨hv, hz⟩ := List.nodup_cons.mp hd
    simp only [preceding] at h
    by_cases ex : x = z
    · by_cases ey : y = z
      · exact ex.trans ey.symm
      rw [if_pos ex, if_neg ey] at h
      exfalso
      apply hv
      rw [h]
      exact precedingMem z l y
    by_cases ey : y = z
    · rw [if_neg ex, if_pos ey] at h
      exfalso
      apply hv
      rw [← h]
      exact precedingMem z l x
    rw [if_neg ex, if_neg ey] at h
    exact ih z hz x ((List.mem_cons.mp hx).resolve_left ex)
      y ((List.mem_cons.mp hy).resolve_left ey) h

private lemma alongOrder (P : α → Prop) (l : List α) :
    ∀ v : α, l.Nodup → P v → (∀ x ∈ l, P (preceding v l x) → P x) → ∀ x ∈ l, P x := by
  induction l with
  | nil => simp
  | cons z l ih =>
    intro v hd hv step x hx
    obtain ⟨hz, hl⟩ := List.nodup_cons.mp hd
    have pz : P z := step z (by simp) (by simpa [preceding] using hv)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pz
    refine ih z hl pz ?_ x hx
    intro y hy hpy
    have hne : y ≠ z := by
      intro he
      exact hz (he ▸ hy)
    apply step y (List.mem_cons_of_mem _ hy)
    simpa only [preceding, if_neg hne] using hpy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma routeSum (p : α → E) (o : E) (l : List α) :
    ∀ v : α, l.Nodup →
      route (p v - o) (l.map fun x => p x - o) =
        ∑ x ∈ l.toFinset, dist (p (preceding v l x)) (p x) := by
  induction l with
  | nil => simp [route]
  | cons z l ih =>
    intro v hd
    obtain ⟨hz, hl⟩ := List.nodup_cons.mp hd
    have hnot : z ∉ l.toFinset := fun h => hz (List.mem_toFinset.mp h)
    have hdist : dist (p v - o) (p z - o) = dist (p v) (p z) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : p v - o - (p z - o) = p v - p z := by abel
      rw [hsub]
    rw [List.map_cons, route, hdist, ih z hl, List.toFinset_cons, Finset.sum_insert hnot]
    apply congrArg₂ (fun a b : ℝ => a + b)
    · simp [preceding]
    · refine Finset.sum_congr rfl ?_
      intro y hy
      have hne : y ≠ z := by
        intro he
        exact hnot (he ▸ hy)
      simp only [preceding, if_neg hne]

private lemma radialSum (p : α → E) (v : α) (l : List α) (hl : l.Nodup) :
    radii (l.map (fun x => p x - p v)) = ∑ x ∈ l.toFinset, dist (p v) (p x) := by
  rw [List.sum_toFinset _ hl, radii, List.map_map]
  apply congrArg (fun t : List ℝ => t.sum)
  apply List.map_congr_left
  intro x _
  change ‖p x - p v‖ = dist (p v) (p x)
  rw [dist_comm, dist_eq_norm]

end Orders

section Trees

variable {n d : ℕ} {r : Fin n} {t : Fin n → Fin n} {L : Fin n → List (Fin n)}

private lemma childIff {x v : Fin n} :
    x ∈ children r t v ↔ x ≠ r ∧ t x = v := by
  simp [children]

private lemma orderIff (hL : ∀ v, (L v).toFinset = children r t v) {x v : Fin n} :
    x ∈ L v ↔ x ≠ r ∧ t x = v := by
  rw [← List.mem_toFinset, hL, childIff]

private def rewire (r : Fin n) (t : Fin n → Fin n) (L : Fin n → List (Fin n)) (x : Fin n) :=
  if x = r then r else preceding (t x) (L (t x)) x

private lemma rewireEdge (hL : ∀ v, (L v).toFinset = children r t v)
    {x v : Fin n} (h : x ∈ L v) : rewire r t L x = preceding v (L v) x := by
  obtain ⟨hx, he⟩ := (orderIff hL).mp h
  simp only [rewire, if_neg hx, he]

private lemma rewireTree (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v) :
    RootedTree r (rewire r t L) := by
  let u := rewire r t L
  let P : Fin n → Prop := fun x => ∃ k : ℕ, (u^[k]) x = r
  have down : ∀ v, P v → ∀ x ∈ L v, P x := by
    intro v hv
    apply alongOrder P (L v) v (hn v) hv
    intro x hx hp
    obtain ⟨j, hj⟩ := hp
    refine ⟨j + 1, ?_⟩
    have hu : u x = preceding v (L v) x := rewireEdge hL hx
    rw [Function.iterate_succ_apply, hu]
    exact hj
  refine ⟨by simp [rewire], ?_⟩
  intro x
  obtain ⟨k, hk⟩ := ht.2 x
  change P x
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    rw [Function.iterate_succ_apply] at hk
    exact down (t x) (ih (t x) hk) x ((orderIff hL).mpr ⟨hx, rfl⟩)

private lemma rewireDegree (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v)
    (v : Fin n) : treeDegree r (rewire r t L) v ≤ 3 := by
  have hd : ∀ w, (w :: L w).Nodup := by
    intro w
    refine List.nodup_cons.mpr ⟨?_, hn w⟩
    intro hw
    obtain ⟨hne, hfix⟩ := (orderIff hL).mp hw
    obtain ⟨k, hk⟩ := ht.2 w
    exact hne ((Function.iterate_fixed hfix k).symm.trans hk)
  let S := children r (rewire r t L) v
  let part := fun w => S.filter fun x => t x = w
  have one : ∀ w : Fin n, (part w).card ≤ 1 := by
    intro w
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hxw⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyw⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxr, hxv⟩ := childIff.mp hxS
    obtain ⟨hyr, hyv⟩ := childIff.mp hyS
    have hxL : x ∈ L w := (orderIff hL).mpr ⟨hxr, hxw⟩
    have hyL : y ∈ L w := (orderIff hL).mpr ⟨hyr, hyw⟩
    rw [rewireEdge hL hxL] at hxv
    rw [rewireEdge hL hyL] at hyv
    exact precedingInj (L w) w (hd w) x hxL y hyL (hxv.trans hyv.symm)
  have hsub : S ⊆ part v ∪ part (t v) := by
    intro x hx
    obtain ⟨hxr, hxv⟩ := childIff.mp hx
    have hxL : x ∈ L (t x) := (orderIff hL).mpr ⟨hxr, rfl⟩
    rw [rewireEdge hL hxL] at hxv
    have hv : v ∈ t x :: L (t x) := by
      rw [← hxv]
      exact precedingMem (t x) (L (t x)) x
    rcases List.mem_cons.mp hv with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h.symm⟩))
    · have he : t v = t x := ((orderIff hL).mp h).2
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, he.symm⟩))
  have htwo : S.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (one v) (one (t v))))
  change S.card + (if v = r then 0 else 1) ≤ 3
  split <;> omega

private lemma groupStars (p : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n) (t u : Fin n → Fin n) :
    (∑ v, ∑ x ∈ children r t v, dist (p (u x)) (p x)) = treeLength p r u :=
  Finset.sum_fiberwise (Finset.univ.erase r) t (fun x => dist (p (u x)) (p x))

private def HasTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n) (C : ℝ) : Prop :=
  ∃ u : Fin n → Fin n, RootedTree r u ∧ (∀ v, treeDegree r u v ≤ 3) ∧
    treeLength p r u ≤ C

private lemma rewireCost (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (hn : ∀ v, (L v).Nodup) (hL : ∀ v, (L v).toFinset = children r t v)
    (budget : Fin n → ℝ) (hcost : ∀ v,
      (∑ x ∈ children r t v, dist (p (preceding v (L v) x)) (p x)) ≤ budget v) :
    HasTree p r (∑ v, budget v) := by
  refine ⟨rewire r t L, rewireTree ht hn hL, rewireDegree ht hn hL, ?_⟩
  rw [← groupStars p r t (rewire r t L)]
  apply Finset.sum_le_sum
  intro v _
  refine le_trans ?_ (hcost v)
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hm : x ∈ L v := (orderIff hL).mpr (childIff.mp hx)
  rw [rewireEdge hL hm]

end Trees

/- Separate the two longest edges of every star having at least two
children. The remaining children form the side list. -/

section Plans

variable {n d : ℕ} {r : Fin n} {t : Fin n → Fin n}

private structure Plan (n : ℕ) where
  side : List (Fin n)
  lo : Fin n
  hi : Fin n
  live : Bool

private def Plan.members (s : Plan n) : List (Fin n) :=
  if s.live then s.hi :: s.lo :: s.side else s.side

private def Plan.front (s : Plan n) (k : Bool) : Fin n :=
  if k then s.hi else s.lo

private def Plan.back (s : Plan n) (k : Bool) : Fin n :=
  if k then s.lo else s.hi

private def Plan.stem (s : Plan n) (k : Bool) : List (Fin n) :=
  if s.live then s.side ++ [s.front k] else s.side

private structure Good (r : Fin n) (t : Fin n → Fin n) (v : Fin n) (s : Plan n) : Prop where
  clean : (v :: s.members).Nodup
  cover : s.members.toFinset = children r t v
  idle : s.live = false → s.lo = v ∧ s.hi = v ∧ s.side.length ≤ 1

private noncomputable def major (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : ℝ := dist (p v) (p s.lo) + dist (p v) (p s.hi)

private noncomputable def minor (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : ℝ := radii (s.side.map (fun x => p x - p v))

private lemma majorNonneg (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : 0 ≤ major p v s := add_nonneg dist_nonneg dist_nonneg

private lemma minorNonneg (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) : 0 ≤ minor p v s := by
  unfold minor radii
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

private lemma majorIdle {s : Plan n} {v : Fin n} (hs : Good r t v s)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (h : s.live = false) : major p v s = 0 := by
  obtain ⟨hl, hh, _⟩ := hs.idle h
  simp [major, hl, hh]

private lemma radiiCons (p : Fin n → EuclideanSpace ℝ (Fin d)) (v x : Fin n)
    (l : List (Fin n)) :
    radii ((x :: l).map (fun y => p y - p v)) =
      dist (p v) (p x) + radii (l.map (fun y => p y - p v)) := by
  simp only [radii, List.map_cons, List.sum_cons]
  rw [dist_comm (p v) (p x), dist_eq_norm]

private lemma starValue (p : Fin n → EuclideanSpace ℝ (Fin d)) {v : Fin n} {s : Plan n}
    (hs : Good r t v s) :
    (∑ x ∈ children r t v, dist (p v) (p x)) = major p v s + minor p v s := by
  rw [← hs.cover, ← radialSum p v s.members (List.nodup_cons.mp hs.clean).2]
  cases h : s.live with
  | false =>
    rw [majorIdle hs p h, zero_add]
    simp [Plan.members, h, minor]
  | true =>
    have hm : s.members = s.hi :: s.lo :: s.side := by simp [Plan.members, h]
    rw [hm, radiiCons, radiiCons]
    unfold major minor
    ring

private lemma starData (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (v : Fin n) :
    ∃ s : Plan n, Good r t v s ∧ dist (p v) (p s.lo) ≤ dist (p v) (p s.hi) ∧
      ∃ w : List (Fin n), w.Nodup ∧ w.toFinset = children r t v ∧
        (∑ x ∈ children r t v, dist (p (preceding v w x)) (p x)) ≤
          3 / 2 * major p v s + 14999 / 10000 * minor p v s := by
  let f := fun x => p x - p v
  obtain ⟨q, hq, hs⟩ := radialSort ((children r t v).toList.map f)
  obtain ⟨l, hl, he⟩ := liftOrder hq
  rw [← he] at hs
  have nd := hl.nodup_iff.mpr (children r t v).nodup_toList
  have cov := (List.toFinset_eq_of_perm _ _ hl).trans (children r t v).toList_toFinset
  have clean : (v :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, nd⟩
    intro hv
    have hv' : v ∈ children r t v := by rw [← cov]; exact List.mem_toFinset.mpr hv
    obtain ⟨hne, hfix⟩ := childIff.mp hv'
    obtain ⟨k, hk⟩ := ht.2 v
    exact hne ((Function.iterate_fixed hfix k).symm.trans hk)
  cases l with
  | nil =>
    refine ⟨⟨[], v, v, false⟩, ⟨clean, cov, fun _ => ⟨rfl, rfl, by simp⟩⟩,
      le_rfl, [], nd, cov, ?_⟩
    rw [← cov]
    simp [major, minor, radii]
  | cons b l =>
    cases l with
    | nil =>
      refine ⟨⟨[b], v, v, false⟩, ⟨clean, cov, fun _ => ⟨rfl, rfl, by simp⟩⟩,
        le_rfl, [b], nd, cov, ?_⟩
      have h : dist (p v) (p b) ≤ 14999 / 10000 * dist (p v) (p b) := by
        linarith only [dist_nonneg (x := p v) (y := p b)]
      have hm : minor p v ⟨[b], v, v, false⟩ = dist (p v) (p b) := by
        change radii ([b].map (fun x => p x - p v)) = dist (p v) (p b)
        rw [radiiCons]
        simp [radii]
      rw [← cov, hm]
      simpa [preceding, major] using h
    | cons a l =>
      have hab : ‖p a - p v‖ ≤ ‖p b - p v‖ := by
        change (f b :: f a :: l.map f).Pairwise (fun x y => ‖y‖ ≤ ‖x‖) at hs
        exact (List.pairwise_cons.mp hs).1 (f a) List.mem_cons_self
      have ord : dist (p v) (p a) ≤ dist (p v) (p b) := by
        rw [dist_comm (p v) (p a), dist_comm (p v) (p b), dist_eq_norm, dist_eq_norm]
        exact hab
      obtain ⟨z, hz, cost⟩ := boundedPaths ((b :: a :: l).map f).length
        ((b :: a :: l).map f) le_rfl hs
      obtain ⟨w, hw, hwz⟩ := liftOrder hz
      have nw := hw.nodup_iff.mpr nd
      have cw := (List.toFinset_eq_of_perm _ _ hw).trans cov
      refine ⟨⟨l, a, b, true⟩, ⟨clean, cov, by simp⟩, ord, w, nw, cw, ?_⟩
      rw [← hwz] at cost
      have hh := routeSum p (p v) w v nw
      rw [sub_self, cw] at hh
      refine (hh.symm.le.trans cost).trans (le_of_eq ?_)
      change 3 / 2 * radii ((b :: a :: l).map (fun x => p x - p v)) -
        radii (l.map (fun x => p x - p v)) / 10000 =
        3 / 2 * (dist (p v) (p a) + dist (p v) (p b)) +
        14999 / 10000 * radii (l.map (fun x => p x - p v))
      rw [radiiCons, radiiCons]
      ring

private lemma pathTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (F : Fin n → Plan n)
    (ho : ∀ v, ∃ w : List (Fin n), w.Nodup ∧ w.toFinset = children r t v ∧
      (∑ x ∈ children r t v, dist (p (preceding v w x)) (p x)) ≤
        3 / 2 * major p v (F v) + 14999 / 10000 * minor p v (F v)) :
    HasTree p r (3 / 2 * (∑ v, major p v (F v)) +
      14999 / 10000 * (∑ v, minor p v (F v))) := by
  choose L hn hl hc using ho
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact rewireCost p ht hn hl _ hc

private lemma treeValue (p : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n)
    (t : Fin n → Fin n) (F : Fin n → Plan n) (h : ∀ v, Good r t v (F v)) :
    treeLength p r t = (∑ v, major p v (F v)) + ∑ v, minor p v (F v) := by
  rw [← groupStars p r t t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [← starValue p (h v)]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [(childIff.mp hx).2]

end Plans

section LocalOrder

variable {n : ℕ} {r v x : Fin n} {t : Fin n → Fin n} {s : Plan n}

private lemma Good.kid (h : Good r t v s) :
    x ∈ s.members ↔ x ≠ r ∧ t x = v := by
  rw [← List.mem_toFinset, h.cover, childIff]

private lemma Plan.activePerm (s : Plan n) (k : Bool) (hs : s.live = true) :
    (s.back k :: s.stem k).Perm s.members := by
  rw [Plan.stem, if_pos hs, Plan.members, if_pos hs]
  refine ((List.perm_append_singleton (s.front k) s.side).cons (s.back k)).trans ?_
  cases k with
  | false => exact List.Perm.refl _
  | true => exact List.Perm.swap s.hi s.lo s.side

private lemma Plan.sideIn (hx : x ∈ s.side) (k : Bool) : x ∈ s.stem k := by
  unfold Plan.stem
  split
  · exact List.mem_append_left _ hx
  · exact hx

private lemma Plan.stemIn (k : Bool) (hx : x ∈ s.stem k) : x ∈ s.members := by
  cases h : s.live with
  | false => simpa [Plan.stem, Plan.members, h] using hx
  | true => exact (s.activePerm k h).mem_iff.mp (List.mem_cons_of_mem _ hx)

private lemma Plan.frontIn (s : Plan n) (k : Bool) (ha : s.live = true) :
    s.front k ∈ s.stem k := by
  simp [Plan.stem, ha]

private lemma Plan.backIn (s : Plan n) (k : Bool) (ha : s.live = true) :
    s.back k ∈ s.members := (s.activePerm k ha).mem_iff.mp List.mem_cons_self

private lemma Good.frontKid (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ≠ r ∧ t (s.front k) = v :=
  h.kid.mp (Plan.stemIn k (s.frontIn k ha))

private lemma Good.backKid (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.back k ≠ r ∧ t (s.back k) = v := h.kid.mp (s.backIn k ha)

private lemma Good.ordered (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    (s.back k :: s.stem k).Nodup :=
  (s.activePerm k ha).nodup_iff.mpr (List.nodup_cons.mp h.clean).2

private lemma Good.stemClean (h : Good r t v s) (k : Bool) : (v :: s.stem k).Nodup := by
  cases he : s.live with
  | false => simpa [Plan.members, Plan.stem, he] using h.clean
  | true =>
    refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp (h.ordered k he)).2⟩
    exact fun hx => (List.nodup_cons.mp h.clean).1 (Plan.stemIn k hx)

private lemma Good.backOff (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.back k ∉ s.stem k := (List.nodup_cons.mp (h.ordered k ha)).1

private lemma Good.frontOff (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ∉ s.side := by
  have hn := (List.nodup_cons.mp (h.stemClean k)).2
  rw [Plan.stem, if_pos ha] at hn
  exact (List.nodup_cons.mp ((List.perm_append_singleton _ _).nodup hn)).1

private lemma Good.sideClean (h : Good r t v s) : s.side.Nodup := by
  have hn := (List.nodup_cons.mp h.clean).2
  unfold Plan.members at hn
  split at hn
  · exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
  · exact hn

private lemma Good.separate (h : Good r t v s) (k : Bool) (ha : s.live = true) :
    s.front k ≠ s.back k := by
  intro he
  exact h.backOff k ha (he ▸ s.frontIn k ha)

private lemma stemPred (a x v : Fin n) (l : List (Fin n)) (hx : x ∈ l ++ [a]) :
    preceding v (l ++ [a]) x ∈ v :: l := by
  induction l generalizing v with
  | nil =>
    have he : x = a := by simpa using hx
    simp [preceding, he]
  | cons y l ih =>
    rw [List.cons_append, preceding]
    split
    · exact List.mem_cons_self
    · rename_i hne
      rw [List.cons_append, List.mem_cons] at hx
      exact List.mem_cons_of_mem _ (ih y (hx.resolve_left hne))

private def LowChild (t : Fin n → Fin n) (F : Fin n → Plan n) (x : Fin n) : Prop :=
  (F (t x)).live = true ∧ x ∈ (F (t x)).side

private instance lowDec (t : Fin n → Fin n) (F : Fin n → Plan n) (x : Fin n) :
    Decidable (LowChild t F x) := by
  unfold LowChild
  infer_instance

variable {F : Fin n → Plan n}

private lemma lowInfo (h : ∀ v, Good r t v (F v)) (hx : LowChild t F x) :
    x ≠ r ∧ x ≠ t x := by
  have hm := Plan.stemIn false (Plan.sideIn hx.2 false)
  refine ⟨((h (t x)).kid.mp hm).1, ?_⟩
  intro he
  apply (List.nodup_cons.mp (h (t x)).clean).1
  exact Eq.mp (congrArg (fun y => y ∈ (F (t x)).members) he) hm

private lemma frontNotLow (h : ∀ v, Good r t v (F v)) (k : Bool)
    (hv : (F v).live = true) : ¬ LowChild t F ((F v).front k) := by
  intro hl
  have hmem := hl.2
  rw [((h v).frontKid k hv).2] at hmem
  exact (h v).frontOff k hv hmem

private lemma backNotLow (h : ∀ v, Good r t v (F v)) (k : Bool)
    (hv : (F v).live = true) : ¬ LowChild t F ((F v).back k) := by
  intro hl
  have hmem := hl.2
  rw [((h v).backKid k hv).2] at hmem
  exact (h v).backOff k hv (Plan.sideIn hmem k)

private lemma prevLow (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hx : x ∈ (F v).stem k) (hne : preceding v ((F v).stem k) x ≠ v) :
    LowChild t F (preceding v ((F v).stem k) x) := by
  cases hv : (F v).live with
  | true =>
    have hm : preceding v ((F v).stem k) x ∈ v :: (F v).side := by
      rw [Plan.stem, if_pos hv] at hx ⊢
      exact stemPred _ _ _ _ hx
    have hs := (List.mem_cons.mp hm).resolve_left hne
    have ht := ((h v).kid.mp (Plan.stemIn k (Plan.sideIn hs k))).2
    unfold LowChild
    rw [ht]
    exact ⟨hv, hs⟩
  | false =>
    exfalso
    apply hne
    have hl := ((h v).idle hv).2.2
    have hn : ¬ (F v).live = true := by simp [hv]
    rw [Plan.stem, if_neg hn] at hx ⊢
    generalize (F v).side = l at hx hl ⊢
    cases l with
    | nil => simp at hx
    | cons a l =>
      cases l with
      | nil =>
        have he : x = a := by simpa using hx
        simp [preceding, he]
      | cons b l =>
        simp only [List.length_cons] at hl
        omega

end LocalOrder

/- In each alternative tree, follow the side list and then the front
child. Attach the back child separately, at a vertex q v. The safety
conditions are local, including when centers are parent and child. -/

section Rebuild

variable {n d : ℕ} {r v x : Fin n} {t : Fin n → Fin n} {F : Fin n → Plan n}
    {k : Fin n → Bool} {q : Fin n → Fin n}

private def Near (t : Fin n → Fin n) (F : Fin n → Plan n) (v w : Fin n) : Prop :=
  (w = t v ∧ LowChild t F v) ∨ (v = t w ∧ LowChild t F w) ∨
    (t v = t w ∧ LowChild t F v ∧ LowChild t F w)

private lemma Near.flip {w : Fin n} (h : Near t F v w) : Near t F w v := by
  rcases h with h | h | ⟨he, hv, hw⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨he.symm, hw, hv⟩)

private structure Safe (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) : Prop where
  free : ∀ v, (F v).live = true → ¬ LowChild t F (q v)
  unique : ∀ v w, (F v).live = true → (F w).live = true → q v = q w → v = w
  source : ∀ v, (F v).live = true →
    q v = v ∨ q v = (F v).front (k v) ∨
      ∃ w, (F w).live = true ∧ Near t F v w ∧
        q w = (F w).front (k w) ∧ q v = (F w).back (k w)

private def rebuild (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) (x : Fin n) : Fin n :=
  if x = r then r
  else if (F (t x)).live = true ∧ x = (F (t x)).back (k (t x)) then q (t x)
  else preceding (t x) ((F (t x)).stem (k (t x))) x

private lemma stemEdge (h : ∀ v, Good r t v (F v))
    (k : Fin n → Bool) (q : Fin n → Fin n) (hx : x ∈ (F v).stem (k v)) :
    rebuild r t F k q x = preceding v ((F v).stem (k v)) x := by
  obtain ⟨hr, hv⟩ := (h v).kid.mp (Plan.stemIn (k v) hx)
  rw [rebuild, if_neg hr, hv]
  have hn : ¬ ((F v).live = true ∧ x = (F v).back (k v)) := by
    rintro ⟨ha, he⟩
    exact (h v).backOff (k v) ha (he ▸ hx)
  rw [if_neg hn]

private lemma backEdge (h : ∀ v, Good r t v (F v))
    (k : Fin n → Bool) (q : Fin n → Fin n) (hv : (F v).live = true) :
    rebuild r t F k q ((F v).back (k v)) = q v := by
  obtain ⟨hr, ht⟩ := (h v).backKid (k v) hv
  have hb : (F v).live = true ∧ (F v).back (k v) = (F v).back (k v) := ⟨hv, rfl⟩
  rw [rebuild, if_neg hr, ht, if_pos hb]

private lemma childRoles (h : ∀ v, Good r t v (F v)) (k : Fin n → Bool)
    (hx : x ≠ r) (ht : t x = v) :
    x ∈ (F v).stem (k v) ∨ ((F v).live = true ∧ x = (F v).back (k v)) := by
  have hm := (h v).kid.mpr ⟨hx, ht⟩
  cases hv : (F v).live with
  | false =>
    left
    simpa [Plan.stem, Plan.members, hv] using hm
  | true =>
    rcases List.mem_cons.mp (((F v).activePerm (k v) hv).mem_iff.mpr hm) with he | he
    · exact Or.inr ⟨by simp [hv], he⟩
    · exact Or.inl he

private lemma rebuildTree (ht : RootedTree r t) (h : ∀ v, Good r t v (F v))
    (hs : Safe t F k q) : RootedTree r (rebuild r t F k q) := by
  let u := rebuild r t F k q
  let P : Fin n → Prop := fun y => ∃ j : ℕ, (u^[j]) y = r
  have root : P r := ⟨0, rfl⟩
  have step : ∀ x, P (u x) → P x := by
    rintro x ⟨j, hj⟩
    exact ⟨j + 1, hj⟩
  have stem : ∀ v, P v → ∀ x ∈ (F v).stem (k v), P x := by
    intro v hv
    apply alongOrder P _ v (List.nodup_cons.mp ((h v).stemClean (k v))).2 hv
    intro x hx hp
    apply step x
    have he : u x = preceding v ((F v).stem (k v)) x := stemEdge h k q hx
    rw [he]
    exact hp
  have side : ∀ w, LowChild t F w → P (t w) → P w := by
    intro w hw hp
    exact stem (t w) hp w (Plan.sideIn hw.2 _)
  have close : ∀ v w, P (t v) → P v → Near t F v w → P w := by
    intro v w hp hv hw
    rcases hw with ⟨he, _⟩ | ⟨he, hw⟩ | ⟨he, _, hw⟩
    · exact he.symm ▸ hp
    · exact side w hw (he ▸ hv)
    · exact side w hw (he ▸ hp)
  have reachBack : ∀ v, P v → (F v).live = true →
      q v = (F v).front (k v) → P ((F v).back (k v)) := by
    intro v hv ha he
    apply step
    have hu : u ((F v).back (k v)) = q v := backEdge h k q ha
    rw [hu, he]
    exact stem v hv _ ((F v).frontIn _ ha)
  have down : ∀ v, P (t v) → P v → ∀ x, x ≠ r → t x = v → P x := by
    intro v hp hv x hx htx
    rcases childRoles h k hx htx with hm | ⟨ha, he⟩
    · exact stem v hv x hm
    rw [he]
    apply step
    have hu : u ((F v).back (k v)) = q v := backEdge h k q ha
    rw [hu]
    rcases hs.source v ha with H | H | ⟨w, hw, hn, hq, H⟩
    · rw [H]; exact hv
    · rw [H]; exact stem v hv _ ((F v).frontIn _ ha)
    · rw [H]; exact reachBack w (close v w hp hv hn) hw hq
  refine ⟨by simp [rebuild], ?_⟩
  intro x
  obtain ⟨j, hj⟩ := ht.2 x
  suffices hh : P (t x) ∧ P x from hh.2
  induction j generalizing x with
  | zero =>
    change x = r at hj
    rw [hj, ht.1]
    exact ⟨root, root⟩
  | succ j ih =>
    by_cases hx : x = r
    · rw [hx, ht.1]
      exact ⟨root, root⟩
    rw [Function.iterate_succ_apply] at hj
    obtain ⟨h1, h2⟩ := ih (t x) hj
    exact ⟨h2, down (t x) h1 h2 x hx rfl⟩

private lemma otherChild (h : ∀ v, Good r t v (F v))
    (hx : x ∈ children r (rebuild r t F k q) v) (hn : x ∉ (F v).stem (k v)) :
    (LowChild t F v ∧ x ∈ (F (t v)).stem (k (t v))) ∨
      ∃ w, (F w).live = true ∧ x = (F w).back (k w) ∧ q w = v := by
  obtain ⟨hr, he⟩ := childIff.mp hx
  rcases childRoles h k hr (rfl : t x = t x) with hm | ⟨ha, hb⟩
  · have hne : v ≠ t x := by intro H; rw [← H] at hm; exact hn hm
    rw [stemEdge h k q hm] at he
    have hl := prevLow h hm (fun eq => hne (he.symm.trans eq))
    rw [he] at hl
    have hh := precedingMem (t x) ((F (t x)).stem (k (t x))) x
    rw [he] at hh
    have hv := (List.mem_cons.mp hh).resolve_left hne
    have ht := ((h (t x)).kid.mp (Plan.stemIn _ hv)).2
    left
    refine ⟨hl, ?_⟩
    rw [ht]
    exact hm
  · refine Or.inr ⟨t x, ha, hb, ?_⟩
    exact (backEdge h k q ha).symm.trans ((congrArg (rebuild r t F k q) hb.symm).trans he)

private lemma rebuildDegree (h : ∀ v, Good r t v (F v)) (hs : Safe t F k q)
    (v : Fin n) : treeDegree r (rebuild r t F k q) v ≤ 3 := by
  let S := children r (rebuild r t F k q) v
  let A := S.filter fun x => x ∈ (F v).stem (k v)
  let B := S.filter fun x => x ∉ (F v).stem (k v)
  have one : ∀ w, ∀ x ∈ S, ∀ y ∈ S, x ∈ (F w).stem (k w) → y ∈ (F w).stem (k w) → x = y := by
    intro w x hx y hy hxw hyw
    have ex := (childIff.mp hx).2
    have ey := (childIff.mp hy).2
    rw [stemEdge h k q hxw] at ex
    rw [stemEdge h k q hyw] at ey
    exact precedingInj _ w ((h w).stemClean (k w)) x hxw y hyw (ex.trans ey.symm)
  have ha : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyv⟩ := Finset.mem_filter.mp hy
    exact one v x hx y hy hxv hyv
  have hb : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyv⟩ := Finset.mem_filter.mp hy
    have ox := otherChild h hx hxv
    have oy := otherChild h hy hyv
    rcases ox with ⟨hl, hxs⟩ | ⟨w, hw, he, hwv⟩
    · rcases oy with ⟨_, hys⟩ | ⟨w, hw, _, hwv⟩
      · exact one (t v) x hx y hy hxs hys
      · exact False.elim (hs.free w hw (hwv.symm ▸ hl))
    · rcases oy with ⟨hl, _⟩ | ⟨z, hz, he', hzv⟩
      · exact False.elim (hs.free w hw (hwv.symm ▸ hl))
      · have ew := hs.unique w z hw hz (hwv.trans hzv.symm)
        rw [he, he', ew]
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    by_cases hm : x ∈ (F v).stem (k v)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, hm⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hm⟩))
  have htwo : S.card ≤ 2 := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
  change S.card + (if v = r then 0 else 1) ≤ 3
  split <;> omega

private noncomputable def price (p : Fin n → EuclideanSpace ℝ (Fin d)) (F : Fin n → Plan n)
    (k : Fin n → Bool) (q : Fin n → Fin n) (v : Fin n) : ℝ :=
  if (F v).live then
    dist (p v) (p ((F v).front (k v))) + dist (p (q v)) (p ((F v).back (k v)))
  else 0

private lemma routeSlack {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (l z : List E) : route x (l ++ z) ≤ ‖x‖ + 2 * radii l + route 0 z := by
  induction l generalizing x with
  | nil =>
    cases z with
    | nil => simpa [route, radii] using norm_nonneg x
    | cons a z =>
      have ht := dist_triangle x (0 : E) a
      rw [dist_zero_right] at ht
      simp only [List.nil_append, route, radii, List.map_nil, List.sum_nil]
      linarith only [ht]
  | cons a l ih =>
    have ht := dist_triangle x (0 : E) a
    rw [dist_zero_right, dist_zero_left] at ht
    simp only [List.cons_append, route, radii, List.map_cons, List.sum_cons]
    have hb := ih a
    unfold radii at hb
    linarith only [ht, hb]

private lemma rebuildLocal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) (k : Fin n → Bool) (q : Fin n → Fin n) (v : Fin n) :
    (∑ x ∈ children r t v, dist (p (rebuild r t F k q x)) (p x)) ≤
      price p F k q v + 2 * minor p v (F v) := by
  let L := (F v).stem (k v)
  let f := fun x => p x - p v
  let cost := fun x => dist (p (rebuild r t F k q x)) (p x)
  have eq : (∑ x ∈ L.toFinset, cost x) = route 0 (L.map f) := by
    have hh := routeSum p (p v) L v (List.nodup_cons.mp ((h v).stemClean (k v))).2
    rw [sub_self] at hh
    refine Eq.trans ?_ hh.symm
    refine Finset.sum_congr rfl ?_
    intro x hx
    unfold cost
    rw [stemEdge h k q (show x ∈ (F v).stem (k v) from List.mem_toFinset.mp hx)]
  change (∑ x ∈ children r t v, cost x) ≤ price p F k q v + 2 * minor p v (F v)
  have bound := routeSlack (0 : EuclideanSpace ℝ (Fin d)) ((F v).side.map f)
  cases hv : (F v).live with
  | false =>
    have hl : L = (F v).side := by simp [L, Plan.stem, hv]
    have hcov : children r t v = L.toFinset := by
      rw [← (h v).cover, hl]
      simp [Plan.members, hv]
    rw [hcov, eq, hl]
    simpa [price, hv, minor, f, route] using bound []
  | true =>
    let a := (F v).front (k v)
    let b := (F v).back (k v)
    have hcov : children r t v = insert b L.toFinset := by
      have hh := List.toFinset_eq_of_perm _ _ ((F v).activePerm (k v) hv)
      rw [← (h v).cover, ← hh, List.toFinset_cons]
    have hb : b ∉ L.toFinset := fun hh => (h v).backOff _ hv (List.mem_toFinset.mp hh)
    have he : cost b = dist (p (q v)) (p b) := by
      unfold cost b
      rw [backEdge h k q hv]
    have hl : L.map f = (F v).side.map f ++ [f a] := by
      simp [L, Plan.stem, hv, a]
    have ho : route 0 [f a] = dist (p v) (p a) := by
      simp only [route, add_zero, dist_zero_left]
      unfold f
      rw [dist_comm (p v) (p a), dist_eq_norm]
    have hc := bound [f a]
    rw [norm_zero, zero_add, ho] at hc
    rw [hcov, Finset.sum_insert hb, he, eq, hl, price, if_pos hv]
    change dist (p (q v)) (p b) + route 0 ((F v).side.map f ++ [f a]) ≤
      dist (p v) (p a) + dist (p (q v)) (p b) + 2 * radii ((F v).side.map f)
    linarith only [hc]

private lemma branchTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v)) (hs : Safe t F k q) :
    HasTree p r ((∑ v, price p F k q v) + 2 * ∑ v, minor p v (F v)) := by
  refine ⟨rebuild r t F k q, rebuildTree ht h hs, rebuildDegree h hs, ?_⟩
  rw [← groupStars p r t (rebuild r t F k q), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => rebuildLocal p h k q v

end Rebuild

/- One order keeps both large children at the end of the path. In each
of two complementary orders a free center attaches its last child directly. -/

section Split

variable {n d : ℕ} {r v w : Fin n} {t : Fin n → Fin n} {F : Fin n → Plan n}

private def CanSplit (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Prop :=
  v = r ∨ (F (t v)).live = false ∨ v = (F (t v)).back k

private instance canDec (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Decidable (CanSplit r t F k v) := by
  unfold CanSplit
  infer_instance

private def plainQ (F : Fin n → Plan n) (v : Fin n) := (F v).front false

private def splitQ (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) : Fin n :=
  if CanSplit r t F k v then v else (F v).front k

private noncomputable def lowMass (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  if LowChild t F v then major p v (F v) else 0

private lemma oneSplit (h : ∀ v, Good r t v (F v)) (hv : ¬ LowChild t F v) :
    CanSplit r t F false v ∨ CanSplit r t F true v := by
  by_cases hr : v = r
  · exact Or.inl (Or.inl hr)
  cases ha : (F (t v)).live with
  | false => exact Or.inl (Or.inr (Or.inl ha))
  | true =>
    have hm := (h (t v)).kid.mpr ⟨hr, rfl⟩
    rw [Plan.members, if_pos ha, List.mem_cons, List.mem_cons] at hm
    rcases hm with hh | hl | hs
    · exact Or.inl (Or.inr (Or.inr hh))
    · exact Or.inr (Or.inr (Or.inr hl))
    · exact False.elim (hv ⟨ha, hs⟩)

private lemma splitFree (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hf : CanSplit r t F k v) : ¬ LowChild t F v := by
  intro hl
  rcases hf with hr | hi | hb
  · exact (lowInfo h hl).1 hr
  · rw [hl.1] at hi
    contradiction
  · exact (h (t v)).backOff k hl.1
      (Eq.mp (congrArg (fun z => z ∈ (F (t v)).stem k) hb) (Plan.sideIn hl.2 k))

private lemma noSplitFront (h : ∀ v, Good r t v (F v)) {k : Bool}
    (hf : CanSplit r t F k v) (hw : (F w).live = true) : v ≠ (F w).front k := by
  intro he
  obtain ⟨hr, ht⟩ := (h w).frontKid k hw
  have hv : t v = w := (congrArg t he).trans ht
  rcases hf with hroot | hi | hb
  · exact hr (he.symm.trans hroot)
  · rw [hv, hw] at hi
    contradiction
  · rw [hv] at hb
    exact (h w).separate k hw (he.symm.trans hb)

private lemma plainSafe (h : ∀ v, Good r t v (F v)) :
    Safe t F (fun _ => false) (plainQ F) := by
  refine ⟨fun v hv => frontNotLow h false hv, ?_, fun _ _ => Or.inr (Or.inl rfl)⟩
  intro v w hv hw he
  exact ((h v).frontKid false hv).2.symm.trans
    ((congrArg t he).trans ((h w).frontKid false hw).2)

private lemma splitSafe (h : ∀ v, Good r t v (F v)) (k : Bool) :
    Safe t F (fun _ => k) (splitQ r t F k) := by
  constructor
  · intro v hv
    unfold splitQ
    split
    · rename_i hf
      exact splitFree h hf
    · exact frontNotLow h k hv
  · intro v w hv hw he
    by_cases hf : CanSplit r t F k v
    · by_cases hg : CanSplit r t F k w
      · simpa only [splitQ, if_pos hf, if_pos hg] using he
      · simp only [splitQ, if_pos hf, if_neg hg] at he
        exact False.elim (noSplitFront h hf hw he)
    by_cases hg : CanSplit r t F k w
    · simp only [splitQ, if_neg hf, if_pos hg] at he
      exact False.elim (noSplitFront h hg hv he.symm)
    simp only [splitQ, if_neg hf, if_neg hg] at he
    exact ((h v).frontKid k hv).2.symm.trans ((congrArg t he).trans ((h w).frontKid k hw).2)
  · intro v _
    by_cases hf : CanSplit r t F k v
    · exact Or.inl (if_pos hf)
    · exact Or.inr (Or.inl (if_neg hf))

private lemma twoRadii (p : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin n)
    (s : Plan n) (k : Bool) :
    dist (p v) (p (s.front k)) + dist (p v) (p (s.back k)) = major p v s := by
  cases k with
  | false => rfl
  | true => exact add_comm _ _

private lemma ownBound (p : Fin n → EuclideanSpace ℝ (Fin d))
    {k : Fin n → Bool} {q : Fin n → Fin n}
    (hv : (F v).live = true) (hq : q v = v ∨ q v = (F v).front (k v)) :
    price p F k q v ≤ dist (p v) (p ((F v).front (k v))) + major p v (F v) := by
  rw [price, if_pos hv]
  apply add_le_add_right
  rw [← twoRadii p v (F v) (k v)]
  rcases hq with he | he
  · rw [he]
    exact le_add_of_nonneg_left dist_nonneg
  · rw [he, dist_comm (p v) (p ((F v).front (k v)))]
    exact dist_triangle _ _ _

private lemma splitOwn (r : Fin n) (t : Fin n → Fin n) (F : Fin n → Plan n)
    (k : Bool) (v : Fin n) :
    splitQ r t F k v = v ∨ splitQ r t F k v = (F v).front k := by
  unfold splitQ
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma splitDirect (p : Fin n → EuclideanSpace ℝ (Fin d)) (k : Bool)
    (hv : (F v).live = true) (hf : CanSplit r t F k v) :
    price p F (fun _ => k) (splitQ r t F k) v = major p v (F v) := by
  rw [price, if_pos hv, splitQ, if_pos hf]
  exact twoRadii p v (F v) k

private lemma threePrices (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) (v : Fin n)
    (hs : dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi)) :
    price p F (fun _ => false) (plainQ F) v +
      price p F (fun _ => false) (splitQ r t F false) v +
      price p F (fun _ => true) (splitQ r t F true) v ≤
        4 * major p v (F v) + lowMass p t F v / 2 := by
  cases hv : (F v).live with
  | false =>
    simp [price, hv, lowMass, majorIdle (h v) p hv]
  | true =>
    have hp : price p F (fun _ => false) (plainQ F) v ≤
        dist (p v) (p (F v).lo) + major p v (F v) :=
      ownBound p (k := fun _ => false) (q := plainQ F) hv (Or.inr rfl)
    have h0 : price p F (fun _ => false) (splitQ r t F false) v ≤
        dist (p v) (p (F v).lo) + major p v (F v) :=
      ownBound p (k := fun _ => false) (q := splitQ r t F false) hv (splitOwn r t F false v)
    have h1 : price p F (fun _ => true) (splitQ r t F true) v ≤
        dist (p v) (p (F v).hi) + major p v (F v) :=
      ownBound p (k := fun _ => true) (q := splitQ r t F true) hv (splitOwn r t F true v)
    have eq : major p v (F v) = dist (p v) (p (F v).lo) + dist (p v) (p (F v).hi) := rfl
    by_cases hl : LowChild t F v
    · rw [lowMass, if_pos hl]
      linarith only [hs, hp, h0, h1, eq]
    rw [lowMass, if_neg hl]
    rcases oneSplit h hl with hf | hf
    · linarith only [hp, h1, eq, splitDirect p false hv hf]
    · linarith only [hp, h0, eq, hs, splitDirect p true hv hf]

private lemma splitTotal (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v)) (hs : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (Z : ℝ) (bad : ∀ C : ℝ, HasTree p r C → Z < C) :
    3 * Z < 4 * (∑ v, major p v (F v)) + (∑ v, lowMass p t F v) / 2 +
      6 * ∑ v, minor p v (F v) := by
  have hp := bad _ (branchTree p ht h (plainSafe h))
  have h0 := bad _ (branchTree p ht h (splitSafe h false))
  have h1 := bad _ (branchTree p ht h (splitSafe h true))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun v _ => threePrices p h v (hs v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hh
  linarith only [hp, h0, h1, hh]

end Split

/- A matching on active centers. A fixed point is unmatched. The extra
unit in the maximized quantity rules out two adjacent unmatched centers
even when both pairs of radii have total length zero. -/

section Matching

variable {n d : ℕ} {r x y : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private def Eligible (t : Fin n → Fin n) (F : Fin n → Plan n) (x y : Fin n) : Prop :=
  x ≠ y ∧ (F x).live = true ∧ (F y).live = true ∧ Near t F x y

private lemma Eligible.flip (h : Eligible t F x y) : Eligible t F y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.flip⟩

private structure Pairing (t : Fin n → Fin n) (F : Fin n → Plan n)
    (m : Fin n → Fin n) : Prop where
  inv : Function.Involutive m
  edge : ∀ x, m x ≠ x → Eligible t F x (m x)

private def trade (m : Fin n → Fin n) (x y w : Fin n) :=
  if w = x then y else if w = y then x else if w = m y then w else m w

private lemma tradePair (hm : Pairing t F m) (hx : m x = x) (he : Eligible t F x y) :
    Pairing t F (trade m x y) := by
  have hne := he.1
  have gx : trade m x y x = y := by simp [trade]
  have gy : trade m x y y = x := by simp [trade, hne.symm]
  constructor
  · intro w
    by_cases hwx : w = x
    · rw [hwx, gx, gy]
    by_cases hwy : w = y
    · rw [hwy, gy, gx]
    by_cases hwz : w = m y
    · have hh : trade m x y w = w := by simp only [trade, if_neg hwx, if_neg hwy, if_pos hwz]
      rw [hh, hh]
    have e1 : m w ≠ x := fun H => hwx (hm.inv.injective (H.trans hx.symm))
    have e2 : m w ≠ y := fun H => hwz ((hm.inv w).symm.trans (congrArg m H))
    have e3 : m w ≠ m y := fun H => hwy (hm.inv.injective H)
    have hh : trade m x y w = m w := by simp [trade, hwx, hwy, hwz]
    rw [hh]
    simp only [trade, if_neg e1, if_neg e2, if_neg e3, hm.inv w]
  · intro w hne'
    by_cases hwx : w = x
    · rw [hwx, gx]
      exact he
    by_cases hwy : w = y
    · rw [hwy, gy]
      exact he.flip
    by_cases hwz : w = m y
    · exact False.elim (hne' (by simp only [trade, if_neg hwx, if_neg hwy, if_pos hwz]))
    have hh : trade m x y w = m w := by simp [trade, hwx, hwy, hwz]
    rw [hh] at hne' ⊢
    exact hm.edge w hne'

private noncomputable def reward (B : Fin n → ℝ) (m : Fin n → Fin n) (x : Fin n) :=
  if m x = x then 0 else B x + 1

private noncomputable def earned (B : Fin n → ℝ) (m : Fin n → Fin n) (x : Fin n) :=
  if m x = x then 0 else B x

private lemma earnedNonneg {B : Fin n → ℝ} (hB : ∀ v, 0 ≤ B v)
    (m : Fin n → Fin n) (v : Fin n) : 0 ≤ earned B m v := by
  unfold earned
  split
  · exact le_rfl
  · exact hB v

private lemma tradeValue (hm : Function.Involutive m) (hx : m x = x) (hne : x ≠ y)
    (B : Fin n → ℝ) :
    (∑ w, reward B (trade m x y) w) = (∑ w, reward B m w) + (B x + 1) +
      (if m y = y then B y + 1 else -(B (m y) + 1)) := by
  let A := if m y = y then B y + 1 else -(B (m y) + 1)
  have hz : m y ≠ x := fun e => hne.symm (hm.injective (e.trans hx.symm))
  have step : ∀ w, reward B (trade m x y) w =
      reward B m w + (if w = x then B x + 1 else 0) + (if w = m y then A else 0) := by
    intro w
    by_cases hwx : w = x
    · subst w
      simp [reward, trade, hx, hne.symm, hz.symm]
    by_cases hwy : w = y
    · subst w
      by_cases e : m y = y
      · simp [reward, trade, hne, hne.symm, e, A]
      · simp [reward, trade, hne, hne.symm, e, Ne.symm e]
    by_cases hwz : w = m y
    · subst w
      simp [reward, trade, hz, hwy, Ne.symm hwy, hm y, A]
    simp [reward, trade, hwx, hwy, hwz]
  calc
    _ = ∑ w, (reward B m w + (if w = x then B x + 1 else 0) +
        (if w = m y then A else 0)) := Finset.sum_congr rfl (fun w _ => step w)
    _ = _ := by simp [Finset.sum_add_distrib, A]

private lemma bestPair (t : Fin n → Fin n) (F : Fin n → Plan n)
    (B : Fin n → ℝ) (hB : ∀ v, 0 ≤ B v) :
    ∃ m : Fin n → Fin n, Pairing t F m ∧
      ∀ x y, m x = x → Eligible t F x y → m y ≠ y ∧ B x ≤ B (m y) := by
  classical
  let candidates : Finset (Fin n → Fin n) := Finset.univ.filter (Pairing t F)
  have idle : Pairing t F id := ⟨fun _ => rfl, fun _ h => False.elim (h rfl)⟩
  have hn : candidates.Nonempty :=
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idle⟩⟩
  obtain ⟨m, hm, best⟩ := candidates.exists_max_image (fun f => ∑ v, reward B f v) hn
  have hp : Pairing t F m := (Finset.mem_filter.mp hm).2
  refine ⟨m, hp, ?_⟩
  intro x y hx he
  have hmem : trade m x y ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, tradePair hp hx he⟩
  have hh : (∑ v, reward B (trade m x y) v) ≤ ∑ v, reward B m v := best _ hmem
  rw [tradeValue hp.inv hx he.1] at hh
  by_cases hy : m y = y
  · rw [if_pos hy] at hh
    linarith only [hh, hB x, hB y]
  rw [if_neg hy] at hh
  exact ⟨hy, by linarith only [hh]⟩

private lemma captureHalf (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) :
    ∃ m : Fin n → Fin n, Pairing t F m ∧
      (∑ v, lowMass p t F v) ≤ 2 * ∑ v, earned (fun x => major p x (F x)) m v := by
  let B := fun v => major p v (F v)
  have hB : ∀ v, 0 ≤ B v := fun v => majorNonneg p v (F v)
  obtain ⟨m, hm, win⟩ := bestPair t F B hB
  let U := Finset.univ.filter fun v => LowChild t F v ∧ (F v).live = true ∧ m v = v
  have info : ∀ v ∈ U, m (t v) ≠ t v ∧ B v ≤ B (m (t v)) := by
    intro v hv
    obtain ⟨hl, ha, hf⟩ := (Finset.mem_filter.mp hv).2
    exact win v (t v) hf ⟨(lowInfo h hl).2, ha, hl.1, Or.inl ⟨rfl, hl⟩⟩
  let f := fun x => m (t x)
  have hinj : Set.InjOn f (↑U : Set (Fin n)) := by
    intro x hx y hy he
    have eq : t x = t y := hm.inv.injective he
    obtain ⟨hl, ha, hf⟩ := (Finset.mem_filter.mp (show x ∈ U from hx)).2
    obtain ⟨hl', ha', hf'⟩ := (Finset.mem_filter.mp (show y ∈ U from hy)).2
    by_contra hne
    have hadj : Eligible t F x y := ⟨hne, ha, ha', Or.inr (Or.inr ⟨eq, hl, hl'⟩)⟩
    exact (win x y hf hadj).1 hf'
  have bound : (∑ x ∈ U, B x) ≤ ∑ v, earned B m v := by
    calc
      _ ≤ ∑ v ∈ U, earned B m (f v) := by
        refine Finset.sum_le_sum ?_
        intro v hv
        obtain ⟨hne, hh⟩ := info v hv
        have hnf : m (f v) ≠ f v := by
          change m (m (t v)) ≠ m (t v)
          rw [hm.inv (t v)]
          exact hne.symm
        rw [earned, if_neg hnf]
        exact hh
      _ = ∑ v ∈ U.image f, earned B m v := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => earnedNonneg hB m v)
  have hpart : (∑ v, lowMass p t F v) ≤
      ∑ v, ((if v ∈ U then B v else 0) + earned B m v) := by
    refine Finset.sum_le_sum ?_
    intro v _
    have hs : 0 ≤ (if v ∈ U then B v else (0 : ℝ)) := by
      split
      · exact hB v
      · exact le_rfl
    have he := earnedNonneg hB m v
    by_cases hl : LowChild t F v
    · rw [lowMass, if_pos hl]
      cases ha : (F v).live with
      | false =>
        rw [majorIdle (h v) p ha]
        exact add_nonneg hs he
      | true =>
        by_cases hf : m v = v
        · have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, ha, hf⟩
          rw [if_pos hv]
          exact le_add_of_nonneg_right he
        · rw [earned, if_neg hf]
          exact le_add_of_nonneg_left hs
    · rw [lowMass, if_neg hl]
      exact add_nonneg hs he
  have he : Finset.univ.filter (fun v => v ∈ U) = U := by ext; simp
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, he] at hpart
  refine ⟨m, hm, ?_⟩
  change (∑ v, lowMass p t F v) ≤ 2 * ∑ v, earned B m v
  linarith only [hpart, bound]

end Matching

/- For a matched pair, use the ordinary paths, or connect the far end
of the second path to either tip of the first star. Translate the two
centers together to bound the sum of the three variable edges. -/

section PairGeometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma perimeterSquare (a b z : E) :
    (dist a b + dist a z + dist b z) ^ 2 ≤ 9 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖z‖ ^ 2) := by
  have h : dist a b ^ 2 + dist a z ^ 2 + dist b z ^ 2 ≤
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖z‖ ^ 2) := by
    have e := sq_nonneg ‖a + b + z‖
    simp only [norm_add_sq_real,inner_add_left,dist_eq_norm,norm_sub_sq_real] at e ⊢
    linear_combination e
  linear_combination 3 * h +
    sq_nonneg (dist a b - dist a z) + sq_nonneg (dist a b - dist b z) +
    sq_nonneg (dist a z - dist b z)

private lemma shiftDistance (a b p q : E) :
    dist a b ≤ dist (a - p) (b - q) + dist p q := by
  have e : a - b = (a - p - (b - q)) + (p - q) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e]
  exact norm_add_le _ _

private lemma throughCenter (p a b : E) :
    dist a b ≤ dist p a + dist p b := by
  rw [dist_comm p a]
  exact dist_triangle a p b

private lemma pairSquares (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) (hxy : c + d ≤ a + b)
    (hd : b - a ≤ (a + b) / 4) :
    a ^ 2 + b ^ 2 + d ^ 2 ≤ (9 * (a + b) / 10 + (d - c) / 2) ^ 2 := by
  have h1 := radiusSquare (sub_nonneg.mpr hab) hd
  have h2 := radiusSquare (add_nonneg hc (hc.trans hcd)) hxy
  have h3 : 0 ≤ 9 * (a + b) / 10 - (c + d) / 2 := by linarith only [ha, hab, hxy]
  have h4 := mul_nonneg h3 (sub_nonneg.mpr hcd)
  linear_combination (1/2) * h1 + (1/4) * h2 + h4 + (23/800) * sq_nonneg (a + b)

private lemma crossBound (p q a b z : E) (R : ℝ) (hr : 0 ≤ R)
    (hs : dist p a ^ 2 + dist p b ^ 2 + dist q z ^ 2 ≤ R ^ 2) :
    dist a b + dist z a + dist z b ≤ 3 * R + 2 * dist p q := by
  have ha : ‖a - p‖ = dist p a := by rw [dist_comm p a, dist_eq_norm]
  have hb : ‖b - p‖ = dist p b := by rw [dist_comm p b, dist_eq_norm]
  have hz : ‖z - q‖ = dist q z := by rw [dist_comm q z, dist_eq_norm]
  have hp := perimeterSquare (a - p) (b - p) (z - q)
  rw [ha, hb, hz] at hp
  have hh : dist (a - p) (b - p) + dist (a - p) (z - q) + dist (b - p) (z - q) ≤
      3 * R := by
    have h0 : 0 ≤ dist (a - p) (b - p) + dist (a - p) (z - q) + dist (b - p) (z - q) :=
      add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
    have hR : 0 ≤ 3 * R := by positivity
    apply (sq_le_sq₀ h0 hR).mp
    linear_combination hp + 9 * hs
  have h := shiftDistance a b p p
  rw [dist_self, add_zero] at h
  rw [dist_comm z a, dist_comm z b]
  linarith only [hh, h, shiftDistance a z p q, shiftDistance b z p q]

private lemma threeWays (p q a b c d : E) (Z : ℝ)
    (hab : dist p a ≤ dist p b) (hcd : dist q c ≤ dist q d)
    (hxy : dist q c + dist q d ≤ dist p a + dist p b)
    (he : Z = 29 / 20 * (dist p a + dist p b + (dist q c + dist q d)) + dist p q) :
    dist p a + dist a b + (dist q c + dist c d) ≤ Z ∨
    dist p a + dist d b + (dist q c + dist c d) ≤ Z ∨
    dist p b + dist d a + (dist q c + dist c d) ≤ Z := by
  have ha : 0 ≤ dist p a := dist_nonneg
  have hc : 0 ≤ dist q c := dist_nonneg
  have ht : 0 ≤ dist p q := dist_nonneg
  have hy := throughCenter q c d
  by_cases hdx : dist p b - dist p a ≤ (dist p a + dist p b) / 4
  · have hs := pairSquares _ _ _ _ ha hc hab hcd hxy hdx
    have hr : 0 ≤ 9 * (dist p a + dist p b) / 10 + (dist q d - dist q c) / 2 :=
      by linarith only [ha, hab, hcd]
    have hp := crossBound p q a b d _ hr hs
    by_contra! hn
    linarith only [hn.1, hn.2.1, hn.2.2, he, hp, hab, hxy, ht, hy]
  · left
    linarith only [throughCenter p a b, hy, ha, ht, hab, hcd, hxy, hdx, he]

end PairGeometry

section Decisions

variable {n d : ℕ} {r v w : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private inductive Action where
  | keep
  | joinHi
  | joinLo

private def Action.turn : Action → Bool
  | .joinLo => true
  | _ => false

private def Action.attach (i : Action) (a b : Plan n) : Fin n :=
  match i with
  | .keep => a.lo
  | _ => b.hi

private noncomputable def bid (p : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Fin n → Plan n) (v w : Fin n) (i : Action) : ℝ :=
  dist (p v) (p ((F v).front i.turn)) +
    dist (p (i.attach (F v) (F w))) (p ((F v).back i.turn))

private def Deal (p : Fin n → EuclideanSpace ℝ (Fin d)) (F : Fin n → Plan n)
    (v w : Fin n) (i j : Action) : Prop :=
  (i = .keep ∨ j = .keep) ∧ bid p F v w i + bid p F w v j ≤
    29 / 20 * (major p v (F v) + major p w (F w)) + dist (p v) (p w)

private lemma Deal.flip {p : Fin n → EuclideanSpace ℝ (Fin d)} {i j : Action}
    (h : Deal p F v w i j) : Deal p F w v j i := by
  refine ⟨h.1.symm, ?_⟩
  rw [dist_comm (p w) (p v), add_comm (major p w (F w)), add_comm (bid p F w v j)]
  exact h.2

private lemma largeFirst (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hvw : major p w (F w) ≤ major p v (F v)) :
    ∃ i j : Action, Deal p F v w i j := by
  have h := threeWays (p v) (p w) (p (F v).lo) (p (F v).hi)
    (p (F w).lo) (p (F w).hi) _ (ord v) (ord w) hvw rfl
  rcases h with h | h | h
  · exact ⟨.keep, .keep, Or.inl rfl, h⟩
  · exact ⟨.joinHi, .keep, Or.inr rfl, h⟩
  · exact ⟨.joinLo, .keep, Or.inr rfl, h⟩

private lemma localDeal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi)) (v w : Fin n) :
    ∃ i j : Action, Deal p F v w i j := by
  rcases le_total (major p w (F w)) (major p v (F v)) with hh | hh
  · exact largeFirst p ord hh
  · obtain ⟨i, j, hij⟩ := largeFirst p ord hh
    exact ⟨j, i, hij.flip⟩

private lemma decisions (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hm : Function.Involutive m) :
    ∃ a : Fin n → Action, (∀ v, m v = v → a v = .keep) ∧
      ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v)) := by
  choose i j hh using fun v => localDeal p ord v (m v)
  let a := fun v => if v < m v then i v else if m v < v then j (m v) else Action.keep
  refine ⟨a, ?_, ?_⟩
  · intro v hv
    simp [a, hv]
  intro v hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : a v = j (m v) := by simp [a, hlt, not_lt.mpr hlt.le]
    have h2 : a (m v) = i (m v) := by simp [a, hm v, hlt]
    have h0 := (hh (m v)).flip
    rw [hm v] at h0
    rw [h1, h2]
    exact h0
  · have h1 : a v = i v := by simp [a, hlt]
    have h2 : a (m v) = j v := by simp [a, hm v, hlt, not_lt.mpr hlt.le]
    rw [h1, h2]
    exact hh v

private def pairK (a : Fin n → Action) (v : Fin n) := (a v).turn

private def pairQ (F : Fin n → Plan n) (m : Fin n → Fin n) (a : Fin n → Action) (v : Fin n) :=
  (a v).attach (F v) (F (m v))

private lemma hooks {a : Fin n → Action} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hm : Pairing t F m) (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) (v : Fin n) :
    pairQ F m a v = (F v).front (pairK a v) ∨
    ((F (m v)).live = true ∧ Near t F v (m v) ∧
      pairQ F m a (m v) = (F (m v)).front (pairK a (m v)) ∧
      pairQ F m a v = (F (m v)).back (pairK a (m v))) := by
  by_cases he : a v = .keep
  · left
    simp [pairQ, pairK, he, Action.attach, Action.turn, Plan.front]
  have hn : m v ≠ v := fun h => he (hf v h)
  have ho := (hd v hn).1.resolve_left he
  obtain ⟨_, _, ha, hnear⟩ := hm.edge v hn
  right
  refine ⟨ha, hnear, ?_, ?_⟩
  · simp [pairQ, pairK, ho, Action.attach, Action.turn, Plan.front]
  · unfold pairQ pairK
    rw [ho]
    cases hv : a v with
    | keep => exact False.elim (he hv)
    | joinHi => rfl
    | joinLo => rfl

private lemma pairSafe {a : Fin n → Action} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ∀ v, Good r t v (F v)) (hm : Pairing t F m)
    (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) :
    Safe t F (pairK a) (pairQ F m a) := by
  have tag := hooks hm hf hd
  constructor
  · intro v hv
    rcases tag v with he | ⟨ha, _, _, he⟩
    · rw [he]
      exact frontNotLow h _ hv
    · rw [he]
      exact backNotLow h _ ha
  · intro v w hv hw he
    rcases tag v with ev | ⟨mv, _, _, ev⟩
    · rcases tag w with ew | ⟨mw, _, _, ew⟩
      · have eq := congrArg t (ev.symm.trans (he.trans ew))
        rw [((h v).frontKid (pairK a v) hv).2, ((h w).frontKid (pairK a w) hw).2] at eq
        exact eq
      · have eq := ev.symm.trans (he.trans ew)
        have hp := congrArg t eq
        rw [((h v).frontKid (pairK a v) hv).2, ((h (m w)).backKid (pairK a (m w)) mw).2] at hp
        rw [hp] at eq
        exact False.elim ((h (m w)).separate _ mw eq)
    · rcases tag w with ew | ⟨mw, _, _, ew⟩
      · have eq := ew.symm.trans (he.symm.trans ev)
        have hp := congrArg t eq
        rw [((h w).frontKid (pairK a w) hw).2, ((h (m v)).backKid (pairK a (m v)) mv).2] at hp
        rw [hp] at eq
        exact False.elim ((h (m v)).separate _ mv eq)
      · have eq := congrArg t (ev.symm.trans (he.trans ew))
        rw [((h (m v)).backKid (pairK a (m v)) mv).2,
          ((h (m w)).backKid (pairK a (m w)) mw).2] at eq
        exact hm.inv.injective eq
  · intro v _
    rcases tag v with hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨m v, hv⟩)

end Decisions

section Accounting

variable {n d : ℕ} {r v w : Fin n} {t m : Fin n → Fin n} {F : Fin n → Plan n}

private noncomputable def toll (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  if LowChild t F v then dist (p (t v)) (p v) else 0

private lemma tollNonneg (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : 0 ≤ toll p t F v := by
  unfold toll
  split
  · exact dist_nonneg
  · exact le_rfl

private lemma nearToll (p : Fin n → EuclideanSpace ℝ (Fin d)) (h : Near t F v w) :
    dist (p v) (p w) ≤ toll p t F v + toll p t F w := by
  rcases h with ⟨he, hv⟩ | ⟨he, hw⟩ | ⟨he, hv, hw⟩
  · have hc : dist (p v) (p w) = toll p t F v := by rw [toll, if_pos hv, he, dist_comm]
    rw [hc]
    exact le_add_of_nonneg_right (tollNonneg _ _ _ _)
  · have hc : dist (p v) (p w) = toll p t F w := by rw [toll, if_pos hw, he]
    rw [hc]
    exact le_add_of_nonneg_left (tollNonneg _ _ _ _)
  · simp only [toll, if_pos hv, if_pos hw, he]
    exact throughCenter _ _ _

private lemma tollTotal (p : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ∀ v, Good r t v (F v)) :
    (∑ v, toll p t F v) ≤ ∑ v, minor p v (F v) := by
  rw [← Finset.sum_fiberwise Finset.univ t (toll p t F)]
  refine Finset.sum_le_sum ?_
  intro v _
  have sub : (F v).side.toFinset ⊆ Finset.univ.filter (fun x => t x = v) := by
    intro x hx
    have hs := List.mem_toFinset.mp hx
    have ht := ((h v).kid.mp (Plan.stemIn false (Plan.sideIn hs false))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have eq : (∑ x ∈ (F v).side.toFinset, toll p t F x) =
      ∑ x ∈ Finset.univ.filter (fun x => t x = v), toll p t F x := by
    refine Finset.sum_subset sub ?_
    intro x hx hn
    have he := (Finset.mem_filter.mp hx).2
    have hne : ¬ LowChild t F x := by
      intro hl
      have hm := hl.2
      rw [he] at hm
      exact hn (List.mem_toFinset.mpr hm)
    rw [toll, if_neg hne]
  rw [← eq, minor, radialSum p v _ (h v).sideClean]
  refine Finset.sum_le_sum ?_
  intro x hx
  have he := (Finset.mem_filter.mp (sub hx)).2
  unfold toll
  split
  · exact le_of_eq (congrArg (fun y => dist (p y) (p x)) he)
  · exact dist_nonneg

private noncomputable def allowance (p : Fin n → EuclideanSpace ℝ (Fin d))
    (t m : Fin n → Fin n) (F : Fin n → Plan n) (v : Fin n) : ℝ :=
  3 / 2 * major p v (F v) - earned (fun x => major p x (F x)) m v / 20 + toll p t F v

private lemma pricePair (p : Fin n → EuclideanSpace ℝ (Fin d))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (hm : Pairing t F m) (a : Fin n → Action) (hf : ∀ v, m v = v → a v = .keep)
    (hd : ∀ v, m v ≠ v → Deal p F v (m v) (a v) (a (m v))) (v : Fin n) :
    price p F (pairK a) (pairQ F m a) v + price p F (pairK a) (pairQ F m a) (m v) ≤
    allowance p t m F v + allowance p t m F (m v) := by
  by_cases hv : m v = v
  · rw [hv]
    suffices hs : price p F (pairK a) (pairQ F m a) v ≤ allowance p t m F v from add_le_add hs hs
    rw [allowance, earned, if_pos hv]
    cases ha : (F v).live with
    | false =>
      have hn : ¬ (F v).live = true := by simp [ha]
      rw [price, if_neg hn]
      linarith only [majorNonneg p v (F v), tollNonneg p t F v]
    | true =>
      have he : pairQ F m a v = (F v).front (pairK a v) := by
        simp [pairQ, pairK, hf v hv, Action.attach, Action.turn, Plan.front]
      have hb := ownBound p (k := pairK a) (q := pairQ F m a) ha (Or.inr he)
      have hlo : (F v).front (pairK a v) = (F v).lo := by
        simp [pairK, hf v hv, Plan.front, Action.turn]
      rw [hlo] at hb
      have hoe : major p v (F v) = dist (p v) (p (F v).lo) + dist (p v) (p (F v).hi) := rfl
      linarith only [hb, hoe, ord v, tollNonneg p t F v]
  obtain ⟨_, lv, lw, hn⟩ := hm.edge v hv
  have hw : m (m v) ≠ m v := by rw [hm.inv v]; exact Ne.symm hv
  have he : ∀ x, (F x).live = true →
      price p F (pairK a) (pairQ F m a) x = bid p F x (m x) (a x) := by
    intro x hx
    simp only [price, if_pos hx, bid, pairK, pairQ]
  have hb := he (m v) lw
  rw [hm.inv v] at hb
  rw [he v lv, hb]
  simp only [allowance, earned, if_neg hv, if_neg hw]
  linarith only [(hd v hv).2, nearToll p hn]

private lemma sumMate (hm : Function.Involutive m) (f : Fin n → ℝ) :
    (∑ v, f (m v)) = ∑ v, f v := by
  refine Finset.sum_bij (fun v _ => m v) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ e => hm.injective e
  · exact fun v _ => ⟨m v, Finset.mem_univ _, hm v⟩

private lemma pairedTotal (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t)
    (h : ∀ v, Good r t v (F v))
    (ord : ∀ v, dist (p v) (p (F v).lo) ≤ dist (p v) (p (F v).hi))
    (Z : ℝ) (bad : ∀ C : ℝ, HasTree p r C → Z < C) :
    Z < 3 / 2 * (∑ v, major p v (F v)) - (∑ v, lowMass p t F v) / 40 +
      3 * ∑ v, minor p v (F v) := by
  obtain ⟨m, hm, hcap⟩ := captureHalf p h
  obtain ⟨a, hf, hd⟩ := decisions p ord hm.inv
  have hh := bad _ (branchTree p ht h (pairSafe h hm hf hd))
  have hc := Finset.sum_le_sum (s := Finset.univ) fun v _ => pricePair p ord hm a hf hd v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sumMate hm.inv (price p F (pairK a) (pairQ F m a)), sumMate hm.inv (allowance p t m F)] at hc
  simp only [allowance, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at hc
  linarith only [hh, hc, hcap, tollTotal p h]

/- The path construction saves on the minor edges. The other four
constructions save on the major edges. Use the paired one twice. -/

private lemma transformTree (p : Fin n → EuclideanSpace ℝ (Fin d)) (ht : RootedTree r t) :
    HasTree p r (1499999 / 1000000 * treeLength p r t) := by
  choose F h ord ho using fun v => starData p ht v
  let Z : ℝ := 1499999 / 1000000 * treeLength p r t
  change HasTree p r Z
  by_contra hn
  have bad : ∀ C : ℝ, HasTree p r C → Z < C := by
    intro C hh
    obtain ⟨u, hu, hd, hc⟩ := hh
    exact lt_of_not_ge (fun he => hn ⟨u, hu, hd, hc.trans he⟩)
  have h1 := bad _ (pathTree p ht F ho)
  have h2 := splitTotal p ht h ord Z bad
  have h3 := pairedTotal p ht h ord Z bad
  have hnB : 0 ≤ ∑ v, major p v (F v) :=
    Finset.sum_nonneg (fun v _ => majorNonneg p v (F v))
  have hnG : 0 ≤ ∑ v, minor p v (F v) :=
    Finset.sum_nonneg (fun v _ => minorNonneg p v (F v))
  have hH : (∑ v, lowMass p t F v) ≤ ∑ v, major p v (F v) := by
    refine Finset.sum_le_sum ?_
    intro v _
    unfold lowMass
    split
    · exact le_rfl
    · exact majorNonneg p v (F v)
  have hz : Z = 1499999 / 1000000 *
      ((∑ v, major p v (F v)) + ∑ v, minor p v (F v)) := by
    unfold Z
    rw [treeValue p r t F h]
  have combined : 45505 * Z < 1365149 / 20 *
      ((∑ v, major p v (F v)) + ∑ v, minor p v (F v)) := by
    linear_combination 45500 * h1 + h2 + 2 * h3 + (9/20) * hH
  linarith only [combined, hnB, hnG, hz]

end Accounting

end OMA.S_e_deg3_emst_ratio

open OMA.S_e_deg3_emst_ratio

theorem OMA.solution : type_of% @OMA.S_e_deg3_emst_ratio.main := by
  classical
  intro d n p r
  let trees : Finset (Fin n → Fin n) := Finset.univ.filter (RootedTree r)
  have star : RootedTree r (fun _ => r) := ⟨rfl, fun _ => ⟨1, rfl⟩⟩
  have nonempty : trees.Nonempty :=
    ⟨fun _ => r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, star⟩⟩
  obtain ⟨t, ht, hmin⟩ := trees.exists_min_image (treeLength p r) nonempty
  have ht' : RootedTree r t := (Finset.mem_filter.mp ht).2
  obtain ⟨u, hu, hd, hc⟩ := transformTree p ht'
  refine ⟨u, hu, hd, ?_⟩
  intro v hv
  have hm : v ∈ trees := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  exact hc.trans (mul_le_mul_of_nonneg_left (hmin v hm) (by norm_num))

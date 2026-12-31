import OMAStatements.S_mo_223636

/-!
Exact Dehn functions via substitutions, finite differences and products
=====================================================================

Astra (OpenAI Codex) did the mathematics and formalization.
@JohnnyHBomb provided computing resources. Source MathOverflow 223636,
statement by @deepqntm. The parity issue for the square presentation was
also noted in the desk discussion by @perturbedmuffin.

This reduction proves the entire degree one case and gives an explicit
quadratic model. The two remaining questions are existence of one model
per realized higher degree and descent from direct products.

1. Exact change of scale (transform, dilate, linearize).

Given any finite presentation with Dehn function D, a nonnegative L and
a positive K, adjoin y with relator y, and for every old free-group word
w of reduced length at most L a fresh letter a(w) with relator

    a(w) w⁻¹ (y^(K-1))⁻¹.

This includes the empty word. The new presentation defines the same
group and its Dehn function at n is exactly

    max { D(j + L t) + K t | j + t ≤ n }.

Rewrite the t new letters, then fill the old projection. For the reverse
inequality encode a worst old word with j ordinary letters and t blocks.
Charge y by 1, each new block letter by K and old letters by zero. Each
cell either spends one unit of projected area or changes the charge by
one. These lower bounds add. Empty blocks allow padding to t letters.

For L positive the answer is D(Ln)+Kn. Thus it suffices to find a
polynomial on the sufficiently large multiples of one positive integer.
For L zero and D(n) ≤ Kn the answer is Kn, proving degree_one.

2. Direct products (pair_presentation, product_rule, absorb).

If D(n) = p(n) for n positive, deg p = d ≥ 2 and a second group has
Dehn function E of order at most n^d, the product admits the exact
polynomial p(Ln)+n for a sufficiently large L. Give only the first
factor new block letters. With i first-factor and j second-factor
letters the cost is at most D(Li)+E(j)+Lij+i. The term Lij pays for
commuting the two alphabets. A uniform polynomial increment estimate
shows this is at most D(L(i+j))+i+j. Handle D(0)=0 separately since
p can have a constant term. The all-block words attain the bound.

3. The square lattice (flat_plane, exact_grid).

For the standard presentation, 16 D(n) ≤ n² and D(4r)=r². Two
horizontal sweeps of a closed word with A horizontal and B vertical
letters cost together at most B times the horizontal width, which is
at most A/2. Conversely a shear and translation action records the
area of a square, with each cell changing height by one. Dilation by
four yields a presentation of the free abelian group of rank two with
Dehn function n²+n at every length. This gives the quadratic model.

4. A sign criterion (exact_of_sign, sign_of_exact).

For d ≥ 2 one may ask just for eventual monotonicity, in either
direction, of the d-th finite difference on the multiples of some L.
Presentation invariance is proved by explicit substitutions. The
integer differences stabilize by the growth bound and nonnegativity.
Integrating by subtracting monomials gives eventual polynomial behavior.
The lower growth type forces degree d. Apply part 1.

The remaining statements H1 and H2 need no prescribed polynomial on
the output presentation. H1 asks for one example for each degree at
least three that actually occurs. By part 2, every target of that
degree becomes exact on taking a product with the model. H2 asks
whether the sign criterion descends to that factor. Neither assertion
in general is presumed here.
-/

namespace OMA.R_mo_223636_R1

open OMA.S_mo_223636

namespace Filling

variable {k : ℕ} {R : Set (FreeGroup (Fin k))} {x y : FreeGroup (Fin k)}

lemma inverse_cell (hx : x ∈ conjRels R) : x⁻¹ ∈ conjRels R := by
  obtain ⟨g,r,hr,h|h⟩ := hx
  · exact ⟨g,r,hr,Or.inr (by rw [h]; group)⟩
  · exact ⟨g,r,hr,Or.inl (by rw [h]; group)⟩

lemma one_cell (h : x ∈ R) : x ∈ conjRels R :=
  ⟨1,x,h,Or.inl (by simp)⟩

lemma rotate_cell (g : FreeGroup (Fin k)) (h : x ∈ conjRels R) :
    g * x * g⁻¹ ∈ conjRels R := by
  obtain ⟨a,r,hr,h|h⟩ := h
  · exact ⟨g*a,r,hr,Or.inl (by rw [h]; group)⟩
  · exact ⟨g*a,r,hr,Or.inr (by rw [h]; group)⟩

lemma cell_mem (h : x ∈ conjRels R) : x ∈ Subgroup.normalClosure R := by
  obtain ⟨a,r,hr,rfl|rfl⟩ := h
  · exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure hr) _
  · exact Subgroup.normalClosure_normal.conj_mem _
      ((Subgroup.normalClosure R).inv_mem (Subgroup.subset_normalClosure hr)) _

lemma reverse_cells {l : List (FreeGroup (Fin k))} (h : ∀ r ∈ l, r ∈ conjRels R) :
    ∀ r ∈ (l.map fun a => a⁻¹).reverse, r ∈ conjRels R := by
  intro r hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
  exact inverse_cell (h _ hy)

/-- Existence of a finite filling must be proved before taking the minimum. -/
lemma cells (h : x ∈ Subgroup.normalClosure R) :
    ∃ l : List (FreeGroup (Fin k)), (∀ r ∈ l, r ∈ conjRels R) ∧ l.prod = x := by
  change x ∈ Subgroup.closure (Group.conjugatesOfSet R) at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r,hr,he⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,hg⟩ := isConj_iff.mp he
    exact ⟨[x],by simpa using (show x ∈ conjRels R from ⟨g,r,hr,Or.inl hg.symm⟩),by simp⟩
  | one => exact ⟨[],by simp,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨m,hm,rfl⟩ := hy
    refine ⟨l ++ m,fun r hr => ?_,List.prod_append⟩
    exact (List.mem_append.mp hr).elim (hl r) (hm r)
  | inv x _ hx =>
    obtain ⟨l,hl,rfl⟩ := hx
    exact ⟨_,reverse_cells hl,(List.prod_inv_reverse l).symm⟩

lemma minimal (h : x ∈ Subgroup.normalClosure R) :
    ∃ l : List (FreeGroup (Fin k)), l.length = area R x ∧
      (∀ r ∈ l, r ∈ conjRels R) ∧ l.prod = x := by
  obtain ⟨l,hl,hx⟩ := cells h
  exact Nat.sInf_mem (s := {m | ∃ t : List (FreeGroup (Fin k)), t.length = m ∧
    (∀ r ∈ t, r ∈ conjRels R) ∧ t.prod = x}) ⟨_,l,rfl,hl,hx⟩

lemma cost {l : List (FreeGroup (Fin k))} (h : ∀ r ∈ l, r ∈ conjRels R)
    (he : l.prod = x) : area R x ≤ l.length :=
  Nat.sInf_le ⟨l,rfl,h,he⟩

@[simp] lemma cost_one (R : Set (FreeGroup (Fin k))) : area R 1 = 0 :=
  Nat.eq_zero_of_le_zero (cost (l := []) (by simp) rfl)

lemma cost_cell (h : x ∈ conjRels R) : area R x ≤ 1 :=
  cost (l := [x]) (by simpa using h) (by simp)

lemma cost_mul (h : x ∈ Subgroup.normalClosure R) (h' : y ∈ Subgroup.normalClosure R) :
    area R (x*y) ≤ area R x + area R y := by
  obtain ⟨l,hl,ll,rfl⟩ := minimal h
  obtain ⟨m,hm,mm,rfl⟩ := minimal h'
  rw [← hl, ← hm, ← List.length_append]
  refine cost (fun r hr => ?_) List.prod_append
  exact (List.mem_append.mp hr).elim (ll r) (mm r)

lemma cost_inv (h : x ∈ Subgroup.normalClosure R) : area R x⁻¹ ≤ area R x := by
  obtain ⟨l,hl,ll,rfl⟩ := minimal h
  have := cost (reverse_cells ll) (List.prod_inv_reverse l).symm
  simpa only [List.length_reverse,List.length_map,hl] using this

lemma cost_conj (h : x ∈ Subgroup.normalClosure R) (g : FreeGroup (Fin k)) :
    area R (g*x*g⁻¹) ≤ area R x := by
  obtain ⟨l,hl,ll,rfl⟩ := minimal h
  have hall : ∀ r ∈ l.map (MulAut.conj g), r ∈ conjRels R := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact rotate_cell g (ll _ hy)
  have he : (l.map (MulAut.conj g)).prod = g*l.prod*g⁻¹ := by
    rw [← map_list_prod, MulAut.conj_apply]
  simpa only [List.length_map,hl] using cost hall he

end Filling

namespace Filling

variable {k : ℕ} {R : Set (FreeGroup (Fin k))} {x y : FreeGroup (Fin k)}

lemma short_finite (k n : ℕ) : {w : FreeGroup (Fin k) | w.toWord.length ≤ n}.Finite :=
  (List.finite_length_le (Fin k × Bool) n).preimage FreeGroup.toWord_injective.injOn

lemma values_bdd (R : Set (FreeGroup (Fin k))) (n : ℕ) :
    BddAbove (area R '' {w | w.toWord.length ≤ n ∧ w ∈ Subgroup.normalClosure R}) :=
  (((short_finite k n).subset fun _ h => h.1).image (area R)).bddAbove

lemma at_most {n : ℕ} (h : x ∈ Subgroup.normalClosure R) (hlen : x.toWord.length ≤ n) :
    area R x ≤ dehn R n :=
  le_csSup (values_bdd R n) ⟨x,⟨hlen,h⟩,rfl⟩

lemma worst (R : Set (FreeGroup (Fin k))) (n : ℕ) :
    ∃ x, x.toWord.length ≤ n ∧ x ∈ Subgroup.normalClosure R ∧ area R x = dehn R n := by
  have one : (1 : FreeGroup (Fin k)).toWord.length ≤ n := by simp
  obtain ⟨w,⟨hl,hm⟩,he⟩ := Nat.sSup_mem (s := area R ''
    {w | w.toWord.length ≤ n ∧ w ∈ Subgroup.normalClosure R})
    ⟨_,1,⟨one,(Subgroup.normalClosure R).one_mem⟩,rfl⟩ (values_bdd R n)
  exact ⟨w,hl,hm,he⟩

lemma monotone_dehn (R : Set (FreeGroup (Fin k))) : Monotone (dehn R) := by
  intro a b hab
  obtain ⟨w,hl,hm,he⟩ := worst R a
  exact he ▸ at_most hm (hl.trans hab)

@[simp] lemma zero_dehn (R : Set (FreeGroup (Fin k))) : dehn R 0 = 0 := by
  obtain ⟨x,hx,_,he⟩ := worst R 0
  have h : x = 1 := FreeGroup.toWord_eq_nil_iff.mp
    (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx))
  rw [← he, h, cost_one]

lemma len_mul (x y : FreeGroup (Fin k)) :
    (x*y).toWord.length ≤ x.toWord.length + y.toWord.length := by
  simpa only [List.length_append] using (FreeGroup.toWord_mul_sublist x y).length_le

lemma len_mk (l : List (Fin k × Bool)) : (FreeGroup.mk l).toWord.length ≤ l.length := by
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red.length_le

lemma len_inv (x : FreeGroup (Fin k)) : (x⁻¹).toWord.length = x.toWord.length := by
  rw [FreeGroup.toWord_inv,FreeGroup.invRev_length]

lemma map_cell {m : ℕ} {T : Set (FreeGroup (Fin m))}
    (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (he : Set.MapsTo e R T)
    (hx : x ∈ conjRels R) : e x ∈ conjRels T := by
  obtain ⟨a,r,hr,rfl|rfl⟩ := hx
  · exact ⟨e a,e r,he hr,Or.inl (by simp)⟩
  · exact ⟨e a,e r,he hr,Or.inr (by simp)⟩

lemma map_fill {m : ℕ} {T : Set (FreeGroup (Fin m))}
    (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (he : Set.MapsTo e R T)
    (hx : x ∈ Subgroup.normalClosure R) :
    e x ∈ Subgroup.normalClosure T ∧ area T (e x) ≤ area R x := by
  obtain ⟨l,hl,ll,rfl⟩ := minimal hx
  have hall : ∀ r ∈ l.map e, r ∈ conjRels T := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    exact map_cell e he (ll _ hy)
  constructor
  · rw [map_list_prod]
    exact (Subgroup.normalClosure T).list_prod_mem fun r hr => cell_mem (hall r hr)
  · simpa only [List.length_map,hl] using cost hall (map_list_prod e l).symm

end Filling

namespace Filling

open Multiplicative

variable {k m : ℕ} {R : Set (FreeGroup (Fin k))} {T : Set (FreeGroup (Fin m))}
  (p : FreeGroup (Fin m) →* FreeGroup (Fin k)) (H : FreeGroup (Fin m) →* Multiplicative ℤ)

/-- A cell either survives projection and has charge zero, or disappears
under projection and has charge at most one. -/
lemma cell_budget
    (hs : ∀ r ∈ T, (p r ∈ R ∧ toAdd (H r) = 0) ∨ (p r = 1 ∧ (toAdd (H r) = 1 ∨ toAdd (H r) = 0)))
    {w : FreeGroup (Fin m)} (hw : w ∈ conjRels T) :
    p w ∈ Subgroup.normalClosure R ∧ (area R (p w) : ℤ) + toAdd (H w) ≤ 1 := by
  obtain ⟨g,r,hr,he⟩ := hw
  rcases hs r hr with ⟨h,h₀⟩ | ⟨h,h₁⟩
  · have hcell : p w ∈ conjRels R := by
      rcases he with e|e
      · exact ⟨p g,p r,h,Or.inl (by simp [e])⟩
      · exact ⟨p g,p r,h,Or.inr (by simp [e])⟩
    have hz : toAdd (H w) = 0 := by
      rcases he with e|e <;> simp [e,h₀]
    refine ⟨cell_mem hcell,?_⟩
    rw [hz,add_zero]
    exact_mod_cast cost_cell hcell
  · have hz : p w = 1 := by rcases he with e|e <;> simp [e,h]
    rw [hz,cost_one]
    refine ⟨(Subgroup.normalClosure R).one_mem,?_⟩
    rcases h₁ with h₁|h₁ <;> rcases he with e|e <;> simp [e,h₁]

/-- The two lower bounds add. Counting projected area and charge separately
and then taking the larger of the two would lose the linear correction. -/
theorem charge_bound_le
    (hs : ∀ r ∈ T, (p r ∈ R ∧ toAdd (H r) = 0) ∨ (p r = 1 ∧ (toAdd (H r) = 1 ∨ toAdd (H r) = 0)))
    {w : FreeGroup (Fin m)} (hw : w ∈ Subgroup.normalClosure T) :
    p w ∈ Subgroup.normalClosure R ∧ (area R (p w) : ℤ) + toAdd (H w) ≤ area T w := by
  obtain ⟨l,hl,hc,rfl⟩ := minimal hw
  rw [← hl]
  clear hl hw
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := cell_budget p H hs (hc x List.mem_cons_self)
    have h := ih fun r hr => hc r (List.mem_cons_of_mem _ hr)
    rw [List.prod_cons, map_mul, map_mul, toAdd_mul, List.length_cons]
    have := cost_mul hx.1 h.1
    exact ⟨(Subgroup.normalClosure R).mul_mem hx.1 h.1,by omega⟩

theorem charge_bound
    (hs : ∀ r ∈ T, (p r ∈ R ∧ toAdd (H r) = 0) ∨ (p r = 1 ∧ toAdd (H r) = 1))
    {w : FreeGroup (Fin m)} (hw : w ∈ Subgroup.normalClosure T) :
    p w ∈ Subgroup.normalClosure R ∧ (area R (p w) : ℤ) + toAdd (H w) ≤ area T w :=
  charge_bound_le p H (fun r hr => (hs r hr).imp_right
    (fun h => ⟨h.1,Or.inl h.2⟩)) hw

lemma len_cover (p : FreeGroup (Fin m) →* FreeGroup (Fin k))
    (e : FreeGroup (Fin k) →* FreeGroup (Fin m))
    {x : FreeGroup (Fin m)} (h : x * (e (p x))⁻¹ ∈ Subgroup.normalClosure T)
    (he : Set.MapsTo e R T) (hx : p x ∈ Subgroup.normalClosure R) :
    x ∈ Subgroup.normalClosure T ∧ area T x ≤ area T (x * (e (p x))⁻¹) + area R (p x) := by
  have hy := map_fill e he hx
  have h₁ := (Subgroup.normalClosure T).mul_mem h hy.1
  have h₂ := (cost_mul h hy.1).trans (Nat.add_le_add_left hy.2 _)
  rw [inv_mul_cancel_right] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Filling

namespace Filling

variable {m : ℕ} {T : Set (FreeGroup (Fin m))} {x y u v : FreeGroup (Fin m)}

/-- Rewrite two consecutive factors independently. -/
lemma edit_product (h : x*y⁻¹ ∈ Subgroup.normalClosure T)
    (h' : u*v⁻¹ ∈ Subgroup.normalClosure T) :
    x*u*(y*v)⁻¹ ∈ Subgroup.normalClosure T ∧
    area T (x*u*(y*v)⁻¹) ≤ area T (x*y⁻¹) + area T (u*v⁻¹) := by
  have hc := Subgroup.normalClosure_normal.conj_mem _ h' y
  rw [show x*u*(y*v)⁻¹ = (x*y⁻¹) * (y*(u*v⁻¹)*y⁻¹) by group]
  exact ⟨(Subgroup.normalClosure T).mul_mem h hc,
    (cost_mul h hc).trans (Nat.add_le_add_left (cost_conj h' y) _)⟩

lemma edit_inverse (h : x*y⁻¹ ∈ Subgroup.normalClosure T) :
    x⁻¹*(y⁻¹)⁻¹ ∈ Subgroup.normalClosure T ∧
    area T (x⁻¹*(y⁻¹)⁻¹) ≤ area T (x*y⁻¹) := by
  have hi := (Subgroup.normalClosure T).inv_mem h
  have h₁ := Subgroup.normalClosure_normal.conj_mem _ hi x⁻¹
  have h₂ := (cost_conj hi x⁻¹).trans (cost_inv h)
  rw [show x⁻¹*(x*y⁻¹)⁻¹*(x⁻¹)⁻¹ = x⁻¹*(y⁻¹)⁻¹ by group] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma cost_power (h : x ∈ T) (n : ℕ) :
    x^n ∈ Subgroup.normalClosure T ∧ area T (x^n) ≤ n := by
  have hx : x ∈ Subgroup.normalClosure T := Subgroup.subset_normalClosure h
  refine ⟨(Subgroup.normalClosure T).pow_mem hx _,?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (cost_mul ((Subgroup.normalClosure T).pow_mem hx n) hx).trans
      (Nat.add_le_add ih (cost_cell (one_cell h)))

lemma single_inv (a : Fin m) : FreeGroup.mk [(a,false)] = (FreeGroup.of a)⁻¹ := by
  rw [FreeGroup.of,FreeGroup.inv_mk]
  rfl

lemma edit_word {k L K : ℕ}
    (p : FreeGroup (Fin m) →* FreeGroup (Fin k))
    (e : FreeGroup (Fin k) →* FreeGroup (Fin m))
    (h : ∀ a : Fin m, let x := FreeGroup.of a
      ∃ j t : ℕ, j+t=1 ∧ (p x).toWord.length ≤ j+L*t ∧
        x*(e (p x))⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*(e (p x))⁻¹) ≤ K*t)
    (w : FreeGroup (Fin m)) :
    ∃ j t : ℕ, j+t=w.toWord.length ∧ (p w).toWord.length ≤ j+L*t ∧
      w*(e (p w))⁻¹ ∈ Subgroup.normalClosure T ∧ area T (w*(e (p w))⁻¹) ≤ K*t := by
  have letters (a : Fin m) (b : Bool) :
      let x := FreeGroup.mk [(a,b)]
      ∃ j t : ℕ, j+t=1 ∧ (p x).toWord.length ≤ j+L*t ∧
        x*(e (p x))⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*(e (p x))⁻¹) ≤ K*t := by
    cases b with
    | true => exact h a
    | false =>
      obtain ⟨j,t,hjt,hp,hm,ha⟩ := h a
      dsimp only
      rw [single_inv,map_inv,len_inv,map_inv]
      exact ⟨j,t,hjt,hp,(edit_inverse hm).1,(edit_inverse hm).2.trans ha⟩
  generalize hw : w.toWord = l
  have hw' : w = FreeGroup.mk l := by rw [← hw, FreeGroup.mk_toWord]
  rw [hw']
  clear hw hw' w
  induction l with
  | nil =>
    refine ⟨0,0,?_⟩
    simp [← FreeGroup.one_eq_mk]
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨j,t,hjt,hp,hm,ha⟩ := letters a b
    obtain ⟨i,r,hir,hq,hn,hb⟩ := ih
    rw [show FreeGroup.mk ((a,b)::l) = FreeGroup.mk [(a,b)] * FreeGroup.mk l
      by rw [FreeGroup.mul_mk]; rfl,map_mul,map_mul]
    have he := edit_product hm hn
    refine ⟨j+i,t+r,?_,?_,he.1,?_⟩
    · rw [List.length_cons]
      omega
    · exact (len_mul _ _).trans ((Nat.add_le_add hp hq).trans (by rw [mul_add]; omega))
    · rw [mul_add]
      exact he.2.trans (Nat.add_le_add ha hb)

end Filling

namespace Filling

open Multiplicative
variable {k m K L : ℕ} {R : Set (FreeGroup (Fin k))} {T : Set (FreeGroup (Fin m))}
  (p : FreeGroup (Fin m) →* FreeGroup (Fin k))
  (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (H : FreeGroup (Fin m) →* Multiplicative ℤ)

lemma length_map (f : Fin k → Fin m) (x : FreeGroup (Fin k)) :
    (FreeGroup.map f x).toWord.length ≤ x.toWord.length := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.map.mk]
  exact (len_mk _).trans_eq (List.length_map _)

/-- Starting with an old word, encode up to L letters in each of t new
letters. The empty block is legal, so the charge can be exact. -/
lemma pack_word
    (hpe : ∀ x, p (e x) = x) (hH : ∀ x, toAdd (H (e x)) = 0)
    (he : ∀ x, (e x).toWord.length ≤ x.toWord.length)
    (letters : ∀ y : FreeGroup (Fin k), y.toWord.length ≤ L →
      ∃ x, p x = y ∧ x.toWord.length ≤ 1 ∧ toAdd (H x) = K)
    (j t : ℕ) (w : FreeGroup (Fin k)) (hw : w.toWord.length ≤ j+L*t) :
    ∃ x, p x = w ∧ x.toWord.length ≤ j+t ∧ toAdd (H x) = ↑(K*t : ℕ) := by
  induction t generalizing w with
  | zero => exact ⟨e w,hpe w,(he w).trans (by simpa using hw),by simp [hH]⟩
  | succ t ih =>
    let a := FreeGroup.mk (w.toWord.take L)
    let b := FreeGroup.mk (w.toWord.drop L)
    have ha : a.toWord.length ≤ L := (len_mk _).trans (by simp)
    have hb : b.toWord.length ≤ j+L*t := by
      refine (len_mk _).trans ?_
      rw [List.length_drop]
      rw [Nat.mul_succ] at hw
      omega
    have hab : a*b=w := by
      dsimp only [a,b]
      rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]
    obtain ⟨u,hu,hl,hu'⟩ := letters a ha
    obtain ⟨v,hv,hr,hv'⟩ := ih b hb
    refine ⟨u*v,by rw [map_mul,hu,hv,hab],(len_mul _ _).trans (by omega),?_⟩
    rw [map_mul,toAdd_mul,hu',hv',Nat.mul_succ,Nat.cast_add,add_comm]

lemma descend
    (he : Set.MapsTo e R T)
    (hpe : ∀ x, p (e x) = x)
    (hp : ∀ x ∈ Subgroup.normalClosure T, p x ∈ Subgroup.normalClosure R)
    (h : ∀ x, x*(e (p x))⁻¹ ∈ Subgroup.normalClosure T) :
    Nonempty (PresentedGroup R ≃* PresentedGroup T) := by
  let f : PresentedGroup R →* PresentedGroup T := PresentedGroup.map e he
  have hf (x) : f (PresentedGroup.mk R x) = PresentedGroup.mk T (e x) := rfl
  suffices Function.Bijective f from ⟨MulEquiv.ofBijective f this⟩
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective R a
    obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective R b
    rw [hf,hf] at hab
    have hxy : e x*(e y)⁻¹ ∈ Subgroup.normalClosure T := by
      rw [← PresentedGroup.mk_eq_one_iff,map_mul,map_inv,hab,mul_inv_cancel]
    have h₁ := hp _ hxy
    rw [map_mul,map_inv,hpe,hpe] at h₁
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact PresentedGroup.mk_eq_one_iff.mpr h₁
  · intro a
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective T a
    refine ⟨PresentedGroup.mk R (p x),?_⟩
    rw [hf,eq_comm,← mul_inv_eq_one,← map_inv,← map_mul]
    exact PresentedGroup.mk_eq_one_iff.mpr (h x)

end Filling

namespace Filling

open Multiplicative

variable {k m K L : ℕ} {R : Set (FreeGroup (Fin k))} {T : Set (FreeGroup (Fin m))}
  (p : FreeGroup (Fin m) →* FreeGroup (Fin k))
  (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (H : FreeGroup (Fin m) →* Multiplicative ℤ)

/-- Abstract form of the exact formula. We characterize the maximum by
all of its upper bounds, avoiding any choice of the maximizing split. -/
theorem calibrated
    (he : Set.MapsTo e R T)
    (hpe : ∀ x, p (e x) = x) (hH : ∀ x, toAdd (H (e x)) = 0)
    (hlen : ∀ x, (e x).toWord.length ≤ x.toWord.length)
    (hs : ∀ r ∈ T, (p r ∈ R ∧ toAdd (H r) = 0) ∨ (p r = 1 ∧ toAdd (H r) = 1))
    (letters : ∀ y : FreeGroup (Fin k), y.toWord.length ≤ L →
      ∃ x, p x = y ∧ x.toWord.length ≤ 1 ∧ toAdd (H x) = K)
    (h : ∀ a : Fin m, let x := FreeGroup.of a
      ∃ j t : ℕ, j+t=1 ∧ (p x).toWord.length ≤ j+L*t ∧
        x*(e (p x))⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*(e (p x))⁻¹) ≤ K*t) :
    Nonempty (PresentedGroup R ≃* PresentedGroup T) ∧
    ∀ n b : ℕ, dehn T n ≤ b ↔
      ∀ j t : ℕ, j+t ≤ n → dehn R (j+L*t) + K*t ≤ b := by
  have hp (w) (hw : w ∈ Subgroup.normalClosure T) := (charge_bound p H hs hw).1
  have hx (w) : w*(e (p w))⁻¹ ∈ Subgroup.normalClosure T := by
    obtain ⟨_,_,_,_,hh,_⟩ := edit_word p e h w
    exact hh
  refine ⟨descend p e he hpe hp hx,fun n b => ⟨?_,?_⟩⟩
  · intro hb j t hjt
    obtain ⟨w,hl,hw,ha⟩ := worst R (j+L*t)
    obtain ⟨x,hxw,hxl,hxx⟩ := pack_word p e H hpe hH hlen letters j t w hl
    have hpx : p x ∈ Subgroup.normalClosure R := hxw.symm ▸ hw
    have hm := (len_cover p e (hx x) he hpx).1
    have h₁ := (charge_bound p H hs hm).2
    rw [hxw,hxx,ha] at h₁
    have h₂ := (at_most hm (hxl.trans hjt)).trans hb
    omega
  · intro hb
    obtain ⟨x,hl,hw,ha⟩ := worst T n
    obtain ⟨j,t,hjt,hpx,hm,hc⟩ := edit_word p e h x
    have hpr := hp x hw
    have hu := (len_cover p e hm he hpr).2
    have h₁ := at_most hpr hpx
    have h₂ := hb j t (hjt.trans_le hl)
    omega

end Filling

namespace Filling

open Multiplicative

variable {k m L : ℕ}

/-- A redundant symbol a for a word w is tied to w by one cell after
deleting M copies of the auxiliary symbol y. -/
lemma edit_symbol {T : Set (FreeGroup (Fin m))} {x z y : FreeGroup (Fin m)}
    (M : ℕ) (hy : y ∈ T) (hr : x*z⁻¹*(y^M)⁻¹ ∈ T) :
    x*z⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*z⁻¹) ≤ M+1 := by
  have h := one_cell hr
  have h₁ := cell_mem h
  obtain ⟨h₂,h₃⟩ := cost_power hy M
  have hm := (Subgroup.normalClosure T).mul_mem h₁ h₂
  have hc := (cost_mul h₁ h₂).trans (Nat.add_le_add (cost_cell h) h₃)
  rw [inv_mul_cancel_right] at hm hc
  exact ⟨hm,hc.trans_eq (Nat.add_comm _ _)⟩

/-- Realize the cost formula using a finite alphabet of original letters,
one auxiliary symbol and one new letter per short old free-group word. -/
theorem alphabet (R : Set (FreeGroup (Fin k))) (hR : R.Finite)
    (M : ℕ) (f : Fin k → Fin m) (a : Fin m)
    (g : {w : FreeGroup (Fin k) // w.toWord.length ≤ L} → Fin m)
    (cover : ∀ i, (∃ j, i = f j) ∨ i = a ∨ ∃ w, i = g w)
    (p : FreeGroup (Fin m) →* FreeGroup (Fin k))
    (H : FreeGroup (Fin m) →* Multiplicative ℤ)
    (old : ∀ j, p (FreeGroup.of (f j)) = FreeGroup.of j ∧
      toAdd (H (FreeGroup.of (f j))) = 0)
    (aux : p (FreeGroup.of a) = 1 ∧ toAdd (H (FreeGroup.of a)) = 1)
    (code : ∀ w, p (FreeGroup.of (g w)) = w.val ∧ toAdd (H (FreeGroup.of (g w))) = ↑(M+1 : ℕ)) :
    ∃ T : Set (FreeGroup (Fin m)), T.Finite ∧ Nonempty (PresentedGroup R ≃* PresentedGroup T) ∧
      ∀ n b : ℕ, dehn T n ≤ b ↔
        ∀ j t : ℕ, j+t ≤ n → dehn R (j+L*t) + (M+1)*t ≤ b := by
  let e := FreeGroup.map f
  let y := FreeGroup.of a
  let link (w : {v : FreeGroup (Fin k) // v.toWord.length ≤ L}) :=
    FreeGroup.of (g w) * (e w.val)⁻¹ * (y^M)⁻¹
  let T := insert y (e '' R ∪ Set.range link)
  let _ : Fintype {v : FreeGroup (Fin k) // v.toWord.length ≤ L} := (short_finite k L).fintype
  have fin : T.Finite :=
    ((hR.image e).union (Set.finite_range link)).insert y
  have hy : y ∈ T := Set.mem_insert _ _
  have hl (w) : link w ∈ T := Set.mem_insert_of_mem _ (Or.inr ⟨w,rfl⟩)
  have he : Set.MapsTo e R T := fun r hr => Set.mem_insert_of_mem _ (Or.inl ⟨r,hr,rfl⟩)
  have re : p.comp e = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply,e,FreeGroup.map.of,MonoidHom.id_apply] using (old i).1
  have re' (x) : p (e x) = x := DFunLike.congr_fun re x
  have z : H.comp e = 1 := by
    apply FreeGroup.ext_hom
    intro i
    apply toAdd.injective
    simpa only [MonoidHom.comp_apply,e,FreeGroup.map.of,MonoidHom.one_apply,toAdd_one]
      using (old i).2
  have z' (w) : toAdd (H (e w)) = 0 := by
    have h : H (e w) = 1 := DFunLike.congr_fun z w
    rw [h,toAdd_one]
  refine ⟨T,fin,calibrated (L := L) (K := M+1) p e H he re' z' (length_map f) ?_ ?_ ?_⟩
  · rintro r (rfl | (⟨r,hr,rfl⟩ | ⟨w,rfl⟩))
    · exact Or.inr aux
    · exact Or.inl ⟨by rwa [re'],z' r⟩
    · right
      have h₁ : p y = 1 := aux.1
      have h₂ : toAdd (H y) = 1 := aux.2
      simp [link, re', z', (code w).1, (code w).2, h₁, h₂]
  · intro w hw
    exact ⟨_,(code ⟨w,hw⟩).1,by simp,(code ⟨w,hw⟩).2⟩
  · intro i
    rcases cover i with ⟨j,rfl⟩|rfl|⟨w,rfl⟩
    · refine ⟨1,0,rfl,?_,?_⟩
      · simp [(old j).1]
      · simp [(old j).1,e]
    · refine ⟨0,1,rfl,?_,?_⟩
      · simp [aux.1]
      · rw [aux.1,map_one,inv_one,mul_one,mul_one]
        exact ⟨Subgroup.subset_normalClosure hy,(cost_cell (one_cell hy)).trans (by omega)⟩
    · refine ⟨0,1,rfl,?_,?_⟩
      · simpa only [(code w).1,mul_one,zero_add] using w.property
      · rw [(code w).1,mul_one]
        exact edit_symbol M hy (hl w)

end Filling

namespace Filling

open Multiplicative

variable {k : ℕ}

/-- Exact formula for every finite presentation, including the zero-block case. -/
theorem transform (R : Finset (FreeGroup (Fin k))) (L M : ℕ) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (PresentedGroup (R : Set (FreeGroup (Fin k))) ≃*
        PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∀ n b : ℕ, dehn (T : Set (FreeGroup (Fin m))) n ≤ b ↔
        ∀ j t : ℕ, j+t ≤ n → dehn (R : Set (FreeGroup (Fin k))) (j+L*t) + (M+1)*t ≤ b := by
  classical
  let B := {w : FreeGroup (Fin k) // w.toWord.length ≤ L}
  let _ : Fintype B := (short_finite k L).fintype
  let A := Fin k ⊕ Option B
  let m := Fintype.card A
  let enc : A ≃ Fin m := Fintype.equivFin A
  let f (i : Fin k) := enc (.inl i)
  let a := enc (.inr none)
  let g (b : B) := enc (.inr (some b))
  let proj : A → FreeGroup (Fin k) := Sum.elim FreeGroup.of (fun t =>
    Option.elim t 1 (fun b => b.val))
  let weight : A → Multiplicative ℤ := Sum.elim (fun _ => 1)
    (fun t => Option.elim t (ofAdd 1) (fun _ => ofAdd (↑(M+1 : ℕ))))
  let p := FreeGroup.lift (proj ∘ enc.symm)
  let H := FreeGroup.lift (weight ∘ enc.symm)
  have cover (i : Fin m) : (∃ j, i = f j) ∨ i = a ∨ ∃ w, i = g w := by
    obtain ⟨j,rfl⟩ := enc.surjective i
    rcases j with j | (_|w)
    · exact Or.inl ⟨j,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)
  have here (u : A) :
      p (FreeGroup.of (enc u)) = proj u ∧ toAdd (H (FreeGroup.of (enc u))) = toAdd (weight u) := by
    simp [p,H]
  obtain ⟨T,ht,iso,costs⟩ := alphabet (L := L) (R : Set (FreeGroup (Fin k))) R.finite_toSet
    M f a g cover p H (fun j => here (.inl j)) (here (.inr none)) (fun w => here (.inr (some w)))
  refine ⟨m,ht.toFinset,?_⟩
  rw [Set.Finite.coe_toFinset]
  exact ⟨iso,costs⟩

/-- Exact positive dilation. No regularity assumption on the old Dehn function. -/
theorem dilate (R : Finset (FreeGroup (Fin k))) {L : ℕ} (hL : 0 < L) (M : ℕ) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (PresentedGroup (R : Set (FreeGroup (Fin k))) ≃*
        PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∀ n : ℕ, dehn (T : Set (FreeGroup (Fin m))) n =
        dehn (R : Set (FreeGroup (Fin k))) (L*n) + (M+1)*n := by
  obtain ⟨m,T,iso,h⟩ := transform R L M
  refine ⟨m,T,iso,fun n => le_antisymm ((h n _).mpr ?_) ?_⟩
  · intro j t h₁
    have h₂ := Nat.mul_le_mul_left L h₁
    rw [mul_add] at h₂
    exact Nat.add_le_add (monotone_dehn _ ((Nat.add_le_add_right
      (Nat.le_mul_of_pos_left _ hL) _).trans h₂)) (Nat.mul_le_mul_left _ (by omega))
  · simpa only [zero_add] using (h n _).mp le_rfl 0 n (by omega)

/-- With blocks of length zero, any linear upper bound can be attained at
all lengths after adding just two generators and their defining relators. -/
theorem linearize (R : Finset (FreeGroup (Fin k))) (M : ℕ)
    (h : ∀ n, dehn (R : Set (FreeGroup (Fin k))) n ≤ (M+1)*n) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (PresentedGroup (R : Set (FreeGroup (Fin k))) ≃*
        PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∀ n : ℕ, dehn (T : Set (FreeGroup (Fin m))) n = (M+1)*n := by
  obtain ⟨m,T,iso,ht⟩ := transform R 0 M
  refine ⟨m,T,iso,fun n => le_antisymm ((ht n _).mpr ?_) ?_⟩
  · intro j t hjt
    rw [zero_mul,add_zero]
    exact (Nat.add_le_add_right (h j) _).trans
      ((mul_add (M+1) j t).symm.trans_le (Nat.mul_le_mul_left _ hjt))
  · simpa only [zero_mul,zero_add,zero_dehn] using (ht n _).mp le_rfl 0 n (by omega)

end Filling

namespace Filling

open Polynomial

variable {G : Type} [Group G]

/-- The entire linear case, with no hyperbolicity theorem needed. -/
theorem degree_one {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (hg : Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))))
    (hu : Dominated (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n ^ 1)) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (G ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = 1 ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨A,_,ha⟩ := hu
  let M := 2*A*(A+1)
  have hb (n : ℕ) : dehn (R : Set (FreeGroup (Fin k))) n ≤ (M+1)*n := by
    by_cases hn : n = 0
    · simp [hn]
    have h : A ≤ A*n := Nat.le_mul_of_pos_right _ (by omega)
    apply (ha n).trans
    simp only [pow_one]
    have h' := Nat.mul_le_mul_left A (Nat.add_le_add_left h (A*n))
    dsimp only [M]
    linarith
  obtain ⟨m,T,⟨e⟩,ht⟩ := linearize R M hb
  obtain ⟨e₀⟩ := hg
  refine ⟨m,T,⟨e₀.trans e⟩,C (↑(M+1 : ℕ) : ℚ) * X,
    natDegree_C_mul_X _ (by positivity),fun n _ => ?_⟩
  simp [ht]

/-- Eventual equality on the multiples of a single positive integer suffices.
Subsample beyond every exception and absorb the cost of naming blocks. -/
theorem from_multiples {k d : ℕ} (hd : 2 ≤ d) (R : Finset (FreeGroup (Fin k)))
    (hg : Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))))
    {L N : ℕ} (hL : 0 < L) (q : Polynomial ℚ) (hq : q.natDegree = d)
    (he : ∀ n : ℕ, N ≤ n →
      (dehn (R : Set (FreeGroup (Fin k))) (L*n) : ℚ) = q.eval (n : ℚ)) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (G ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨m,T,⟨e⟩,ht⟩ := dilate R (Nat.mul_pos hL (Nat.succ_pos N)) 0
  obtain ⟨e₀⟩ := hg
  let u : Polynomial ℚ := C (↑(N+1 : ℕ) : ℚ) * X
  have hu : u.natDegree = 1 := natDegree_C_mul_X _ (by positivity)
  have hd' : (q.comp u).natDegree = d := by rw [natDegree_comp,hu,hq,mul_one]
  refine ⟨m,T,⟨e₀.trans e⟩,q.comp u+X,?_,fun n hn => ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt,hd']
    rw [hd',natDegree_X]
    exact hd
  · have hl : N ≤ (N+1)*n := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hn)
    rw [ht, mul_assoc L, Nat.cast_add,he _ hl,eval_add,eval_comp,eval_X]
    simp [u]

end Filling

namespace Filling

variable {m : ℕ} {T : Set (FreeGroup (Fin m))}
  {C : FreeGroup (Fin m) → FreeGroup (Fin m) → ℕ → Prop}
  {x y z u v : FreeGroup (Fin m)} {a b : ℕ}

/- C x y n is the assertion that changing x to y costs at most n cells. -/

lemma stay (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (x : FreeGroup (Fin m)) (n : ℕ) : C x x n := by
  rw [hc]
  simp

lemma relax (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) (hab : a ≤ b) : C x y b := by
  rw [hc] at h ⊢
  exact ⟨h.1,h.2.trans hab⟩

lemma step_cell (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : x*y⁻¹ ∈ T) : C x y 1 :=
  (hc _ _ _).mpr ⟨Subgroup.subset_normalClosure h,cost_cell (one_cell h)⟩

lemma step_symm (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) : C y x a := by
  rw [hc] at h ⊢
  rw [show y*x⁻¹ = (x*y⁻¹)⁻¹ by group]
  exact ⟨(Subgroup.normalClosure T).inv_mem h.1,(cost_inv h.1).trans h.2⟩

lemma step_inv (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) : C x⁻¹ y⁻¹ a := by
  rw [hc] at h ⊢
  have he := edit_inverse h.1
  exact ⟨he.1,he.2.trans h.2⟩

lemma chain (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) (h' : C y z b) : C x z (a+b) := by
  rw [hc] at h h' ⊢
  rw [show x*z⁻¹=(x*y⁻¹)*(y*z⁻¹) by group]
  exact ⟨(Subgroup.normalClosure T).mul_mem h.1 h'.1,
    (cost_mul h.1 h'.1).trans (Nat.add_le_add h.2 h'.2)⟩

lemma parallel (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) (h' : C u v b) : C (x*u) (y*v) (a+b) := by
  rw [hc] at h h' ⊢
  have he := edit_product h.1 h'.1
  exact ⟨he.1,he.2.trans (Nat.add_le_add h.2 h'.2)⟩

lemma prefix_edit (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (g : FreeGroup (Fin m)) (h : C x y a) : C (g*x) (g*y) a := by
  simpa only [zero_add] using parallel hc (stay hc g 0) h

lemma suffix_edit (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x y a) (g : FreeGroup (Fin m)) : C (x*g) (y*g) a :=
  parallel hc h (stay hc g 0)

lemma rectangle (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) a) :
    C (x⁻¹*y) (y*x⁻¹) a := by
  simpa [mul_assoc] using
    prefix_edit hc x⁻¹ (suffix_edit hc (step_symm hc h) x⁻¹)

lemma shear (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*z) (z*x) a) (h' : C (y*z) (z*y) b) :
    C ((x*y)*z) (z*(x*y)) (a+b) := by
  have h₁ := prefix_edit hc x h'
  have h₂ := suffix_edit hc h y
  rw [mul_assoc,mul_assoc] at h₂
  rw [mul_assoc,add_comm]
  exact chain hc h₁ h₂

lemma slide_word {k : ℕ} (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (f : FreeGroup (Fin k) →* FreeGroup (Fin m))
    (h : ∀ i, C (f (FreeGroup.of i)*x) (x*f (FreeGroup.of i)) a)
    (w : FreeGroup (Fin k)) : C (f w*x) (x*f w) (w.toWord.length*a) := by
  generalize hw : w.toWord = l
  rw [show w = FreeGroup.mk l by rw [← hw,FreeGroup.mk_toWord]]
  clear hw w
  induction l with
  | nil => simpa [← FreeGroup.one_eq_mk] using stay hc x 0
  | cons c l ih =>
    obtain ⟨i,b⟩ := c
    have h₀ : C (f (FreeGroup.mk [(i,b)])*x) (x*f (FreeGroup.mk [(i,b)])) a := by
      cases b with
      | true => exact h i
      | false =>
        rw [single_inv,map_inv]
        exact rectangle hc (h i)
    rw [show FreeGroup.mk ((i,b)::l) = FreeGroup.mk [(i,b)] * FreeGroup.mk l by
      rw [FreeGroup.mul_mk]; rfl,map_mul,List.length_cons,Nat.succ_mul,add_comm]
    exact shear hc h₀ ih


lemma slide_two {k l : ℕ} (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n)
    (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (f : FreeGroup (Fin l) →* FreeGroup (Fin m))
    (h : ∀ i j, C (e (FreeGroup.of i)*f (FreeGroup.of j)) (f (FreeGroup.of j)*e (FreeGroup.of i)) 1)
    (u : FreeGroup (Fin k)) (v : FreeGroup (Fin l)) :
    C (f v*e u) (e u*f v) (v.toWord.length*u.toWord.length) := by
  apply slide_word hc f _ v
  intro j
  have h₁ := slide_word hc e (fun i => h i j) u
  rw [mul_one] at h₁
  exact step_symm hc h₁

lemma splice (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) {x₁ y₁ x₂ y₂ : FreeGroup (Fin m)} {n : ℕ}
    (h : C x (x₁*y₁) a) (h' : C y (x₂*y₂) b) (hs : C (y₁*x₂) (x₂*y₁) n) :
    C (x*y) (x₁*x₂*(y₁*y₂)) (a+b+n) := by
  refine chain hc (parallel hc h h') ?_
  simpa only [mul_assoc] using prefix_edit hc x₁ (suffix_edit hc hs y₂)

lemma to_nil (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (hx : x ∈ Subgroup.normalClosure T) :
    C x 1 (area T x) := by
  rw [hc,inv_one,mul_one]
  exact ⟨hx,le_rfl⟩

lemma from_nil (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C x 1 a) : x ∈ Subgroup.normalClosure T ∧ area T x ≤ a := by
  rw [hc,inv_one,mul_one] at h
  exact h

end Filling

namespace Filling

variable {k l m L : ℕ}
  {R : Set (FreeGroup (Fin k))} {S : Set (FreeGroup (Fin l))} {T : Set (FreeGroup (Fin m))}
  {C : FreeGroup (Fin m) → FreeGroup (Fin m) → ℕ → Prop}
  (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (f : FreeGroup (Fin l) →* FreeGroup (Fin m))
  (p : FreeGroup (Fin m) →* FreeGroup (Fin k)) (q : FreeGroup (Fin m) →* FreeGroup (Fin l))

/-- In a mixed word, i letters from the first factor expand to at most Li
ordinary letters. Each crosses at most j letters from the other factor. -/
theorem separate (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n)
    (hs : ∀ i j, C (e (FreeGroup.of i)*f (FreeGroup.of j)) (f (FreeGroup.of j)*e (FreeGroup.of i)) 1)
    (h : ∀ i : Fin m, let w := FreeGroup.of i
      ((p w).toWord.length ≤ L ∧ q w = 1 ∧ C w (e (p w)) 1) ∨
      ((q w).toWord.length ≤ 1 ∧ p w = 1 ∧ C w (f (q w)) 0))
    (w : FreeGroup (Fin m)) :
    ∃ i j : ℕ, i+j=w.toWord.length ∧ (p w).toWord.length ≤ L*i ∧ (q w).toWord.length ≤ j ∧
      C w (e (p w)*f (q w)) (i+L*i*j) := by
  have letter (a : Fin m) (b : Bool) :
      let u := FreeGroup.mk [(a,b)]
      ∃ i j : ℕ, i+j=1 ∧ (p u).toWord.length ≤ L*i ∧ (q u).toWord.length ≤ j ∧
        C u (e (p u)*f (q u)) i := by
    have pos : let u := FreeGroup.of a
        ∃ i j : ℕ, i+j=1 ∧ (p u).toWord.length ≤ L*i ∧ (q u).toWord.length ≤ j ∧
          C u (e (p u)*f (q u)) i ∧ (p u = 1 ∨ q u = 1) := by
      rcases h a with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
      · exact ⟨1,0,rfl,by simpa using h₁,by simp [h₂],by simpa [h₂] using h₃,Or.inr h₂⟩
      · exact ⟨0,1,rfl,by simp [h₂],h₁,by simpa [h₂] using h₃,Or.inl h₂⟩
    obtain ⟨i,j,ij,hp,hq,he,hside⟩ := pos
    cases b with
    | true => exact ⟨i,j,ij,hp,hq,he⟩
    | false =>
      dsimp only
      rw [single_inv,map_inv,map_inv,len_inv,len_inv,map_inv,map_inv]
      refine ⟨i,j,ij,hp,hq,?_⟩
      rcases hside with ha|ha <;> simpa [ha] using step_inv hc he
  generalize hw : w.toWord = u
  rw [show w = FreeGroup.mk u by rw [← hw,FreeGroup.mk_toWord]]
  clear hw w
  induction u with
  | nil =>
    exact ⟨0,0,rfl,by simp [← FreeGroup.one_eq_mk],by simp [← FreeGroup.one_eq_mk],
      by simpa [← FreeGroup.one_eq_mk] using stay hc 1 0⟩
  | cons c u ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨r,s,rs,h₁,h₂,h₃⟩ := letter a b
    obtain ⟨i,j,ij,g₁,g₂,g₃⟩ := ih
    rw [show FreeGroup.mk ((a,b)::u) = FreeGroup.mk [(a,b)] * FreeGroup.mk u by
      rw [FreeGroup.mul_mk]; rfl,map_mul,map_mul,map_mul,map_mul]
    refine ⟨r+i,s+j,by rw [List.length_cons]; omega,?_,?_,?_⟩
    · rw [mul_add]
      exact (len_mul _ _).trans (Nat.add_le_add h₁ g₁)
    · exact (len_mul _ _).trans (Nat.add_le_add h₂ g₂)
    · have cost := slide_two hc e f hs (p (FreeGroup.mk u)) (q (FreeGroup.mk [(a,b)]))
      have big := relax hc cost (Nat.mul_le_mul h₂ g₁)
      refine relax hc (splice hc h₃ g₃ big) ?_
      nlinarith [Nat.zero_le (L*r*s),Nat.zero_le (L*r*j)]

end Filling

namespace Filling

open Multiplicative
variable {k l m L : ℕ}
  {R : Set (FreeGroup (Fin k))} {S : Set (FreeGroup (Fin l))} {T : Set (FreeGroup (Fin m))}
  {C : FreeGroup (Fin m) → FreeGroup (Fin m) → ℕ → Prop}
  (e : FreeGroup (Fin k) →* FreeGroup (Fin m)) (f : FreeGroup (Fin l) →* FreeGroup (Fin m))
  (p : FreeGroup (Fin m) →* FreeGroup (Fin k)) (q : FreeGroup (Fin m) →* FreeGroup (Fin l))

  (H : FreeGroup (Fin m) →* Multiplicative ℤ)

lemma pack_left
    (letters : ∀ w : FreeGroup (Fin k), w.toWord.length ≤ L →
      ∃ x : FreeGroup (Fin m), p x = w ∧ q x = 1 ∧ x.toWord.length ≤ 1 ∧ toAdd (H x) = 1)
    (n : ℕ) (w : FreeGroup (Fin k)) (hw : w.toWord.length ≤ L*n) :
    ∃ x : FreeGroup (Fin m), p x = w ∧ q x = 1 ∧ x.toWord.length ≤ n ∧ toAdd (H x) = n := by
  induction n generalizing w with
  | zero =>
    have h₁ : w = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (by simpa using hw)))
    exact ⟨1,by simp [h₁]⟩
  | succ n ih =>
    let a := FreeGroup.mk (w.toWord.take L)
    let b := FreeGroup.mk (w.toWord.drop L)
    have ha : a.toWord.length ≤ L := (len_mk _).trans (by simp)
    have hb : b.toWord.length ≤ L*n := by
      refine (len_mk _).trans ?_
      rw [List.length_drop]
      rw [Nat.mul_succ] at hw
      omega
    have hab : a*b=w := by
      dsimp only [a,b]
      rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]
    obtain ⟨x,hx,hx',hl,h₁⟩ := letters a ha
    obtain ⟨y,hy,hy',hr,h₂⟩ := ih b hb
    exact ⟨x*y,by rw [map_mul,hx,hy,hab],by simp [hx',hy'],(len_mul _ _).trans
      (by omega),by rw [map_mul,toAdd_mul,h₁,h₂,Nat.cast_succ,add_comm]⟩

lemma respects {w : FreeGroup (Fin m)}
    (hr : ∀ r ∈ T, q r ∈ Subgroup.normalClosure S)
    (hw : w ∈ Subgroup.normalClosure T) : q w ∈ Subgroup.normalClosure S := by
  let φ := (PresentedGroup.mk S).comp q
  have h : Subgroup.normalClosure T ≤ φ.ker :=
    Subgroup.normalClosure_le_normal fun x hx =>
      MonoidHom.mem_ker.mpr (PresentedGroup.mk_eq_one_iff.mpr (hr x hx))
  exact PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp (h hw))

lemma quotient_pair
    (pe : ∀ x, p (e x) = x) (qe : ∀ x, q (e x) = 1)
    (pf : ∀ x, p (f x) = 1) (qf : ∀ x, q (f x) = x)
    (h : ∀ w, w ∈ Subgroup.normalClosure T ↔
      p w ∈ Subgroup.normalClosure R ∧ q w ∈ Subgroup.normalClosure S) :
    Nonempty (PresentedGroup T ≃* (PresentedGroup R × PresentedGroup S)) := by
  let π := ((PresentedGroup.mk R).comp p).prod ((PresentedGroup.mk S).comp q)
  have ker : Subgroup.normalClosure T = π.ker := by
    ext w
    rw [h,← PresentedGroup.mk_eq_one_iff,← PresentedGroup.mk_eq_one_iff,
      MonoidHom.mem_ker]
    change _ ↔ (PresentedGroup.mk R (p w),PresentedGroup.mk S (q w)) = (1,1)
    rw [Prod.mk.injEq]
  have surj : Function.Surjective π := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective R a
    obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective S b
    exact ⟨e x*f y,by simp [π,pe,pf,qe,qf]⟩
  change Nonempty ((FreeGroup (Fin m) ⧸ Subgroup.normalClosure T) ≃* (PresentedGroup R × PresentedGroup S))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective π surj)⟩

lemma primary_cost (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n)
    (he : Set.MapsTo e R T) (hf : Set.MapsTo f S T)
    (sep : ∀ w, ∃ i j : ℕ, i+j=w.toWord.length ∧ (p w).toWord.length ≤ L*i ∧ (q w).toWord.length ≤ j ∧
      C w (e (p w)*f (q w)) (i+L*i*j))
    (w : FreeGroup (Fin m)) (hp : p w ∈ Subgroup.normalClosure R)
    (hq : q w ∈ Subgroup.normalClosure S) :
    w ∈ Subgroup.normalClosure T ∧
      ∃ i j, i+j=w.toWord.length ∧ area T w ≤ dehn R (L*i) + dehn S j + L*i*j + i := by
  obtain ⟨i,j,hl,hp',hq',hs⟩ := sep w
  obtain ⟨hx,hx'⟩ := map_fill e he hp
  obtain ⟨hy,hy'⟩ := map_fill f hf hq
  have h₁ := (cost_mul hx hy).trans
    (Nat.add_le_add (hx'.trans (at_most hp hp')) (hy'.trans (at_most hq hq')))
  have h₂ := (Subgroup.normalClosure T).mul_mem hx hy
  obtain ⟨hw,ha⟩ := from_nil hc (chain hc hs (relax hc (to_nil hc h₂) h₁))
  exact ⟨hw,i,j,hl,by omega⟩


theorem pair_bounds (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n)
    (pe : ∀ x, p (e x) = x) (qe : ∀ x, q (e x) = 1)
    (pf : ∀ x, p (f x) = 1) (qf : ∀ x, q (f x) = x)
    (he : Set.MapsTo e R T) (hf : Set.MapsTo f S T)
    (hT : ∀ r ∈ T, (p r ∈ R ∧ toAdd (H r) = 0) ∨
      (p r = 1 ∧ (toAdd (H r) = 1 ∨ toAdd (H r) = 0)))
    (hr : ∀ r ∈ T, q r ∈ Subgroup.normalClosure S)
    (letters : ∀ w : FreeGroup (Fin k), w.toWord.length ≤ L →
      ∃ x : FreeGroup (Fin m), p x = w ∧ q x = 1 ∧ x.toWord.length ≤ 1 ∧ toAdd (H x) = 1)
    (sep : ∀ w, ∃ i j : ℕ, i+j=w.toWord.length ∧ (p w).toWord.length ≤ L*i ∧ (q w).toWord.length ≤ j ∧
      C w (e (p w)*f (q w)) (i+L*i*j)) :
    Nonempty (PresentedGroup T ≃* (PresentedGroup R × PresentedGroup S)) ∧
    (∀ n : ℕ, dehn R (L*n) + n ≤ dehn T n) ∧
    (∀ n : ℕ, ∃ i j, i+j ≤ n ∧ dehn T n ≤ dehn R (L*i) + dehn S j + L*i*j + i) := by
  have proj (w) : w ∈ Subgroup.normalClosure T ↔
      p w ∈ Subgroup.normalClosure R ∧ q w ∈ Subgroup.normalClosure S := by
    exact ⟨fun h => ⟨(charge_bound_le p H hT h).1,respects q hr h⟩,
      fun h => (primary_cost e f p q hc he hf sep w h.1 h.2).1⟩
  refine ⟨quotient_pair e f p q pe qe pf qf proj,fun n => ?_,fun n => ?_⟩
  · obtain ⟨w,hl,hw,ha⟩ := worst R (L*n)
    obtain ⟨x,hpx,hqx,hx,hx'⟩ := pack_left p q H letters n w hl
    have h : x ∈ Subgroup.normalClosure T := by
      apply (proj x).mpr
      rw [hpx,hqx]
      exact ⟨hw,(Subgroup.normalClosure S).one_mem⟩
    have hs := (charge_bound_le p H hT h).2
    rw [hpx,ha,hx'] at hs
    have hu := at_most h hx
    omega
  · obtain ⟨w,hl,hw,ha⟩ := worst T n
    obtain ⟨hp,hq⟩ := (proj w).mp hw
    obtain ⟨i,j,hij,h⟩ := (primary_cost e f p q hc he hf sep w hp hq).2
    exact ⟨i,j,hij.trans_le hl,ha ▸ h⟩

end Filling

namespace Filling

open Multiplicative

variable {k l m L : ℕ}

lemma on_generators {G : Type} [Group G] (f : Fin k → Fin m)
    (p : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin k) →* G)
    (h : ∀ i, p (FreeGroup.of (f i)) = g (FreeGroup.of i)) :
    ∀ x, p (FreeGroup.map f x) = g x := by
  have hh : p.comp (FreeGroup.map f) = g := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [MonoidHom.comp_apply,FreeGroup.map.of] using h i
  exact fun x => DFunLike.congr_fun hh x

set_option maxHeartbeats 1400000 in
theorem pair_alphabet (R : Set (FreeGroup (Fin k))) (S : Set (FreeGroup (Fin l)))
    (hR : R.Finite) (hS : S.Finite) (hL : 0 < L)
    (f : Fin k → Fin m) (g : Fin l → Fin m)
    (a : {w : FreeGroup (Fin k) // w.toWord.length ≤ L} → Fin m)
    (cover : ∀ i, (∃ j, i = f j) ∨ (∃ j, i = g j) ∨ ∃ w, i = a w)
    (p : FreeGroup (Fin m) →* FreeGroup (Fin k)) (q : FreeGroup (Fin m) →* FreeGroup (Fin l))
    (H : FreeGroup (Fin m) →* Multiplicative ℤ)
    (left : ∀ j, p (FreeGroup.of (f j)) = FreeGroup.of j ∧ q (FreeGroup.of (f j)) = 1 ∧
      toAdd (H (FreeGroup.of (f j))) = 0)
    (right : ∀ j, p (FreeGroup.of (g j)) = 1 ∧ q (FreeGroup.of (g j)) = FreeGroup.of j ∧
      toAdd (H (FreeGroup.of (g j))) = 0)
    (code : ∀ w, p (FreeGroup.of (a w)) = w.val ∧ q (FreeGroup.of (a w)) = 1 ∧
      toAdd (H (FreeGroup.of (a w))) = 1) :
    ∃ T : Set (FreeGroup (Fin m)), T.Finite ∧ Nonempty (PresentedGroup T ≃* (PresentedGroup R × PresentedGroup S)) ∧
    (∀ n : ℕ, dehn R (L*n) + n ≤ dehn T n) ∧
    (∀ n : ℕ, ∃ i j, i+j ≤ n ∧ dehn T n ≤ dehn R (L*i) + dehn S j + L*i*j + i) := by
  let e := FreeGroup.map f
  let v := FreeGroup.map g
  let link (w : {w : FreeGroup (Fin k) // w.toWord.length ≤ L}) :=
    FreeGroup.of (a w) * (e w.val)⁻¹
  let comm (ij : Fin k × Fin l) :=
    FreeGroup.of (f ij.1) * FreeGroup.of (g ij.2) *
        (FreeGroup.of (g ij.2) * FreeGroup.of (f ij.1))⁻¹
  let T := (e '' R ∪ v '' S) ∪ (Set.range link ∪ Set.range comm)
  let _ : Fintype {w : FreeGroup (Fin k) // w.toWord.length ≤ L} := (short_finite k L).fintype
  have fin : T.Finite := ((hR.image e).union (hS.image v)).union
    ((Set.finite_range link).union (Set.finite_range comm))
  have he : Set.MapsTo e R T := fun x hx => Or.inl (Or.inl ⟨x,hx,rfl⟩)
  have hv : Set.MapsTo v S T := fun x hx => Or.inl (Or.inr ⟨x,hx,rfl⟩)
  have hl (w) : link w ∈ T := Or.inr (Or.inl ⟨w,rfl⟩)
  have hm (i j) : comm (i,j) ∈ T := Or.inr (Or.inr ⟨(i,j),rfl⟩)
  have pe (x) : p (e x) = x := on_generators f p (MonoidHom.id _) (fun i => (left i).1) x
  have qe (x) : q (e x) = 1 := on_generators f q 1 (fun i => (left i).2.1) x
  have pv (x) : p (v x) = 1 := on_generators g p 1 (fun i => (right i).1) x
  have qv (x) : q (v x) = x := on_generators g q (MonoidHom.id _) (fun i => (right i).2.1) x
  have ze (x) : toAdd (H (e x)) = 0 := by
    have hz : H (e x) = 1 := on_generators f H 1
      (fun i => toAdd.injective (left i).2.2) x
    rw [hz,toAdd_one]
  have zv (x) : toAdd (H (v x)) = 0 := by
    have hz : H (v x) = 1 := on_generators g H 1
      (fun i => toAdd.injective (right i).2.2) x
    rw [hz,toAdd_one]
  let C (x y : FreeGroup (Fin m)) (n : ℕ) :=
    x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n
  have hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n :=
    fun _ _ _ => Iff.rfl
  refine ⟨T,fin,pair_bounds (L := L) e v p q H hc pe qe pv qv he hv ?_ ?_ ?_ ?_⟩
  · rintro r ((⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | (⟨w,rfl⟩ | ⟨⟨i,j⟩,rfl⟩))
    · exact Or.inl ⟨by rwa [pe],ze r⟩
    · exact Or.inr ⟨pv r,Or.inr (zv r)⟩
    · exact Or.inr ⟨by simp [link,(code w).1,pe],Or.inl (by simp [link,(code w).2.2,ze])⟩
    · right
      exact ⟨by simp [comm,(left i).1,(right j).1],
        Or.inr (by simp [comm,(left i).2.2,(right j).2.2])⟩
  · rintro r ((⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | (⟨w,rfl⟩ | ⟨⟨i,j⟩,rfl⟩))
    · simp [qe]
    · rw [qv]
      exact Subgroup.subset_normalClosure hr
    · simp [link,(code w).2.1,qe]
    · simp [comm,(left i).2.1,(right j).2.1]
  · intro w hw
    have h := code ⟨w,hw⟩
    exact ⟨_,h.1,h.2.1,by simp,h.2.2⟩
  · apply separate e v p q hc
    · intro i j
      rw [show e (FreeGroup.of i) = FreeGroup.of (f i) from FreeGroup.map.of,
          show v (FreeGroup.of j) = FreeGroup.of (g j) from FreeGroup.map.of]
      exact step_cell hc (hm i j)
    · intro i
      rcases cover i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨w,rfl⟩
      · left
        refine ⟨by simpa [(left j).1] using (show 1 ≤ L from hL),(left j).2.1,?_⟩
        rw [(left j).1]
        simpa only [e,FreeGroup.map.of] using stay hc (FreeGroup.of (f j)) 1
      · right
        refine ⟨by simp [(right j).2.1],(right j).1,?_⟩
        rw [(right j).2.1]
        simpa only [v,FreeGroup.map.of] using stay hc (FreeGroup.of (g j)) 0
      · left
        refine ⟨by rw [(code w).1]; exact w.property,(code w).2.1,?_⟩
        rw [(code w).1]
        exact step_cell hc (hl w)

end Filling

namespace Filling

open Multiplicative
variable {k l L : ℕ}

theorem pair_presentation (R : Set (FreeGroup (Fin k))) (S : Set (FreeGroup (Fin l)))
    (hR : R.Finite) (hS : S.Finite) (hL : 0 < L) :
    ∃ m : ℕ, ∃ T : Set (FreeGroup (Fin m)), T.Finite ∧ Nonempty (PresentedGroup T ≃* (PresentedGroup R × PresentedGroup S)) ∧
    (∀ n : ℕ, dehn R (L*n) + n ≤ dehn T n) ∧
    (∀ n : ℕ, ∃ i j, i+j ≤ n ∧ dehn T n ≤ dehn R (L*i) + dehn S j + L*i*j + i) := by
  classical
  let B := {w : FreeGroup (Fin k) // w.toWord.length ≤ L}
  let _ : Fintype B := (short_finite k L).fintype
  let A := Fin k ⊕ Fin l ⊕ B
  let m := Fintype.card A
  let enc : A ≃ Fin m := Fintype.equivFin A
  let f (i : Fin k) := enc (.inl i)
  let g (i : Fin l) := enc (.inr (.inl i))
  let a (b : B) := enc (.inr (.inr b))
  let proj : A → FreeGroup (Fin k) := Sum.elim FreeGroup.of
    (Sum.elim (fun _ => 1) (fun b => b.val))
  let snd : A → FreeGroup (Fin l) := Sum.elim (fun _ => 1)
    (Sum.elim FreeGroup.of (fun _ => 1))
  let weight : A → Multiplicative ℤ := Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 1) (fun _ => ofAdd 1))
  let p := FreeGroup.lift (proj ∘ enc.symm)
  let q := FreeGroup.lift (snd ∘ enc.symm)
  let H := FreeGroup.lift (weight ∘ enc.symm)
  have cover (i : Fin m) : (∃ j, i = f j) ∨ (∃ j, i = g j) ∨ ∃ w, i = a w := by
    obtain ⟨j,rfl⟩ := enc.surjective i
    rcases j with j | (j|w)
    · exact Or.inl ⟨j,rfl⟩
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)
  have here (u : A) :
      p (FreeGroup.of (enc u)) = proj u ∧ q (FreeGroup.of (enc u)) = snd u ∧
      toAdd (H (FreeGroup.of (enc u))) = toAdd (weight u) := by
    simp [p,q,H]
  exact ⟨m,pair_alphabet R S hR hS hL f g a cover p q H (fun j => here (.inl j))
    (fun j => here (.inr (.inl j))) (fun w => here (.inr (.inr w)))⟩

theorem product_rule (R : Set (FreeGroup (Fin k))) (S : Set (FreeGroup (Fin l)))
    (hR : R.Finite) (hS : S.Finite) (hL : 0 < L)
    (hd : ∀ i j, dehn R (L*i) + dehn S j + L*i*j ≤ dehn R (L*(i+j))) :
    ∃ m : ℕ, ∃ T : Set (FreeGroup (Fin m)), T.Finite ∧
    Nonempty (PresentedGroup T ≃* (PresentedGroup R × PresentedGroup S)) ∧
    ∀ n, dehn T n = dehn R (L*n) + n := by
  obtain ⟨m,T,ht,iso,h₁,h₂⟩ := pair_presentation R S hR hS hL
  refine ⟨m,T,ht,iso,fun n => le_antisymm ?_ (h₁ n)⟩
  obtain ⟨i,j,hij,h⟩ := h₂ n
  exact h.trans (Nat.add_le_add
    ((hd i j).trans (monotone_dehn R (Nat.mul_le_mul_left _ hij))) (by omega))

end Filling

namespace Filling

open Polynomial Filter

lemma positive_leading {p : Polynomial ℚ} (h : 0 < p.natDegree)
    (he : ∀ n : ℕ, 0 < n → 0 ≤ p.eval (n:ℚ)) : 0 < p.leadingCoeff := by
  by_contra! hn
  have hd := natDegree_pos_iff_degree_pos.mp h
  have lim := ((-p).tendsto_atTop_of_leadingCoeff_nonneg
    (by rwa [degree_neg]) (by rwa [leadingCoeff_neg,neg_nonneg])).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n,h₁,h₂⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (eventually_gt_atTop (0:ℚ)))).exists
  change 0 < (-p).eval (n:ℚ) at h₂
  rw [eval_neg] at h₂
  exact (not_lt_of_ge (he n h₁)) (neg_pos.mp h₂)

lemma increase_gap {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) {r d : ℕ} (hr : r ≤ d) :
    n^r - i^r ≤ n^d - i^d := by
  induction d,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih =>
    refine ih.trans ?_
    have ha := Nat.pow_le_pow_left hin a
    have hm := Nat.mul_le_mul_right (n^a-i^a) (show 1 ≤ i from hi)
    have hn := Nat.mul_le_mul_left (n^a) hin
    rw [pow_succ,pow_succ]
    rw [one_mul, Nat.mul_sub] at hm
    rw [mul_comm i (n^a),mul_comm i (i^a)] at hm
    omega

lemma power_gap (i j : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    i^d + j^d + i*j ≤ (i+j)^d := by
  induction d,hd using Nat.le_induction with
  | base => nlinarith
  | succ d hd ih =>
    have h₁ := Nat.le_self_pow (show d ≠ 0 by omega) i
    have h₂ := Nat.le_self_pow (show d ≠ 0 by omega) j
    have ih' := Nat.mul_le_mul_right (i+j) ih
    rw [pow_succ,pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right j h₁,Nat.mul_le_mul_right i h₂,
      Nat.zero_le (i*j*i),Nat.zero_le (i*j*j)]

lemma power_bound {g : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d) (hz : g 0 = 0)
    (hg : Dominated g (fun n => n^d)) : ∃ B, ∀ n, g n ≤ B*n^d := by
  obtain ⟨A,_,ha⟩ := hg
  refine ⟨A*(2*A)^d+2*A,fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,hz]
  have hs : A ≤ A*n := Nat.le_mul_of_pos_right _ (by omega)
  have ht := Nat.le_self_pow (show d ≠ 0 by omega) n
  have h := Nat.pow_le_pow_left (show A*n+A ≤ 2*A*n by linarith) d
  rw [mul_pow] at h
  apply (ha n).trans
  dsimp only
  linarith [Nat.mul_le_mul_left A h,Nat.mul_le_mul_left A ht]

end Filling

namespace Filling

open Polynomial

/-- A uniform lower bound for a rescaled polynomial on any vector of
nonnegative increments dominated by its top-degree increment. -/
lemma leading_bound {p : Polynomial ℚ} {d L B : ℕ} (hd : 2 ≤ d) (hp : p.natDegree = d)
    (hL : 1 ≤ L)
    (large : (B:ℚ) + ∑ r ∈ Finset.range d, |p.coeff r| ≤ p.leadingCoeff * L)
    (v : ℕ → ℚ) (hpos : ∀ r, 0 ≤ v r) (h : ∀ r < d, v r ≤ v d) :
    (B:ℚ)*L*v d ≤ ∑ r ∈ Finset.range (d+1), p.coeff r * L^r * v r := by
  let U := (L:ℚ)^(d-1)*v d
  have hu : 0 ≤ U := mul_nonneg (by positivity) (hpos _)
  have hl : (1:ℚ) ≤ L := by exact_mod_cast hL
  have lower : (L:ℚ)*v d ≤ U := by
    have hh := pow_le_pow_right₀ hl (show 1 ≤ d-1 by omega)
    rw [pow_one] at hh
    exact mul_le_mul_of_nonneg_right hh (hpos _)
  have tail : -(∑ r ∈ Finset.range d, |p.coeff r|)*U ≤
      ∑ r ∈ Finset.range d, p.coeff r * L^r * v r := by
    rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have ht : (L:ℚ)^r*v r ≤ U := mul_le_mul
      (pow_le_pow_right₀ hl (by omega)) (h r hr') (hpos r) (by positivity)
    calc
      -(|p.coeff r| * U) ≤ -(|p.coeff r| * ((L:ℚ)^r*v r)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      _ ≤ _ := by
        rw [← neg_mul,mul_assoc (p.coeff r)]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) (mul_nonneg (by positivity) (hpos _))
  have top : p.coeff d * (L:ℚ)^d * v d = p.leadingCoeff * L * U := by
    rw [show p.coeff d = p.leadingCoeff by rw [← hp,coeff_natDegree]]
    dsimp only [U]
    rw [show (L:ℚ)^d = L*(L:ℚ)^(d-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    ring
  rw [Finset.sum_range_succ,top,mul_assoc]
  apply (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg B)).trans
  linarith [mul_le_mul_of_nonneg_right large hu]

/-- The constant term of p need not be the value at zero. -/
lemma value_split {p : Polynomial ℚ} {d : ℕ} {f : ℕ → ℕ} (hp : p.natDegree = d)
    (hz : f 0 = 0) (he : ∀ n : ℕ, 0 < n → (f n:ℚ) = p.eval (n:ℚ))
    {L : ℕ} (hL : 1 ≤ L) (i : ℕ) :
    (f (L*i):ℚ) = ∑ r ∈ Finset.range (d+1),
      p.coeff r * (L:ℚ)^r * (if i = 0 then 0 else (i:ℚ)^r) := by
  by_cases hi : i = 0
  · simp [hi,hz]
  · rw [he _ (Nat.mul_pos hL (by omega)),eval_eq_sum_range,hp,Nat.cast_mul]
    exact Finset.sum_congr rfl fun j _ => by simp [hi,mul_pow,mul_assoc]

lemma power_increment {d i n : ℕ} (hin : i ≤ n) (r : ℕ) (hr : r ≤ d) :
    0 ≤ (if n = 0 then 0 else (n:ℚ)^r) - (if i = 0 then 0 else (i:ℚ)^r) ∧
    (if n = 0 then 0 else (n:ℚ)^r) - (if i = 0 then 0 else (i:ℚ)^r) ≤
       (if n = 0 then 0 else (n:ℚ)^d) - (if i = 0 then 0 else (i:ℚ)^d) := by
  by_cases hn : n = 0
  · simp [hn,show i = 0 by omega]
  by_cases hi : i = 0
  · simp only [if_neg hn,if_pos hi,sub_zero]
    exact ⟨by positivity,by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < n) hr⟩
  simp only [if_neg hn,if_neg hi]
  have hm := Nat.pow_le_pow_left hin r
  have h := increase_gap (by omega : 0 < i) hin hr
  have h₁ : (↑(n^r - i^r : ℕ):ℚ) ≤ ↑(n^d-i^d : ℕ) := by exact_mod_cast h
  rw [Nat.cast_sub hm,Nat.cast_sub (Nat.pow_le_pow_left hin d)] at h₁
  push_cast at h₁
  exact ⟨sub_nonneg.mpr (by exact_mod_cast hm),h₁⟩


lemma rescaled_gaps {p : Polynomial ℚ} {d : ℕ} {f : ℕ → ℕ} (hd : 2 ≤ d)
    (hp : p.natDegree = d) (hz : f 0 = 0)
    (he : ∀ n : ℕ, 0 < n → (f n:ℚ) = p.eval (n:ℚ)) (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ i n : ℕ, i ≤ n →
      f (L*i) + B*L*(n^d - i^d) ≤ f (L*n) := by
  have pos := positive_leading (p := p) (by omega) (fun n hn => by rw [← he n hn]; positivity)
  let z := ∑ r ∈ Finset.range d, |p.coeff r|
  obtain ⟨L,hL⟩ := exists_nat_gt (((B:ℚ)+z) / p.leadingCoeff)
  have large : (B:ℚ) + z < p.leadingCoeff * L := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp hL
  have hz' : 0 ≤ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : 1 ≤ L := by
    by_contra! hh
    rw [show L = 0 by omega,Nat.cast_zero,mul_zero] at large
    exact large.not_ge (by positivity)
  refine ⟨L,h₁,fun i n hin => ?_⟩
  let v := fun r : ℕ => (if n = 0 then 0 else (n:ℚ)^r) -
    (if i = 0 then 0 else (i:ℚ)^r)
  have hlow := leading_bound hd hp h₁ large.le v
    (fun r => (power_increment (d := r) hin r le_rfl).1)
    (fun r hr => (power_increment hin r hr.le).2)
  have eq : (f (L*n):ℚ) - f (L*i) =
      ∑ r ∈ Finset.range (d+1), p.coeff r * (L:ℚ)^r * v r := by
    rw [value_split hp hz he h₁,value_split hp hz he h₁,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => (mul_sub _ _ _).symm)
  rw [← eq] at hlow
  have vd : v d = (↑(n^d - i^d : ℕ) : ℚ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hin d),Nat.cast_pow,Nat.cast_pow]
    dsimp only [v]
    split_ifs <;> simp_all only [Nat.cast_zero,zero_pow (show d ≠ 0 by omega)]
  rw [vd,le_sub_iff_add_le,add_comm] at hlow
  exact_mod_cast hlow

theorem pay_for_crossings {f g : ℕ → ℕ} {p : Polynomial ℚ} {d : ℕ} (hd : 2 ≤ d)
    (hp : p.natDegree = d) (hf : f 0 = 0) (hg : g 0 = 0)
    (he : ∀ n : ℕ, 0 < n → (f n:ℚ) = p.eval (n:ℚ))
    (h : Dominated g (fun n => n^d)) :
    ∃ L : ℕ, 0 < L ∧ ∀ i j, f (L*i) + g j + L*i*j ≤ f (L*(i+j)) := by
  obtain ⟨B,hB⟩ := power_bound (by omega) hg h
  obtain ⟨L,hL,hgap⟩ := rescaled_gaps hd hp hf he (B+1)
  refine ⟨L,hL,fun i j => ?_⟩
  have h₁ := hgap i (i+j) (Nat.le_add_right _ _)
  have h₂ : j^d + i*j ≤ (i+j)^d - i^d := by
    have := power_gap i j hd
    omega
  have h₃ : g j ≤ (B+1)*L*j^d :=
    (hB j).trans (Nat.mul_le_mul_right _ ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ hL)))
  have h₄ : L*i*j ≤ (B+1)*L*(i*j) := by
    rw [mul_assoc L]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left ((Nat.add_le_add h₃ h₄).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left _ h₂)) _).trans h₁

end Filling

namespace Filling

open Polynomial

variable {G : Type} [Group G]

/-- If the first presentation has exact polynomial Dehn function of degree at
least two, its direct product with any group admitting a matching upper
bound again has an exact polynomial presentation. -/
theorem absorb {k l d : ℕ} (hd : 2 ≤ d)
    (R : Finset (FreeGroup (Fin k))) (S : Finset (FreeGroup (Fin l)))
    (p : Polynomial ℚ) (hp : p.natDegree = d)
    (he : ∀ n : ℕ, 1 ≤ n → (dehn (R : Set (FreeGroup (Fin k))) n:ℚ) = p.eval (n:ℚ))
    (hs : Nonempty (G ≃* PresentedGroup (S : Set (FreeGroup (Fin l)))))
    (hg : Dominated (dehn (S : Set (FreeGroup (Fin l)))) (fun n => n^d)) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty ((PresentedGroup (R : Set (FreeGroup (Fin k))) × G) ≃*
        PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ L : ℕ, 0 < L ∧ (p.comp (C (L:ℚ)*X)+X).natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n:ℚ) =
          (p.comp (C (L:ℚ)*X)+X).eval (n:ℚ) := by
  obtain ⟨L,hL,hh⟩ := pay_for_crossings hd hp (zero_dehn (R : Set (FreeGroup (Fin k))))
    (zero_dehn _) he hg
  obtain ⟨m,T,hT,⟨e⟩,ht⟩ := product_rule (R : Set (FreeGroup (Fin k)))
    (S : Set (FreeGroup (Fin l))) R.finite_toSet S.finite_toSet hL hh
  obtain ⟨f⟩ := hs
  refine ⟨m,hT.toFinset,?_⟩
  rw [Set.Finite.coe_toFinset]
  have hu : (p.comp (C (L:ℚ)*X)).natDegree = d := by
    rw [natDegree_comp, natDegree_C_mul_X _ (by positivity),hp,mul_one]
  refine ⟨⟨(MulEquiv.prodCongr (MulEquiv.refl _) f).trans e.symm⟩,L,hL,?_,fun n hn => ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt,hu]
    rw [hu,natDegree_X]
    exact hd
  · rw [ht,Nat.cast_add,he _ (Nat.mul_pos hL hn),eval_add,eval_comp]
    simp

end Filling

namespace Filling

variable {m : ℕ} {T : Set (FreeGroup (Fin m))}
  {C : FreeGroup (Fin m) → FreeGroup (Fin m) → ℕ → Prop}
  {x y z u v : FreeGroup (Fin m)} {a b : ℕ}

lemma nat_rectangle (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) a) (n : ℕ) :
    C (x^n*y) (y*x^n) (n*a) := by
  induction n with
  | zero => simpa using stay hc y 0
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact shear hc ih h

lemma int_rectangle (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) a) (n : ℤ) :
    C (x^n*y) (y*x^n) (n.natAbs*a) := by
  cases n with
  | ofNat n => simpa using nat_rectangle hc h n
  | negSucc n =>
    rw [zpow_negSucc]
    exact rectangle hc (nat_rectangle hc h (n+1))

lemma cross (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) 1) (r s : ℤ) :
    C (x^r*y^s) (y^s*x^r) (r.natAbs*s.natAbs) := by
  have hu := step_symm hc (int_rectangle hc (step_symm hc (int_rectangle hc h r)) s)
  rwa [mul_one,mul_comm s.natAbs] at hu

lemma left_sweep (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) 1) {u v r i j : ℤ}
    (hs : C (x^(r+u)*z) (y^j*x^(r+u+i)) a) :
    C (x^r*(x^u*y^v*z)) (y^(v+j)*x^(r+(u+i))) ((r+u).natAbs*v.natAbs+a) := by
  have h₁ := suffix_edit hc (cross hc h (r+u) v) z
  have h₂ := prefix_edit hc (y^v) hs
  rw [mul_assoc (y^v)] at h₁
  have H := chain hc h₁ h₂
  simpa only [zpow_add,mul_assoc] using H

/-- Endpoint shifts for two parallel sweeps. After a horizontal step u,
translate the old interval and enlarge it only enough to keep zero inside. -/
lemma width_step {P Q x A : ℤ} (hp : 0 ≤ P) (hq : Q ≤ 0)
    (px : 0 ≤ P+x) (qx : Q+x ≤ 0) (hw : 2*(P-Q) ≤ A+|x|) (u : ℤ) :
    let p := max 0 (P-u)
    let q := min 0 (Q-u)
    0 ≤ p ∧ q ≤ 0 ∧ 0 ≤ p+(u+x) ∧ q+(u+x) ≤ 0 ∧
    2*(p-q) ≤ |u|+A+|u+x| := by
  dsimp only
  simp only [abs_eq_max_neg] at hw ⊢
  omega

lemma cost_step {P Q r s u v : ℤ} {i j B : ℕ}
    (hp : 0 ≤ P) (hq : Q ≤ 0) (hr : P ≤ r+u) (hs : s+u ≤ Q)
    (h : (i:ℤ) + j ≤ (r+u-(s+u))*B) :
    (↑((r+u).natAbs*v.natAbs+i):ℤ) + ↑((s+u).natAbs*v.natAbs+j) ≤
      (r-s)*↑(v.natAbs+B) := by
  push_cast
  simp only [abs_of_nonneg (hp.trans hr),abs_of_nonpos (hs.trans hq)]
  linarith

end Filling

namespace Filling

open Multiplicative
variable {m : ℕ} {T : Set (FreeGroup (Fin m))}
  {C : FreeGroup (Fin m) → FreeGroup (Fin m) → ℕ → Prop}
  {x y z u v : FreeGroup (Fin m)} {a b : ℕ}


set_option maxHeartbeats 700000 in
theorem sweeps (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) 1)
    (π : FreeGroup (Fin m) →* Multiplicative (ℤ × ℤ))
    (axes : ∀ (i : Fin m) (b : Bool),
      ∃ u v : ℤ, u.natAbs + v.natAbs = 1 ∧ FreeGroup.mk [(i,b)] = x^u*y^v ∧
        toAdd (π (FreeGroup.mk [(i,b)])) = (u,v))
    (w : FreeGroup (Fin m)) :
    let α := (toAdd (π w)).1
    let β := (toAdd (π w)).2
    ∃ (A B : ℕ) (P Q : ℤ), A+B=w.toWord.length ∧
      0 ≤ P ∧ Q ≤ 0 ∧ 0 ≤ P+α ∧ Q+α ≤ 0 ∧ 2*(P-Q) ≤ (A:ℤ)+|α| ∧
      ∀ r s : ℤ, P ≤ r → s ≤ Q →
        ∃ i j : ℕ, C (x^r*w) (y^β*x^(r+α)) i ∧ C (x^s*w) (y^β*x^(s+α)) j ∧
          (i:ℤ)+j ≤ (r-s)*B := by
  dsimp only
  generalize hw : w.toWord = l
  rw [show w = FreeGroup.mk l by rw [← hw,FreeGroup.mk_toWord]]
  clear hw w
  induction l with
  | nil =>
    rw [← FreeGroup.one_eq_mk,map_one,toAdd_one]
    refine ⟨0,0,0,0,rfl,le_rfl,le_rfl,by simp,by simp,by simp,fun r s _ _ => ?_⟩
    exact ⟨0,0,by simpa using stay hc (x^r) 0,by simpa using stay hc (x^s) 0,by simp⟩
  | cons c l ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨u,v,hu,he,hπ⟩ := axes a b
    obtain ⟨A,B,P,Q,hl,hp,hq,px,qx,hw,H⟩ := ih
    rw [show FreeGroup.mk ((a,b)::l) = FreeGroup.mk [(a,b)] * FreeGroup.mk l by
      rw [FreeGroup.mul_mk]; rfl,map_mul,toAdd_mul,hπ,he]
    simp only [Prod.fst_add,Prod.snd_add]
    obtain ⟨hp',hq',px',qx',hw'⟩ := width_step hp hq px qx hw u
    refine ⟨u.natAbs+A,v.natAbs+B,_,_,by rw [List.length_cons]; omega,
      hp',hq',px',qx',by simpa only [Nat.cast_add,Int.natCast_natAbs] using hw',?_⟩
    intro r s hr hs
    have hr' : P ≤ r+u := by omega
    have hs' : s+u ≤ Q := by omega
    obtain ⟨i,j,h₁,h₂,hb⟩ := H (r+u) (s+u) hr' hs'
    exact ⟨_,_,left_sweep hc h h₁,left_sweep hc h h₂,
      cost_step (v := v) hp hq hr' hs' hb⟩

lemma undo_conj (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (g : FreeGroup (Fin m)) (h : C (g*z) g a) :
    C z 1 a := by
  simpa only [inv_mul_cancel_left,inv_mul_cancel] using prefix_edit hc g⁻¹ h

/-- The two sweeps of a closed word have combined cost at most the
horizontal width times the number of vertical letters. -/
lemma square_bound (hc : ∀ x y n, C x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure T ∧ area T (x*y⁻¹) ≤ n) (h : C (x*y) (y*x) 1)
    (π : FreeGroup (Fin m) →* Multiplicative (ℤ × ℤ))
    (axes : ∀ (i : Fin m) (b : Bool),
      ∃ u v : ℤ, u.natAbs + v.natAbs = 1 ∧ FreeGroup.mk [(i,b)] = x^u*y^v ∧
        toAdd (π (FreeGroup.mk [(i,b)])) = (u,v))
    (w : FreeGroup (Fin m)) (hw : π w = 1) :
    w ∈ Subgroup.normalClosure T ∧ 16*area T w ≤ w.toWord.length ^ 2 := by
  have hs := sweeps hc h π axes w
  rw [hw,toAdd_one] at hs
  simp only [Prod.fst_zero,Prod.snd_zero,abs_zero,add_zero,zpow_zero,one_mul] at hs
  obtain ⟨A,B,P,Q,hl,_,_,_,_,hwid,H⟩ := hs
  obtain ⟨i,j,h₁,h₂,hb⟩ := H P Q le_rfl le_rfl
  obtain ⟨hm,hi⟩ := from_nil hc (undo_conj hc _ h₁)
  have hj := (from_nil hc (undo_conj hc _ h₂)).2
  refine ⟨hm,?_⟩
  have hcost : (4:ℤ)*(area T w) ≤ (A:ℤ)*B := by
    have := mul_le_mul_of_nonneg_right hwid (Nat.cast_nonneg (α := ℤ) B)
    linarith [show (area T w:ℤ) ≤ i by exact_mod_cast hi,
      show (area T w:ℤ) ≤ j by exact_mod_cast hj]
  have hc' : 4*area T w ≤ A*B := by exact_mod_cast hcost
  rw [← hl]
  have h₀ : 4*(A*B) ≤ (A+B)^2 := by nlinarith [sq_nonneg ((A:ℤ)-B)]
  linarith

end Filling

namespace Filling

variable {m : ℕ} {T : Set (FreeGroup (Fin m))}
    (ρ : FreeGroup (Fin m) →* Equiv.Perm (ℤ × ℤ)) (Z : Equiv.Perm (ℤ × ℤ))

lemma central_image (h : ∀ i, Commute (ρ (FreeGroup.of i)) Z)
    (w : FreeGroup (Fin m)) : Commute (ρ w) Z := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact h i
  | inv_of i ih => rw [map_inv]; exact ih.inv_left
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

lemma action_lower (hr : ∀ r ∈ T, ρ r = Z)
    (hc : ∀ i, Commute (ρ (FreeGroup.of i)) Z)
    (hz : ∀ t : ℤ × ℤ, (Z t).2 = t.2 + 1)
    {w : FreeGroup (Fin m)} (hw : w ∈ Subgroup.normalClosure T) (t : ℤ × ℤ) :
    (ρ w t).2 ≤ t.2 + (area T w : ℤ) := by
  have step (x : FreeGroup (Fin m)) (hx : x ∈ conjRels T) (u : ℤ × ℤ) :
      (ρ x u).2 ≤ u.2 + 1 := by
    obtain ⟨g,r,h,h'|h'⟩ := hx
    · rw [h',map_mul,map_mul,map_inv,hr r h,(central_image ρ Z hc g).mul_inv_cancel,hz]
    · rw [h',map_mul,map_mul,map_inv,map_inv,hr r h,
        (central_image ρ Z hc g).inv_right.mul_inv_cancel]
      have hh := hz (Z⁻¹ u)
      rw [show Z (Z⁻¹ u) = u from Z.apply_symm_apply u] at hh
      omega
  obtain ⟨l,hl,h,rfl⟩ := minimal hw
  rw [← hl]
  clear hw hl
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,map_mul,Equiv.Perm.mul_apply,List.length_cons]
    have h₁ := step x (h x List.mem_cons_self) (ρ l.prod t)
    have h₂ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    omega

lemma shear_pow {X : Equiv.Perm (ℤ × ℤ)}
    (h : ∀ t : ℤ × ℤ, X t = (t.1,t.2+t.1)) (n : ℕ) (t : ℤ × ℤ) :
    (X^n) t = (t.1,t.2 + n*t.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,h]
    simp
    ring

lemma translate_pow {Y : Equiv.Perm (ℤ × ℤ)}
    (h : ∀ t : ℤ × ℤ, Y t = (t.1+1,t.2)) (n : ℕ) (t : ℤ × ℤ) :
    (Y^n) t = (t.1+n,t.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,h]
    simp [add_assoc]

/-- The commutator of powers moves the second coordinate by n squared.
Each defining cell moves it by only one in absolute value. -/
lemma rectangle_lower (hr : ∀ r ∈ T, ρ r = Z)
    (hc : ∀ i, Commute (ρ (FreeGroup.of i)) Z)
    (hz : ∀ t : ℤ × ℤ, (Z t).2 = t.2 + 1)
    {x y : FreeGroup (Fin m)}
    (hx : ∀ t : ℤ × ℤ, ρ x t = (t.1,t.2+t.1))
    (hy : ∀ t : ℤ × ℤ, ρ y t = (t.1+1,t.2))
    (n : ℕ) (h : x^n*y^n*(y^n*x^n)⁻¹ ∈ Subgroup.normalClosure T) :
    n^2 ≤ area T (x^n*y^n*(y^n*x^n)⁻¹) := by
  have hb := action_lower ρ Z hr hc hz h (ρ (y^n*x^n) (0,0))
  rw [map_mul ρ (x^n*y^n), map_inv, Equiv.Perm.mul_apply,show (ρ (y^n*x^n))⁻¹ (ρ (y^n*x^n) (0,0)) = (0,0) from
      (ρ (y^n*x^n)).symm_apply_apply _] at hb
  rw [map_mul,map_mul,map_pow,map_pow,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    shear_pow hx,translate_pow hy,translate_pow hy,shear_pow hx] at hb
  simp only [mul_zero,add_zero,zero_add] at hb
  rw [pow_two]
  exact_mod_cast hb

end Filling

namespace Filling

open Multiplicative

theorem large_squares :
    let x := FreeGroup.of (0 : Fin 2)
    let y := FreeGroup.of (1 : Fin 2)
    let T := ({x*y*(y*x)⁻¹} : Set (FreeGroup (Fin 2)))
    ∀ n : ℕ, n^2 ≤ dehn T (4*n) := by
  let X : Equiv.Perm (ℤ × ℤ) :=
    ⟨fun t => (t.1,t.2+t.1),fun t => (t.1,t.2-t.1),
      fun t => by simp,fun t => by simp⟩
  let Y : Equiv.Perm (ℤ × ℤ) :=
    ⟨fun t => (t.1+1,t.2),fun t => (t.1-1,t.2),
      fun t => by simp,fun t => by simp⟩
  let Z : Equiv.Perm (ℤ × ℤ) :=
    ⟨fun t => (t.1,t.2+1),fun t => (t.1,t.2-1),
      fun t => by simp,fun t => by simp⟩
  let ρ := FreeGroup.lift (fun i : Fin 2 => if i = 0 then X else Y)
  intro x y T n
  have hx : ρ x = X := by simp [ρ,x]
  have hy : ρ y = Y := by simp [ρ,y]
  have hT : ∀ r ∈ T, ρ r = Z := by
    rintro r hr
    have : r = x*y*(y*x)⁻¹ := Set.mem_singleton_iff.mp hr
    rw [this,map_mul,map_inv,map_mul,map_mul,hx,hy,mul_inv_eq_iff_eq_mul]
    apply Equiv.ext
    intro t
    change (t.1+1, t.2+(t.1+1)) = (t.1+1,t.2+t.1+1)
    rw [add_assoc]
  have hc : ∀ i, Commute (ρ (FreeGroup.of i)) Z := by
    intro i
    apply Equiv.ext
    intro t
    fin_cases i
    · change (ρ x*Z) t = (Z*ρ x) t
      rw [hx]
      change (t.1,t.2+1+t.1) = (t.1,t.2+t.1+1)
      rw [add_right_comm]
    · change (ρ y*Z) t = (Z*ρ y) t
      rw [hy]
      rfl
  have h : x^n*y^n*(y^n*x^n)⁻¹ ∈ Subgroup.normalClosure T := by
    have H : Commute (PresentedGroup.mk T x) (PresentedGroup.mk T y) := by
      have h₀ := PresentedGroup.one_of_mem (show x*y*(y*x)⁻¹ ∈ T from Set.mem_singleton _)
      rw [map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one] at h₀
      exact h₀
    rw [← PresentedGroup.mk_eq_one_iff,map_mul,map_inv,map_mul,map_mul,map_pow,map_pow,
      mul_inv_eq_one]
    exact (H.pow_pow n n).eq
  have low := rectangle_lower ρ Z hT hc (fun _ => rfl)
    (fun t => by rw [hx]; rfl) (fun t => by rw [hy]; rfl) n h
  apply low.trans
  apply at_most h
  have ha : (x^n).toWord.length = n := by simp [x,FreeGroup.toWord_of_pow]
  have hb : (y^n).toWord.length = n := by simp [y,FreeGroup.toWord_of_pow]
  apply (len_mul _ _).trans
  rw [len_inv]
  have h₁ := len_mul (x^n) (y^n)
  have h₂ := len_mul (y^n) (x^n)
  omega

lemma lattice_point (x y : Multiplicative (ℤ × ℤ))
    (hx : toAdd x = (1,0)) (hy : toAdd y = (0,1)) (a b : ℤ) :
    toAdd (x^a*y^b) = (a,b) := by
  have H (z : Multiplicative (ℤ × ℤ)) (n : ℤ) :
      toAdd (z^n) = (n * (toAdd z).1,n * (toAdd z).2) := by
    cases n with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast,zpow_natCast,toAdd_pow]
      ext <;> simp [nsmul_eq_mul]
    | negSucc n =>
      rw [zpow_negSucc,toAdd_inv,toAdd_pow]
      ext <;> simp [nsmul_eq_mul,Int.negSucc_eq] <;> ring
  rw [toAdd_mul,H,H,hx,hy]
  simp [Prod.mk_add_mk]


/- A concrete quadratic example. For the square grid presentation it is
enough to determine the Dehn function at lengths divisible by four. -/
set_option maxHeartbeats 700000 in
theorem flat_plane :
    let x := FreeGroup.of (0 : Fin 2)
    let y := FreeGroup.of (1 : Fin 2)
    let T := ({x*y*(y*x)⁻¹} : Set (FreeGroup (Fin 2)))
    Nonempty (PresentedGroup T ≃* Multiplicative (ℤ × ℤ)) ∧
      (∀ n, 16*dehn T n ≤ n^2) ∧ (∀ n, dehn T (4*n) = n^2) := by
  intro x y T
  let π := FreeGroup.lift (fun i : Fin 2 =>
    ofAdd (if i = 0 then ((1:ℤ),(0:ℤ)) else (0,1)))
  have hx : toAdd (π x) = (1,0) := by simp [π,x]
  have hy : toAdd (π y) = (0,1) := by simp [π,y]
  have axes (i : Fin 2) (b : Bool) :
      ∃ u v : ℤ, u.natAbs+v.natAbs=1 ∧ FreeGroup.mk [(i,b)] = x^u*y^v ∧
        toAdd (π (FreeGroup.mk [(i,b)])) = (u,v) := by
    suffices h : ∃ u v : ℤ, u.natAbs+v.natAbs=1 ∧ FreeGroup.mk [(i,b)] = x^u*y^v by
      obtain ⟨u,v,h₁,h₂⟩ := h
      refine ⟨u,v,h₁,h₂,?_⟩
      rw [h₂,map_mul,map_zpow,map_zpow]
      exact lattice_point _ _ hx hy u v
    fin_cases i <;> cases b
    · exact ⟨-1,0,rfl,by rw [single_inv,zpow_neg_one,zpow_zero,mul_one]; rfl⟩
    · exact ⟨1,0,rfl,by rw [zpow_one,zpow_zero,mul_one]; rfl⟩
    · exact ⟨0,-1,rfl,by rw [single_inv,zpow_zero,zpow_neg_one,one_mul]; rfl⟩
    · exact ⟨0,1,rfl,by rw [zpow_zero,zpow_one,one_mul]; rfl⟩
  let C (a b : FreeGroup (Fin 2)) (n : ℕ) :=
    a*b⁻¹ ∈ Subgroup.normalClosure T ∧ area T (a*b⁻¹) ≤ n
  have hc : ∀ a b n, C a b n ↔ a*b⁻¹ ∈ Subgroup.normalClosure T ∧ area T (a*b⁻¹) ≤ n :=
    fun _ _ _ => Iff.rfl
  have h : C (x*y) (y*x) 1 := step_cell hc (Set.mem_singleton _)
  have ker : Subgroup.normalClosure T = π.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro r hr
      have hr' : r = x*y*(y*x)⁻¹ := Set.mem_singleton_iff.mp hr
      change r ∈ π.ker
      rw [hr',MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (π y),mul_inv_cancel]
    · intro w hw
      exact (square_bound hc h π axes w (MonoidHom.mem_ker.mp hw)).1
  have surj : Function.Surjective π := by
    intro z
    refine ⟨x^((toAdd z).1)*y^((toAdd z).2),toAdd.injective ?_⟩
    rw [map_mul,map_zpow,map_zpow,lattice_point _ _ hx hy]
  have bound (n : ℕ) : 16*dehn T n ≤ n^2 := by
    obtain ⟨w,hl,hm,ha⟩ := worst T n
    rw [← ha]
    rw [ker] at hm
    exact (square_bound hc h π axes w (MonoidHom.mem_ker.mp hm)).2.trans
      (Nat.pow_le_pow_left hl _)
  refine ⟨⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective π surj)⟩,bound,fun n => ?_⟩
  exact le_antisymm (by nlinarith [bound (4*n)]) (large_squares n)

end Filling

namespace Filling

open Polynomial

/-- The square lattice has a finite presentation with exact filling function
n squared plus n. In particular all positive arguments, odd ones included,
are covered by one formula. -/
theorem exact_grid :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (PresentedGroup (T : Set (FreeGroup (Fin m))) ≃* Multiplicative (ℤ × ℤ)) ∧
      ∀ n, dehn (T : Set (FreeGroup (Fin m))) n = n^2+n := by
  let x := FreeGroup.of (0 : Fin 2)
  let y := FreeGroup.of (1 : Fin 2)
  let R : Finset (FreeGroup (Fin 2)) := {x*y*(y*x)⁻¹}
  obtain ⟨m,T,⟨e⟩,ht⟩ := dilate R (show 0 < 4 by decide) 0
  have hR : (R : Set (FreeGroup (Fin 2))) = {x*y*(y*x)⁻¹} := by ext; simp [R]
  rw [hR] at e ht
  obtain ⟨⟨q⟩,_,he⟩ := flat_plane
  refine ⟨m,T,⟨e.symm.trans q⟩,fun n => ?_⟩
  rw [ht,he,zero_add,one_mul]

theorem quadratic_seed :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)), ∃ p : Polynomial ℚ, p.natDegree = 2 ∧
      ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n:ℚ) = p.eval (n:ℚ) := by
  obtain ⟨m,T,_,ht⟩ := exact_grid
  refine ⟨m,T,X^2+X,?_,fun n _ => ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  · simp [ht]

end Filling

namespace Filling

open Polynomial Filter

lemma positive_from_diff {f : ℕ → ℤ}
    (h : ∀ᶠ n in atTop, 0 < fwdDiff 1 f n) : ∀ᶠ n in atTop, 0 < f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have ha (n : ℕ) (hn : N ≤ n) : f N + n ≤ f n + N := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hh := hN n hn
      change 0 < f (n+1) - f n at hh
      omega
  refine eventually_atTop.mpr ⟨N+(f N).natAbs+1,fun n hn => ?_⟩
  have := ha n (by omega)
  omega

lemma positive_from_iter {f : ℕ → ℤ} {d : ℕ}
    (h : ∀ᶠ n in atTop, 0 < (fwdDiff 1)^[d] f n) : ∀ᶠ n in atTop, 0 < f n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (positive_from_diff h)

lemma diff_sub {A : Type} [AddCommGroup A] (d : ℕ) (f g : ℕ → A) :
    (fwdDiff 1)^[d] (f-g) = (fwdDiff 1)^[d] f - (fwdDiff 1)^[d] g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f,
      Function.iterate_succ_apply' _ _ g,ih]
    ext n
    simp only [fwdDiff,Pi.sub_apply]
    abel

lemma diff_restrict {A : Type} [CommRing A] (d : ℕ) (f : A → A) (n : ℕ) :
    (fwdDiff 1)^[d] (fun i : ℕ => f i) n = (fwdDiff 1)^[d] f (n:A) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f]
    simp only [fwdDiff,ih,Nat.cast_add,Nat.cast_one]

lemma diff_constant {A : Type} [CommRing A] (d : ℕ) (c : A) (n : ℕ) :
    (fwdDiff 1)^[d] (fun i : ℕ => c*(i:A)^d) n = c*d.factorial := by
  have hh : (fun i : A => c*i^d) = c • (fun i : A => i^d) := by rfl
  rw [diff_restrict d (fun x : A => c*x^d) n,hh,fwdDiff_iter_const_smul,
    fwdDiff_iter_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]

lemma diff_cast (d : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    (fwdDiff 1)^[d] (fun i => (f i:ℚ)) n = (↑((fwdDiff 1)^[d] f n : ℤ) : ℚ) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f]
    simp only [fwdDiff,ih,Int.cast_sub]


/-- For an integer sequence between zero and a degree d upper bound,
eventual monotonicity of its d-th forward difference in either direction
already implies eventual constancy of that difference. -/
theorem stabilize {f : ℕ → ℤ} {d N : ℕ} {K : ℤ}
    (h₀ : ∀ n, 0 ≤ f n) (hk : ∀ n, f n ≤ K*(n:ℤ)^d)
    (hm : (∀ m n, N ≤ m → m ≤ n → (fwdDiff 1)^[d] f m ≤ (fwdDiff 1)^[d] f n) ∨
      (∀ m n, N ≤ m → m ≤ n → (fwdDiff 1)^[d] f n ≤ (fwdDiff 1)^[d] f m)) :
    ∃ b : ℤ, ∀ᶠ n in atTop, (fwdDiff 1)^[d] f n = b := by
  let F := (fwdDiff 1)^[d] f
  let P := fun z : ℤ => ∃ i, N ≤ i ∧ F i = z
  have inh : ∃ z, P z := ⟨_,N,le_rfl,rfl⟩
  rcases hm with up | down
  · have ub : ∀ z, P z → z ≤ K*d.factorial := by
      rintro _ ⟨i,hi,rfl⟩
      by_contra! bad
      let g := fun i : ℕ => K*(i:ℤ)^d
      have rise : ∀ᶠ n in atTop, 0 < (fwdDiff 1)^[d] (f-g) n := by
        refine eventually_atTop.mpr ⟨i,fun n hn => ?_⟩
        rw [diff_sub,Pi.sub_apply,sub_pos]
        dsimp only [g]
        rw [diff_constant]
        exact bad.trans_le (up i n hi hn)
      obtain ⟨n,h⟩ := (positive_from_iter rise).exists
      exact (hk n).not_gt (sub_pos.mp h)
    obtain ⟨b,⟨i,hi,he⟩,hb⟩ := Int.exists_greatest_of_bdd ⟨_,ub⟩ inh
    refine ⟨b,eventually_atTop.mpr ⟨i,fun n hn => ?_⟩⟩
    exact le_antisymm (hb _ ⟨n,hi.trans hn,rfl⟩) (he ▸ up i n hi hn)
  · have lb : ∀ z, P z → 0 ≤ z := by
      rintro _ ⟨i,hi,rfl⟩
      by_contra! bad
      let g := fun i : ℕ => (0:ℤ)*(i:ℤ)^d
      have fall : ∀ᶠ n in atTop, 0 < (fwdDiff 1)^[d] (g-f) n := by
        refine eventually_atTop.mpr ⟨i,fun n hn => ?_⟩
        rw [diff_sub,Pi.sub_apply,sub_pos]
        dsimp only [g]
        rw [diff_constant,zero_mul]
        exact (down i n hi hn).trans_lt bad
      obtain ⟨n,h⟩ := (positive_from_iter fall).exists
      rw [Pi.sub_apply] at h
      dsimp only [g] at h
      linarith [h₀ n]
    obtain ⟨b,⟨i,hi,he⟩,hb⟩ := Int.exists_least_of_bdd ⟨_,lb⟩ inh
    refine ⟨b,eventually_atTop.mpr ⟨i,fun n hn => ?_⟩⟩
    exact le_antisymm (he ▸ down i n hi hn) (hb _ ⟨n,hi.trans hn,rfl⟩)

end Filling

namespace Filling

open Polynomial Filter

lemma primitive_constant {f : ℕ → ℚ} (h : ∀ᶠ n in atTop, fwdDiff 1 f n = 0) :
    ∃ c, ∀ᶠ n in atTop, f n = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨f N,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (sub_eq_zero.mp (hN n hn)).trans ih

/-- Peel off the leading monomial one finite difference at a time. -/
lemma eventually_polynomial {d : ℕ} {f : ℕ → ℚ} {b : ℚ}
    (h : ∀ᶠ n in atTop, (fwdDiff 1)^[d] f n = b) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧ ∀ᶠ n in atTop, f n = p.eval (n:ℚ) := by
  induction d generalizing f b with
  | zero =>
    exact ⟨C b,by simp,by simpa using h⟩
  | succ d ih =>
    let a : ℚ := b / ((d+1).factorial:ℚ)
    let g : ℕ → ℚ := fun n => a*(n:ℚ)^(d+1)
    have h₀ : ∀ᶠ n in atTop, fwdDiff 1 ((fwdDiff 1)^[d] (f-g)) n = 0 := by
      filter_upwards [h] with n hn
      rw [← Function.iterate_succ_apply' (fwdDiff (1:ℕ)) d (f-g),diff_sub,Pi.sub_apply,hn]
      dsimp only [g,a]
      rw [diff_constant,div_mul_cancel₀ _ (by positivity),sub_self]
    obtain ⟨c,hc⟩ := primitive_constant h₀
    obtain ⟨p,hp,he⟩ := ih hc
    refine ⟨p + C a * X^(d+1),?_,?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (natDegree_mul_le).trans (by simp)
    · filter_upwards [he] with n hn
      rw [Pi.sub_apply] at hn
      rw [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      exact (sub_eq_iff_eq_add.mp hn)

lemma eventual_upper {f : ℕ → ℕ} {L d : ℕ} (hL : 0 < L) (hm : Monotone f)
    {q : Polynomial ℚ} (hd : q.natDegree ≤ d)
    (he : ∀ᶠ n in atTop, (f (L*n):ℚ) = q.eval (n:ℚ)) :
    Dominated f (fun n => n^d) := by
  let A := ∑ r ∈ Finset.range (q.natDegree+1), |q.coeff r|
  obtain ⟨K,hK⟩ := exists_nat_gt A
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let B := K+N+1
  refine ⟨B,by omega,fun n => ?_⟩
  let t := B*n+B
  have ht : 0 < t := by dsimp [t,B]; omega
  have htn : n ≤ L*t :=
    le_trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans
      (Nat.le_add_right _ B)) (Nat.le_mul_of_pos_left _ hL)
  have ha : q.eval (t:ℚ) ≤ A * t^d := by
    rw [eval_eq_sum_range]
    dsimp only [A]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hd' : r ≤ d := by have := Finset.mem_range.mp hr; omega
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ (t:ℚ)^r)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right ht hd') (abs_nonneg _)
  have hs : (f (L*t) : ℚ) ≤ B * (t:ℚ)^d := by
    rw [hN t (by dsimp [t,B]; omega)]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (hK.le.trans (Nat.cast_le.mpr (by omega : K ≤ B))) (by positivity))
  have hx : f (L*t) ≤ B*t^d := by exact_mod_cast hs
  exact ((hm htn).trans hx).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))

lemma strict_degree {f : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (low : Dominated (fun n => n^d) f)
    (high : Dominated f (fun n => n^(d-1))) (hz : f 0 = 0) : False := by
  obtain ⟨A,_,ha⟩ := low
  obtain ⟨B,hB⟩ := power_bound (by omega) hz high
  have hn : Dominated (fun n => n^d) (fun n => n^(d-1)) := by
    let K := A*B+A+1
    refine ⟨K,by omega,fun n => ?_⟩
    have h₁ := hB (A*n+A)
    have h₂ : A*n+A ≤ K*n+K := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    have h₃ : A*f (A*n+A) ≤ K*(K*n+K)^(d-1) := by
      apply (Nat.mul_le_mul_left A h₁).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₂ _)
    apply (ha n).trans
    dsimp only
    omega
  obtain ⟨C,hC⟩ := power_bound (by omega) (by simp [show d ≠ 0 by omega]) hn
  have ht := hC (C+1)
  have h₀ : (C+1)^d = (C+1)*(C+1)^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [h₀] at ht
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right ht (by positivity))

end Filling

namespace Filling

open Polynomial Filter

/-- A one-sided condition on differences at multiples is enough. -/
theorem from_differences {G : Type} [Group G] {k d L : ℕ} (hd : 2 ≤ d)
    (R : Finset (FreeGroup (Fin k)))
    (hG : Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))))
    (h : Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d)) (hL : 0 < L)
    (hF :
      let F := (fwdDiff (1:ℕ))^[d]
        (fun n : ℕ => (dehn (R : Set (FreeGroup (Fin k))) (L*n):ℤ))
      (∃ N : ℕ, (∀ i j, N ≤ i → i ≤ j → F i ≤ F j) ∨
       (∀ i j, N ≤ i → i ≤ j → F j ≤ F i))) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (G ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ) := by
  let f := dehn (R : Set (FreeGroup (Fin k)))
  let g := fun n : ℕ => (f (L*n) : ℤ)
  obtain ⟨B,hB⟩ := power_bound (by omega) (zero_dehn _) h.1
  have high (n : ℕ) : g n ≤ (↑(B*L^d : ℕ):ℤ)*(n:ℤ)^d := by
    have h₁ := hB (L*n)
    rw [mul_pow,← mul_assoc] at h₁
    dsimp only [g,f]
    exact_mod_cast h₁
  obtain ⟨N,hN⟩ := hF
  obtain ⟨b,hb⟩ := stabilize (f := g) (d := d) (N := N) (fun n => Nat.cast_nonneg _) high hN
  have hh : ∀ᶠ n in atTop, (fwdDiff (1:ℕ))^[d] (fun i => (g i:ℚ)) n = b := by
    filter_upwards [hb] with n hn
    rw [diff_cast,hn]
  obtain ⟨q,hq,he⟩ := eventually_polynomial hh
  have eq : ∀ᶠ n in atTop, (f (L*n):ℚ) = q.eval (n:ℚ) := by
    simpa only [g,Int.cast_natCast] using he
  have deg : q.natDegree = d := by
    by_contra hne
    have hu := eventual_upper hL (monotone_dehn _) (show q.natDegree ≤ d-1 by omega) eq
    exact strict_degree hd h.2 hu (zero_dehn _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp eq
  exact from_multiples hd R hG hL q deg hM

end Filling

namespace Filling

variable {k m : ℕ} {R : Set (FreeGroup (Fin k))} {T : Set (FreeGroup (Fin m))}

/-- Substituting a filling of length at most K for each defining relator. -/
lemma substitute (p : FreeGroup (Fin k) →* FreeGroup (Fin m))
    (hp : ∀ x ∈ Subgroup.normalClosure R, p x ∈ Subgroup.normalClosure T)
    {K : ℕ} (hK : ∀ r ∈ R, area T (p r) ≤ K)
    {w} (hw : w ∈ Subgroup.normalClosure R) : area T (p w) ≤ K*area R w := by
  have cell (x) (h : x ∈ conjRels R) : area T (p x) ≤ K := by
    obtain ⟨g,r,hr,rfl|rfl⟩ := h
    · rw [map_mul,map_mul,map_inv]
      exact (cost_conj (hp _ (Subgroup.subset_normalClosure hr)) (p g)).trans (hK r hr)
    · rw [map_mul,map_mul,map_inv,map_inv]
      have h₁ := hp r (Subgroup.subset_normalClosure hr)
      exact (cost_conj ((Subgroup.normalClosure T).inv_mem h₁) (p g)).trans
        ((cost_inv h₁).trans (hK r hr))
  obtain ⟨l,hl,hc,rfl⟩ := minimal hw
  rw [← hl]
  clear hl hw
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hc x List.mem_cons_self
    have hall : ∀ r ∈ l, r ∈ conjRels R := fun r hr => hc r (List.mem_cons_of_mem x hr)
    have h₁ := hp x (cell_mem hx)
    have h₂ := hp l.prod ((Subgroup.normalClosure R).list_prod_mem (fun r hr => cell_mem (hall r hr)))
    rw [List.prod_cons,map_mul,List.length_cons,Nat.mul_succ,add_comm]
    exact (cost_mul h₁ h₂).trans (Nat.add_le_add (cell x hx) (ih hall))

lemma lifted_substitution (φ : PresentedGroup R →* PresentedGroup T) :
    ∃ p : FreeGroup (Fin k) →* FreeGroup (Fin m),
      (∀ w, PresentedGroup.mk T (p w) = φ (PresentedGroup.mk R w)) ∧
        ∀ w ∈ Subgroup.normalClosure R, p w ∈ Subgroup.normalClosure T := by
  choose g hg using fun i : Fin k =>
    PresentedGroup.mk_surjective T (φ (PresentedGroup.mk R (FreeGroup.of i)))
  let p := FreeGroup.lift g
  have h : (PresentedGroup.mk T).comp p = φ.comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom
    intro i
    simpa [p] using hg i
  have he (w) : PresentedGroup.mk T (p w) = φ (PresentedGroup.mk R w) :=
    DFunLike.congr_fun h w
  refine ⟨p,he,fun w hw => ?_⟩
  rw [← PresentedGroup.mk_eq_one_iff,he,PresentedGroup.mk_eq_one_iff.mpr hw,map_one]

lemma transfer_estimate (φ : PresentedGroup R ≃* PresentedGroup T) (hT : T.Finite) :
    ∃ K L D : ℕ, ∀ n, dehn R n ≤ K*n+D*dehn T (L*n) := by
  classical
  obtain ⟨p,hp,pT⟩ := lifted_substitution φ.toMonoidHom
  obtain ⟨e,he,eR⟩ := lifted_substitution φ.symm.toMonoidHom
  let K := Finset.univ.sup fun i : Fin k =>
    area R (FreeGroup.of i * (e (p (FreeGroup.of i)))⁻¹)
  let L := Finset.univ.sup fun i : Fin k => (p (FreeGroup.of i)).toWord.length
  let D := hT.toFinset.sup fun r => area R (e r)
  have hD (r) (hr : r ∈ T) : area R (e r) ≤ D :=
    Finset.le_sup (f := fun r => area R (e r)) (hT.mem_toFinset.mpr hr)
  have letCost (a : Fin k) : let x := FreeGroup.of a
      ∃ j t : ℕ, j+t=1 ∧ (p x).toWord.length ≤ j+L*t ∧
        x*(e (p x))⁻¹ ∈ Subgroup.normalClosure R ∧ area R (x*(e (p x))⁻¹) ≤ K*t := by
    refine ⟨0,1,rfl,?_,?_,?_⟩
    · rw [zero_add,mul_one]
      exact Finset.le_sup (f := fun i => (p (FreeGroup.of i)).toWord.length) (Finset.mem_univ a)
    · rw [← PresentedGroup.mk_eq_one_iff,map_mul,map_inv,he,hp]
      simp
    · rw [mul_one]
      exact Finset.le_sup (f := fun i =>
        area R (FreeGroup.of i * (e (p (FreeGroup.of i)))⁻¹)) (Finset.mem_univ a)
  refine ⟨K,L+1,D,fun n => ?_⟩
  obtain ⟨w,hl,hw,ha⟩ := worst R n
  obtain ⟨j,t,hjt,hs,hm,hc⟩ := edit_word p e letCost w
  have ht := pT w hw
  have h₁ := eR _ ht
  have bound : (p w).toWord.length ≤ (L+1)*n := by
    have h₀ := Nat.mul_le_mul_left L (show t ≤ n by omega)
    rw [Nat.add_mul,one_mul]
    omega
  have h₂ := (substitute e eR hD ht).trans (Nat.mul_le_mul_left D (at_most ht bound))
  have h₃ := (cost_mul hm h₁).trans
    (Nat.add_le_add (hc.trans (Nat.mul_le_mul_left K (show t ≤ n by omega))) h₂)
  rwa [inv_mul_cancel_right,ha] at h₃


lemma compare_presentations (φ : PresentedGroup R ≃* PresentedGroup T) (hT : T.Finite) :
    Dominated (dehn R) (dehn T) := by
  obtain ⟨K,L,D,h⟩ := transfer_estimate φ hT
  let B := K+L+D+1
  refine ⟨B,by omega,fun n => (h n).trans ?_⟩
  have harg : L*n ≤ B*n+B := (Nat.mul_le_mul_right _ (by omega : L ≤ B)).trans
    (Nat.le_add_right _ _)
  have h₁ := Nat.mul_le_mul (show D ≤ B by omega) (monotone_dehn T harg)
  have h₂ := Nat.mul_le_mul_right n (show K ≤ B by omega)
  omega

lemma trans_dom {f g h : ℕ → ℕ} (h₁ : Dominated f g) (h₂ : Dominated g h)
    (hm : Monotone h) : Dominated f h := by
  obtain ⟨A,_,hA⟩ := h₁
  obtain ⟨B,_,hB⟩ := h₂
  let s := B*A+B
  let D := A*B+s+(A*s+A)+1
  have hC : A*s+A ≤ D := by omega
  have hs : s ≤ D := by omega
  have hAB : A*B ≤ D := by omega
  refine ⟨D,by omega,fun n => (hA n).trans ?_⟩
  let t := B*(A*n+A)+B
  have ta : t ≤ s*n+s := by
    dsimp [t,s]
    nlinarith [Nat.zero_le (B*n)]
  have tb := ta.trans (Nat.add_le_add (Nat.mul_le_mul_right n hs) hs)
  have hu := Nat.mul_le_mul hAB (hm tb)
  have hh := Nat.mul_le_mul_left A (hB (A*n+A))
  have ht := Nat.mul_le_mul_left A ta
  have hmul := Nat.mul_le_mul_right n hC
  dsimp only [t] at hu ht
  linarith

/-- Presentation invariance here is derived from the same explicit editing
inequalities as the exact formulas. -/
lemma invariant_degree {d : ℕ} (hR : R.Finite) (hT : T.Finite)
    (φ : PresentedGroup R ≃* PresentedGroup T)
    (he : Equivalent (dehn R) (fun n => n^d)) :
    Equivalent (dehn T) (fun n => n^d) :=
  ⟨trans_dom (compare_presentations φ.symm hR) he.1 (fun _ _ h => Nat.pow_le_pow_left h _),
   trans_dom he.2 (compare_presentations φ hT) (monotone_dehn T)⟩

end Filling

namespace Filling

open Polynomial

/-- Exact polynomial behavior in one presentation is equivalent to an
eventual sign on differences along multiples in some presentation. -/
theorem exact_of_sign {G : Type} [Group G] {d : ℕ} (hd : 2 ≤ d)
    (he : ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))) ∧
      Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d))
    (hs : ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))) ∧
      ∃ L : ℕ, 0 < L ∧
        let F := (fwdDiff (1:ℕ))^[d] (fun n : ℕ => (dehn (R : Set (FreeGroup (Fin k))) (L*n):ℤ))
        (∃ N : ℕ, (∀ i j, N ≤ i → i ≤ j → F i ≤ F j) ∨
          (∀ i j, N ≤ i → i ≤ j → F j ≤ F i))) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (G ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨k,R,⟨e⟩,hr⟩ := he
  obtain ⟨m,T,⟨f⟩,L,hL,hF⟩ := hs
  have h := invariant_degree R.finite_toSet T.finite_toSet (e.symm.trans f) hr
  exact from_differences hd T ⟨f⟩ h hL hF

lemma diff_local {f g : ℕ → ℚ} {N : ℕ} (h : ∀ n, N ≤ n → f n = g n)
    (d : ℕ) (n : ℕ) (hn : N ≤ n) :
    (fwdDiff 1)^[d] f n = (fwdDiff 1)^[d] g n := by
  induction d generalizing n with
  | zero => exact h n hn
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ g]
    exact congrArg₂ (· - ·) (ih (n+1) (by omega)) (ih n hn)

theorem sign_of_exact {G : Type} [Group G] {d : ℕ}
    (he : ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (G ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ)) :
    ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))) ∧
      ∃ L : ℕ, 0 < L ∧
        let F := (fwdDiff (1:ℕ))^[d] (fun n : ℕ => (dehn (R : Set (FreeGroup (Fin k))) (L*n):ℤ))
        (∃ N : ℕ, (∀ i j, N ≤ i → i ≤ j → F i ≤ F j) ∨
          (∀ i j, N ≤ i → i ≤ j → F j ≤ F i)) := by
  obtain ⟨k,R,hR,p,hp,he⟩ := he
  refine ⟨k,R,hR,1,by decide,?_⟩
  let f (n : ℕ) := (dehn (R : Set (FreeGroup (Fin k))) (1*n):ℤ)
  have hs (n : ℕ) (hn : 1 ≤ n) :
      (↑((fwdDiff 1)^[d] f n : ℤ):ℚ) = p.leadingCoeff * ↑(d.factorial) := by
    have hh : ∀ n : ℕ, 1 ≤ n → (f n:ℚ) = p.eval (n:ℚ) := by
      intro n h
      simpa [f] using he n h
    rw [← diff_cast, diff_local hh d n hn, diff_restrict d (fun x => p.eval x),
      ← hp,p.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]
  refine ⟨1,Or.inl (fun i j hi hij => ?_)⟩
  exact le_of_eq (Int.cast_injective (α := ℚ) ((hs i hi).trans (hs j (hi.trans hij)).symm))

end Filling

/-- Existence problem. For each realized degree above two, find just one
presentation, of any group, of that growth type, with eventually monotone
d-th differences at multiples of some positive integer. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d)) →
    ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d) ∧
      ∃ L : ℕ, 0 < L ∧
        let F := (fwdDiff (1:ℕ))^[d] (fun n : ℕ => (dehn (R : Set (FreeGroup (Fin k))) (L*n):ℤ))
        (∃ N : ℕ, (∀ i j, N ≤ i → i ≤ j → F i ≤ F j) ∨
          (∀ i j, N ≤ i → i ≤ j → F j ≤ F i))

/-- Descent problem. If H and H times G both have exact degree d
presentations, recover the one-sided difference condition for G, assuming
that G itself has growth type d. The condition allows a different choice
of generators, either sign, any positive spacing and finitely many exceptions. -/
def H2 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (d : ℕ), 2 ≤ d →
    (∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))) ∧
      Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d)) →
    (∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty (H ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ)) →
    (∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)),
      Nonempty ((H × G) ≃* PresentedGroup (T : Set (FreeGroup (Fin m)))) ∧
      ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ)) →
    ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Nonempty (G ≃* PresentedGroup (R : Set (FreeGroup (Fin k)))) ∧
      ∃ L : ℕ, 0 < L ∧
        let F := (fwdDiff (1:ℕ))^[d] (fun n : ℕ => (dehn (R : Set (FreeGroup (Fin k))) (L*n):ℤ))
        (∃ N : ℕ, (∀ i j, N ≤ i → i ≤ j → F i ≤ F j) ∨
          (∀ i j, N ≤ i → i ≤ j → F j ≤ F i))

lemma one_model (h₁ : H1) {d : ℕ} (hd : 2 ≤ d) (h : ∃ k : ℕ, ∃ R : Finset (FreeGroup (Fin k)),
      Equivalent (dehn (R : Set (FreeGroup (Fin k)))) (fun n => n^d)) :
    ∃ m : ℕ, ∃ T : Finset (FreeGroup (Fin m)), ∃ p : Polynomial ℚ, p.natDegree = d ∧
        ∀ n : ℕ, 1 ≤ n → (dehn (T : Set (FreeGroup (Fin m))) n : ℚ) = p.eval (n : ℚ) := by
  by_cases h₂ : d = 2
  · subst d
    exact Filling.quadratic_seed
  obtain ⟨k,R,hR,L,hL,hF⟩ := h₁ d (by omega) h
  obtain ⟨m,T,_,hp⟩ := Filling.from_differences
    (G := PresentedGroup (R : Set (FreeGroup (Fin k)))) hd R ⟨MulEquiv.refl _⟩ hR hL hF
  exact ⟨m,T,hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_223636.main := by
  intro h₁ h₂ G _ d hd he
  obtain ⟨k,S,hS,hg⟩ := he
  by_cases heq : d = 1
  · subst d
    exact Filling.degree_one S hS hg.1
  have hd' : 2 ≤ d := by omega
  obtain ⟨l,R,p,hp,hR⟩ := one_model h₁ hd' ⟨k,S,hg⟩
  obtain ⟨m,T,hT,L,_,hL,ht⟩ := Filling.absorb hd' R S p hp hR hS hg.1
  refine Filling.exact_of_sign hd' ⟨k,S,hS,hg⟩ ?_
  exact h₂ G (PresentedGroup (R : Set (FreeGroup (Fin l)))) d hd'
    ⟨k,S,hS,hg⟩ ⟨l,R,⟨MulEquiv.refl _⟩,p,hp,hR⟩
    ⟨m,T,hT,_,hL,ht⟩

end OMA.R_mo_223636_R1

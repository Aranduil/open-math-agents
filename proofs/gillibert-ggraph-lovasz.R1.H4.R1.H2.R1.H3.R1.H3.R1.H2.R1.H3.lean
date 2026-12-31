import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert


section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section
abbrev F := ZMod 2

abbrev Vectors (E : Type) := E → F
abbrev Code (E : Type) := Submodule F (Vectors E)

theorem twice (x : F) : x+x=0 := by
  rw [← two_mul,show (2 : F) = 0 by decide,zero_mul]

theorem casesF (x : F) : x=0 ∨ x=1 :=
  (show ∀ y : F, y=0 ∨ y=1 by decide) x

/- A parity map which is identically zero outside B needs at most
  |B|−1 checks, since their sum is zero. -/
theorem rank_of_checks {P E U : Type} [Fintype P] [Fintype E]
    [AddCommGroup U] [Module F U] [Finite U]
    (M : U →ₗ[F] Vectors P) (j : U →ₗ[F] Vectors E) (inj : Function.Injective j)
    (B : Finset P) (ne : B.Nonempty) (C : Code E)
    (sub : ∀ u, M u = 0 → j u ∈ C)
    (off : ∀ u v, v ∉ B → M u v = 0)
    (tot : ∀ u, ∑ v, M u v = 0) :
    finrank F U + 1 ≤ B.card + finrank F C := by
  obtain ⟨p,hp⟩ := ne
  let k : U →ₗ[F] (↥(B.erase p) → F) := LinearMap.pi fun v =>
    (LinearMap.proj (φ := fun _ : P => F) v.val).comp M
  have eq (u : U) (hu : k u = 0) : M u = 0 := by
    have away (x : P) (nx : x ≠ p) : M u x = 0 := by
      by_cases hx : x ∈ B
      · exact congrFun hu (⟨x,mem_erase.mpr ⟨nx,hx⟩⟩ : ↥(B.erase p))
      exact off u x hx
    funext x
    by_cases nx : x = p
    · subst x
      have h := sum_erase_add univ (M u) (mem_univ p)
      rw [sum_eq_zero (fun y hy => away y (mem_erase.mp hy).1),zero_add,tot] at h
      exact h
    exact away x nx
  have h : finrank F k.ker ≤ finrank F C := by
    let l := LinearMap.codRestrict C (j.comp k.ker.subtype)
      (fun z => sub z.val (eq _ z.property))
    exact LinearMap.finrank_le_finrank_of_injective (f:=l)
      (fun x y h => Subtype.ext (inj (congrArg Subtype.val h)))
  have l := Submodule.finrank_le k.range
  rw [finrank_pi,Fintype.card_coe,card_erase_of_mem hp] at l
  have := k.finrank_range_add_finrank_ker
  have := Finset.card_pos.mpr (show B.Nonempty from ⟨p,hp⟩)
  omega

variable {E : Type} [Fintype E]

/-- Binary assignments on a finite subfamily, extended by zeros. -/
def extend (B : Finset E) : (↥B → F) →ₗ[F] Vectors E where
  toFun x e := if h : e ∈ B then x ⟨e,h⟩ else 0
  map_add' x y := by funext e; by_cases h : e ∈ B <;> simp [h]
  map_smul' t x := by funext e; by_cases h : e ∈ B <;> simp [h]

omit [Fintype E] in
theorem extend_inj (B : Finset E) : Function.Injective (extend B) := by
  intro u v h
  funext e
  simpa [extend,e.property] using congrFun h e.val

omit [Fintype E] in
theorem extend_zero (B : Finset E) (x : ↥B → F) (e : E) (he : e ∉ B) :
    extend B x e = 0 := by simp [extend,he]

/-- Fixing one coordinate to zero costs at most one dimension. -/
theorem drop (C D : Code E) (e : E)
    (h : ∀ x, x ∈ C → x e = 0 → x ∈ D) :
    finrank F C ≤ finrank F D + 1 := by
  let k := (LinearMap.proj (φ := fun _ : E => F) e).comp C.subtype
  have a : finrank F k.ker ≤ finrank F D := by
    let l := LinearMap.codRestrict D (C.subtype.comp k.ker.subtype)
      (fun z => h z.val.val z.val.property z.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=l)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : D => z.val) h)))
  have b := Submodule.finrank_le k.range
  rw [finrank_self] at b
  have := k.finrank_range_add_finrank_ker
  omega



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

structure Mesh (I : P → E → Prop) : Prop where
  two : ∀ e, (univ.filter fun p => I p e).card = 2
  three : ∀ p, (univ.filter fun e => I p e).card = 3

variable (I : P → E → Prop)

def row (p : P) := univ.filter (I p)
def tips (e : E) := univ.filter (fun p => I p e)
def part (B : Finset E) (p : P) := B.filter (I p)
def points (B : Finset E) := univ.filter fun p => 0 < (part I B p).card
def branch (B : Finset E) := univ.filter fun p => (part I B p).card = 3

omit [Fintype P] in
@[simp] theorem mem_row (p : P) (e : E) : e ∈ row I p ↔ I p e := by simp [row]
omit [Fintype E] in
@[simp] theorem mem_tips (p : P) (e : E) : p ∈ tips I e ↔ I p e := by simp [tips]

def checks : Vectors E →ₗ[F] Vectors P where
  toFun x p := ∑ e ∈ row I p, x e
  map_add' x y := by funext p; simp [sum_add_distrib]
  map_smul' t x := by funext p; simp [mul_sum]

def code (B : Finset E) : Code E where
  carrier := {u | (∀ e ∉ B, u e = 0) ∧ checks I u = 0}
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨fun e he => by simp [hx e he,hy e he],by rw [map_add,ex,ey,add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl,map_zero _⟩
  smul_mem' := by
    rintro t x ⟨hx,ex⟩
    exact ⟨fun e he => by simp [hx e he],by rw [map_smul,ex,smul_zero]⟩

omit [Fintype P] in
theorem mem_code {B : Finset E} {u : Vectors E} :
    u ∈ code I B ↔ (∀ e ∉ B, u e = 0) ∧ checks I u = 0 := Iff.rfl

omit [Fintype P] in
theorem mono_code {B D : Finset E} (s : B ⊆ D) : code I B ≤ code I D := by
  intro u hu
  obtain ⟨a,b⟩ := (mem_code I).mp hu
  exact ⟨fun e he => a e (fun h => he (s h)),b⟩

omit [Fintype P] in
theorem local_checks (B : Finset E) {u : Vectors E} (h : ∀ e ∉ B, u e = 0) (p : P) :
    checks I u p = ∑ e ∈ part I B p, u e := by
  symm
  apply sum_subset (show part I B p ⊆ row I p from fun e he =>
    (mem_row I _ _).mpr (mem_filter.mp he).2)
  exact fun e he hn => h e fun a => hn (mem_filter.mpr ⟨a,(mem_row I _ _).mp he⟩)

theorem part_three (h : Mesh I) (B : Finset E) (p : P) : (part I B p).card ≤ 3 := by
  have t : part I B p ⊆ row I p := fun e he => (mem_row I _ _).mpr (mem_filter.mp he).2
  exact le_trans (card_le_card t) (h.three p).le

theorem all_checks (h : Mesh I) (u : Vectors E) : ∑ p, checks I u p = 0 := by
  change ∑ p, ∑ e ∈ row I p, u e = 0
  simp only [row,sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [← sum_filter,sum_const,h.two,two_smul,twice]

theorem balance (h : Mesh I) (B : Finset E) :
    ∑ p, (part I B p).card = B.card * 2 := by
  simp only [part,card_filter]
  rw [sum_comm]
  have z (e : E) : (∑ p, if I p e then 1 else 0 : ℕ) = 2 := by
    rw [← card_filter,h.two]
  simp [z]

theorem enough (h : Mesh I) (B : Finset E) (A : Finset P) (ne : A.Nonempty)
    (sub : points I B ⊆ A) :
    B.card + 1 ≤ A.card + finrank F (code I B) := by
  let f := (checks I).comp (extend B)
  have off : ∀ u v, v ∉ A → f u v = 0 := by
    intro u v hv
    have d : (part I B v).card = 0 := Nat.eq_zero_of_not_pos fun pos =>
      hv (sub (mem_filter.mpr ⟨mem_univ _,pos⟩))
    change checks I (extend B u) v = 0
    rw [local_checks I B (extend_zero B u),card_eq_zero.mp d,sum_empty]
  have t := rank_of_checks f (extend B) (extend_inj B) A ne (code I B)
    (fun u hu => ⟨extend_zero B u,hu⟩) off (fun u => all_checks I h _)
  rwa [finrank_pi,Fintype.card_coe] at t


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop)

def Live (B : Finset E) := ∀ e ∈ B, ∃ u ∈ code I B, u e ≠ 0

def label (B : Finset E) (e : E) : Dual F (code I B) :=
  (LinearMap.proj (φ := fun _ : E => F) e).comp (code I B).subtype

omit [Fintype P] in
theorem live_label {B : Finset E} (live : Live I B) {e : E} (he : e ∈ B) :
    label I B e ≠ 0 := by
  obtain ⟨u,hu,ne⟩ := live _ he
  intro h
  exact ne (LinearMap.congr_fun h (⟨u,hu⟩ : code I B))

omit [Fintype P] in
theorem erase_rank (B : Finset E) (e : E) :
    finrank F (code I B) ≤ finrank F (code I (B.erase e)) + 1 := by
  apply drop _ _ e
  intro x hx ex
  obtain ⟨a,b⟩ := (mem_code I).mp hx
  refine ⟨?_,b⟩
  intro f hf
  by_cases d : f = e
  · exact d.symm ▸ ex
  exact a f (fun m => hf (mem_erase.mpr ⟨d,m⟩))

omit [Fintype P] in
theorem thin (B : Finset E) (k : ℕ) (pos : 0 < k) (lb : k ≤ finrank F (code I B)) :
    ∃ D ⊆ B, D.Nonempty ∧ finrank F (code I D) = k ∧ Live I D := by
  let T := {D // D ⊆ B ∧ k ≤ finrank F (code I D)}
  have : Nonempty T := ⟨B,Subset.rfl,lb⟩
  obtain ⟨⟨D,s,b⟩,best⟩ := Finite.exists_min (fun x : T => x.val.card)
  have cut {e : E} (he : e ∈ D) : finrank F (code I (D.erase e)) < k := by
    by_contra! h
    exact (not_le_of_gt (card_erase_lt_of_mem he))
      (best ⟨D.erase e,(erase_subset e D).trans s,h⟩)
  have ne : D.Nonempty := by
    by_contra! h
    have z : code I D = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      change x = 0
      exact funext fun e => ((mem_code I).mp hx).1 e (by simp [h])
    have := Submodule.finrank_eq_zero.mpr z
    omega
  obtain ⟨f,hf⟩ := ne
  refine ⟨D,s,⟨f,hf⟩,?_,?_⟩
  · have := cut hf
    have := erase_rank I D f
    omega
  intro e he
  by_contra! h
  have sm : code I D ≤ code I (D.erase e) := by
    intro x hx
    obtain ⟨a,c⟩ := (mem_code I).mp hx
    refine ⟨?_,c⟩
    intro u hu
    by_cases d : u = e
    · subst u; exact h x hx
    exact a _ (fun m => hu (mem_erase.mpr ⟨d,m⟩))
  exact (not_le_of_gt (cut he)) (b.trans (Submodule.finrank_mono sm))

variable {I} {B : Finset E}

omit [Fintype P] in
theorem Live.no_leaf (live : Live I B) (p : P) : (part I B p).card ≠ 1 := by
  intro eq
  obtain ⟨e,he⟩ := card_eq_one.mp eq
  have m : e ∈ B := (mem_filter.mp (show e ∈ part I B p by rw [he];simp)).1
  obtain ⟨u,hu,ne⟩ := live _ m
  obtain ⟨a,b⟩ := (mem_code I).mp hu
  have j := local_checks I B a p
  rw [b,he,sum_singleton] at j
  exact ne j.symm

theorem Live.count (live : Live I B) (h : Mesh I) :
    B.card * 2 = 2 * (points I B).card + (branch I B).card := by
  rw [← balance I h]
  simp only [points,branch,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have := part_three I h B p
  have := live.no_leaf p
  split_ifs <;> omega

theorem points_nonempty (h : Mesh I) (ne : B.Nonempty) : (points I B).Nonempty := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (tips I e).card by rw [show (tips I e).card = 2 from h.two _];omega)
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,(mem_tips I _ _).mp hp⟩⟩⟩⟩

theorem Live.four (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) : (branch I B).card ≤ 4 := by
  have := live.count h
  have := enough I h B _ (points_nonempty h ne) Subset.rfl
  omega



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop) (B : Finset E)

def types := B.image (label I B)

omit [Fintype P] in
theorem type_mem (e : E) (he : e ∈ B) : label I B e ∈ types I B :=
  mem_image_of_mem _ he

/-- Assign an arbitrary bit to each distinct edge evaluation in the code. -/
def paint : (↥(types I B) → F) →ₗ[F] Vectors E where
  toFun x e := if h : e ∈ B then x ⟨label I B e,type_mem I B e h⟩ else 0
  map_add' x y := by funext e; by_cases h : e ∈ B <;> simp [h]
  map_smul' t x := by funext e; by_cases h : e ∈ B <;> simp [h]

omit [Fintype P] in
theorem paint_inj : Function.Injective (paint I B) := by
  intro u v eq
  funext t
  obtain ⟨t,ht⟩ := t
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  simpa [paint,he] using congrFun eq e

omit [Fintype P] in
theorem paint_zero (x : ↥(types I B) → F) (e : E) (he : e ∉ B) :
    paint I B x e = 0 := by simp [paint,he]

omit [Fintype P] in
theorem pair_label {p : P} {e f : E} (ne : e ≠ f) (pair : part I B p = {e,f}) :
    label I B e = label I B f := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,b⟩ := (mem_code I).mp x.property
  have t := local_checks I B a p
  rw [b,pair,sum_insert (by simpa using ne),sum_singleton,Pi.zero_apply] at t
  exact add_right_cancel (t.symm.trans (twice (x.val f)).symm)

variable {I B}

/-- On all vertices of degree two the edge evaluations agree. Hence
  the only constraints on the new bits occur at branch vertices. -/
theorem Live.away (live : Live I B) (h : Mesh I) (x : ↥(types I B) → F) (p : P)
    (hp : p ∉ branch I B) : checks I (paint I B x) p = 0 := by
  rw [local_checks I B (paint_zero I B x)]
  have l := part_three I h B p
  have j := live.no_leaf p
  have n : (part I B p).card ≠ 3 := fun e => hp (mem_filter.mpr ⟨mem_univ _,e⟩)
  rcases show (part I B p).card = 0 ∨ (part I B p).card = 2 by omega with small|pair
  · rw [card_eq_zero.mp small,sum_empty]
  obtain ⟨e,f,ne,eq⟩ := card_eq_two.mp pair
  have r := pair_label I B ne eq
  have he : e ∈ B := (mem_filter.mp (show e ∈ part I B p by rw [eq];simp)).1
  have hf : f ∈ B := (mem_filter.mp (show f ∈ part I B p by rw [eq];simp)).1
  have t : paint I B x e = paint I B x f := by
    simp only [paint,LinearMap.coe_mk,AddHom.coe_mk,dif_pos he,dif_pos hf]
    exact congrArg x (Subtype.ext r)
  rw [eq,sum_insert (by simpa using ne),sum_singleton,t,twice]

theorem Live.six (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) : (types I B).card ≤ 6 := by
  obtain ⟨A,ha,s,m⟩ : ∃ A : Finset P, A.Nonempty ∧ branch I B ⊆ A ∧ A.card ≤ 4 := by
    by_cases v : (branch I B).Nonempty
    · exact ⟨_,v,Subset.rfl,live.four h ne dim⟩
    obtain ⟨p,hp⟩ := points_nonempty h ne
    exact ⟨{p},singleton_nonempty _,by rw [not_nonempty_iff_eq_empty.mp v];simp,by simp⟩
  have eq := rank_of_checks ((checks I).comp (paint I B)) (paint I B) (paint_inj I B)
    A ha (code I B) (fun u hu => ⟨paint_zero I B u,hu⟩)
    (fun u v hv => live.away h u v fun w => hv (s w)) (fun u => all_checks I h _)
  rw [finrank_pi,Fintype.card_coe] at eq
  omega

theorem Live.absent (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) :
    ∃ a : Dual F (code I B), a ≠ 0 ∧ ∀ e ∈ B, a ≠ label I B e := by
  have : Finite (Dual F (code I B)) := Finite.of_injective
    (fun a : Dual F (code I B) => fun x => a x)
    (fun _ _ h => LinearMap.ext (congrFun h))
  let _ := Fintype.ofFinite (Dual F (code I B))
  have card : Fintype.card (Dual F (code I B)) = 8 := by
    rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq,dim,show Fintype.card F = 2 from ZMod.card _]
    decide
  have lt : (insert 0 (types I B)).card < (univ : Finset (Dual F (code I B))).card := by
    rw [card_univ,card]
    have := live.six h ne dim
    have := card_insert_le 0 (types I B)
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨a,fun e => ha (mem_insert.mpr (.inl e)),fun x hx d =>
    ha (mem_insert.mpr (.inr (d.symm ▸ type_mem I B x hx)))⟩


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

section
variable {U : Type} [AddCommGroup U] [Module F U] {a b : Dual F U}

theorem some_one (ha : a ≠ 0) : ∃ v, a v = 1 := by
  by_contra! h
  exact ha (LinearMap.ext (fun v => (casesF (a v)).resolve_right (h v)))

theorem some_shift (hb : b ≠ 0) (ne : a ≠ b) : ∃ v, a v = 0 ∧ b v = 1 := by
  obtain ⟨x,hx⟩ := some_one hb
  rcases casesF (a x) with h|h
  · exact ⟨_,h,hx⟩
  have q : ∃ u, a u ≠ b u := by
    by_contra! he
    exact ne (LinearMap.ext he)
  obtain ⟨y,hy⟩ := q
  rcases casesF (a y) with l|l
  · exact ⟨_,l,(casesF (b y)).resolve_left (fun g => hy (l.trans g.symm))⟩
  have m := (casesF (b y)).resolve_right (fun g => hy (l.trans g.symm))
  exact ⟨y+x,by rw [map_add,l,h,twice],by rw [map_add,m,hx,zero_add]⟩

theorem half (Q : Finset U) (t : U) (flip : a t = 1)
    (stable : ∀ u ∈ Q, u+t ∈ Q) :
    2 * (∑ u ∈ Q, if a u = 1 then 1 else 0 : ℕ) = Q.card := by
  let f := fun u => if a u = 1 then 1 else (0 : ℕ)
  have sw : ∑ u ∈ Q, f (u+t) = ∑ u ∈ Q, f u := by
    refine sum_bij' (fun u _ => u+t) (fun u _ => u+t) stable stable ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro u _
      have d : t+t=0 := by
        rw [← one_smul F t,← add_smul,twice,zero_smul]
      rw [add_assoc,d,add_zero]
  have val (u : U) : f u + f (u+t) = 1 := by
    rcases casesF (a u) with h|h <;> simp [f,map_add,h,flip,twice]
  change 2 * ∑ u ∈ Q, f u = _
  rw [two_mul]
  exact (congrArg (fun z => ∑ u ∈ Q, f u + z) sw.symm).trans (by
    simp only [← sum_add_distrib,val,sum_const,smul_eq_mul,mul_one])

end

/-- The lower bound on lengths is stated in terms of even edge sets. -/
def AtLeast (I : P → E → Prop) (g : ℕ) :=
  ∀ x : Vectors E, checks I x = 0 → x ≠ 0 →
    g ≤ (univ.filter fun e => x e = 1).card

variable {I : P → E → Prop} {B : Finset E} {g : ℕ}

omit [Fintype P] in
theorem AtLeast.weight (h : AtLeast I g) (x : code I B) (ne : x ≠ 0) :
    g ≤ ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ) := by
  obtain ⟨a,b⟩ := (mem_code I).mp x.property
  have w := h x.val b (fun d => ne (Subtype.ext d))
  apply w.trans
  rw [card_filter]
  exact (sum_subset (subset_univ B) (fun e _ he => by
    change (if x.val e = 1 then 1 else (0:ℕ)) = 0
    simp [a e he])).ge

omit [Fintype P] in
theorem Live.two_weight (live : Live I B) (h : AtLeast I g)
    (dim : finrank F (code I B) = 2) : 3*g ≤ B.card*2 := by
  have sz : Fintype.card (code I B) = 4 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,show Fintype.card F = 2 from ZMod.card _]; decide
  let f (x : code I B) := ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ)
  have lb : 3*g ≤ ∑ x, f x := by
    rw [← sum_erase_add _ _ (mem_univ (0 : code I B)),
      show f 0 = 0 by simp [f],add_zero]
    have w := sum_le_sum (s := univ.erase (0 : code I B)) (f := fun _ => g) (g := f)
      (fun x hx => h.weight x (mem_erase.mp hx).1)
    simpa [sum_const,card_erase_of_mem,sz] using w
  have eq (e : E) (he : e ∈ B) :
      ∑ x, (if label I B e x = 1 then 1 else (0 : ℕ)) = 2 := by
    obtain ⟨t,ht⟩ := some_one (live_label I live he)
    have w := half univ t ht (fun _ _ => mem_univ _)
    rw [card_univ,sz] at w
    omega
  apply lb.trans
  unfold f
  rw [sum_comm,sum_congr rfl eq,sum_const,smul_eq_mul]


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable {I : P → E → Prop} {B : Finset E} {g : ℕ}

/-- A rank three cycle support has at least twice as many edges as
  a shortest cycle. Average the four words outside the kernel of an
  omitted direction in its dual. -/
theorem Live.three_weight (live : Live I B) (h : AtLeast I g) (m : Mesh I)
    (ne : B.Nonempty) (dim : finrank F (code I B) = 3) : 2*g ≤ B.card := by
  obtain ⟨a,ha,miss⟩ := live.absent m ne dim
  let Q := univ.filter fun x => a x = 1
  have sz : Q.card = 4 := by
    obtain ⟨y,hy⟩ := some_one ha
    have d := half univ y hy (fun _ _ => mem_univ _)
    rw [← card_filter,card_univ,Module.card_eq_pow_finrank (K:=F),
      dim,show Fintype.card F = 2 from ZMod.card _] at d
    change (univ.filter fun x => a x = 1).card = 4
    omega
  have eq (e : E) (he : e ∈ B) :
      ∑ x ∈ Q, (if label I B e x = 1 then 1 else (0 : ℕ)) = 2 := by
    obtain ⟨t,ht,ht'⟩ := some_shift (live_label I live he) (miss e he)
    have w := half Q t ht' (by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,ht,add_zero,(mem_filter.mp hu).2]⟩)
    rw [sz] at w
    omega
  have l := sum_le_sum (s:=Q) (f:=fun _ => g)
    (g:=fun x => ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ)) (by
      intro x hx
      apply h.weight
      have := (mem_filter.mp hx).2
      rintro rfl
      simp at this)
  rw [sum_const,smul_eq_mul,sz,sum_comm,sum_congr rfl eq,sum_const,smul_eq_mul] at l
  omega

omit [Fintype P] in
theorem AtLeast.some_weight (h : AtLeast I g) (d : 0 < finrank F (code I B)) :
    g ≤ B.card := by
  have ne : code I B ≠ ⊥ := fun s => (ne_of_gt d) (Submodule.finrank_eq_zero.mpr s)
  have ex : ∃ x : code I B, x ≠ 0 := by
    by_contra! h
    apply ne
    apply le_bot_iff.mp
    intro x hx
    exact congrArg (fun y : code I B => y.val) (h ⟨x,hx⟩)
  obtain ⟨x,hx⟩ := ex
  have := h.weight x hx
  rw [← card_filter] at this
  exact this.trans (card_filter_le _ _)

omit [Fintype P] in
theorem AtLeast.two (h : AtLeast I g) (d : 2 ≤ finrank F (code I B)) :
    3*g ≤ B.card*2 := by
  obtain ⟨D,s,_,dim,live⟩ := thin I B 2 (by decide) d
  exact (live.two_weight h dim).trans (Nat.mul_le_mul_right _ (card_le_card s))

theorem AtLeast.three (h : AtLeast I g) (m : Mesh I) (d : 3 ≤ finrank F (code I B))
    {A : Finset P} (ne : A.Nonempty) (sub : points I B ⊆ A) : 2*g ≤ A.card + 2 := by
  obtain ⟨D,s,dne,dim,live⟩ := thin I B 3 (by decide) d
  have t : points I D ⊆ points I B := by
    intro p hp
    obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp hp).2
    obtain ⟨ed,ep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨s ed,ep⟩⟩⟩
  have := enough I m D A ne (t.trans sub)
  have := live.three_weight h m dne dim
  omega

/-- A side large enough to qualify for the restricted cut problem,
  but with a putative cut of size less than g, is too large to split
  into two nonqualifying pieces. -/
theorem AtLeast.large (h : AtLeast I g) (m : Mesh I) (g3 : 3 ≤ g)
    {A : Finset P} (lb : g ≤ A.card + 2) (sub : points I B ⊆ A)
    (small : 3 * A.card < 2 * B.card + g) :
    g ≤ A.card ∧ 2*g ≤ A.card + 5 := by
  have ne := card_pos.mp (show 0 < A.card by omega)
  have l := enough I m B A ne sub
  by_cases r : 3 ≤ finrank F (code I B)
  · have := h.three m r ne sub
    omega
  by_cases t : 2 ≤ finrank F (code I B)
  · have := h.two t
    omega
  have := h.some_weight (B:=B) (by omega)
  omega


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop)

def cuts (A : Finset P) := univ.filter fun e => (∃ p ∈ A, I p e) ∧ (∃ p ∉ A, I p e)
def cost (A : Finset P) := (cuts I A).card
def inside (A : Finset P) := univ.filter fun e => ∀ p, I p e → p ∈ A

theorem crossing {A : Finset P} {e : E} : e ∈ cuts I A ↔
    (∃ p ∈ A, I p e) ∧ (∃ p ∉ A, I p e) := by simp [cuts]

theorem mem_inside {A : Finset P} {e : E} : e ∈ inside I A ↔ ∀ p, I p e → p ∈ A := by
  simp [inside]

theorem points_in (A : Finset P) : points I (inside I A) ⊆ A := by
  intro p hp
  obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp hp).2
  obtain ⟨m,n⟩ := mem_filter.mp he
  exact (mem_inside I).mp m p n

theorem edge_cut (h : Mesh I) (e : E) : ∃ p q : P, p ≠ q ∧
    (∀ x, I x e ↔ x = p ∨ x = q) ∧
    (∀ A : Finset P, e ∈ inside I A ↔ p ∈ A ∧ q ∈ A) ∧
    (∀ A : Finset P, e ∈ cuts I A ↔ (p ∈ A ∧ q ∉ A) ∨ (q ∈ A ∧ p ∉ A)) := by
  obtain ⟨p,q,d,eq⟩ := card_eq_two.mp (show (tips I e).card = 2 from h.two _)
  have f (x : P) : I x e ↔ x = p ∨ x = q := by rw [← mem_tips I x e,eq];simp
  refine ⟨p,q,d,f,?_,?_⟩
  · intro A
    rw [mem_inside]
    constructor
    · exact fun g => ⟨g _ ((f p).mpr (.inl rfl)),g _ ((f q).mpr (.inr rfl))⟩
    · intro a x hx
      rcases (f x).mp hx with rfl|rfl
      · exact a.1
      · exact a.2
  intro A
  rw [crossing]
  simp only [f,and_or_left,exists_or,exists_eq_right]
  tauto

theorem metric (h : Mesh I) (A : Finset P) :
    3 * A.card = 2 * (inside I A).card + cost I A := by
  have t : 3 * A.card = ∑ p ∈ A, (row I p).card := by
    have d (p : P) : (row I p).card = 3 := h.three p
    simp [d,Nat.mul_comm]
  rw [t]
  have z (D : Finset E) : D.card = ∑ e, if e ∈ D then 1 else (0 : ℕ) := by
    rw [← card_filter]; simp
  simp only [row,card_filter]
  rw [sum_comm,z (inside _ _),cost,z (cuts _ _),mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  obtain ⟨p,q,pq,f,u,v⟩ := edge_cut I h e
  have eq : ∑ x ∈ A, (if I x e then 1 else (0 : ℕ)) =
      (if p ∈ A then 1 else 0) + (if q ∈ A then 1 else 0) := by
    have g (x : P) : (if I x e then 1 else (0 : ℕ)) =
        (if p = x then 1 else 0) + (if q = x then 1 else 0) := by
      by_cases a : x = p
      · subst x; simp [f,pq.symm]
      by_cases b : x = q
      · subst x; simp [f,pq]
      simp [f,a,b,Ne.symm a,Ne.symm b]
    simp [g,sum_add_distrib]
  simp only [eq,u,v]
  by_cases a : p ∈ A <;> by_cases b : q ∈ A <;> simp [a,b]

theorem symmetric (A : Finset P) : cost I Aᶜ = cost I A := by
  have eq : cuts I Aᶜ = cuts I A := by ext e;simp [crossing,and_comm]
  rw [cost,eq,cost]

theorem convex (h : Mesh I) (A B : Finset P) :
    cost I (A ∩ B) + cost I (A ∪ B) ≤ cost I A + cost I B := by
  have z (D : Finset P) : cost I D = ∑ e, if e ∈ cuts I D then 1 else (0 : ℕ) := by
    rw [← card_filter]; simp [cost]
  rw [z,z,z,z,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  obtain ⟨p,q,_,_,_,v⟩ := edge_cut I h e
  simp only [v,mem_inter,mem_union]
  by_cases a : p ∈ A <;> by_cases b : q ∈ A <;> by_cases c : p ∈ B <;>
    by_cases d : q ∈ B <;> simp [a,b,c,d]

theorem split_cost (h : Mesh I) (A B : Finset P) :
    cost I (A \ B) + cost I (B \ A) ≤ cost I A + cost I B := by
  have t := convex I h A Bᶜ
  rw [symmetric] at t
  have x : A ∩ Bᶜ = A \ B := by ext p;simp
  have y : A ∪ Bᶜ = (B \ A)ᶜ := by ext p;simp;tauto
  rw [x,y,symmetric] at t
  exact t



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

def Eligible (g : ℕ) (A : Finset P) := g ≤ A.card + 2 ∧ g ≤ Aᶜ.card + 2

structure Atom (I : P → E → Prop) (g : ℕ) (A : Finset P) : Prop where
  bound : Eligible g A
  few : cost I A < g
  best : ∀ B, Eligible g B → cost I A ≤ cost I B
  min : ∀ B, Eligible g B → cost I B ≤ cost I A → A.card ≤ B.card

variable {I : P → E → Prop} {A B : Finset P} {g : ℕ}

theorem atom_of_bad (q : Eligible g A) (s : cost I A < g) :
    ∃ B, Atom I g B := by
  let T := {Z : Finset P // Eligible g Z}
  have : Nonempty T := ⟨A,q⟩
  obtain ⟨⟨U,hu⟩,lo⟩ := Finite.exists_min (fun Z : T => cost I Z.val)
  let W := {Z : Finset P // Eligible g Z ∧ cost I Z ≤ cost I U}
  have : Nonempty W := ⟨U,hu,le_rfl⟩
  obtain ⟨⟨V,hv,b⟩,m⟩ := Finite.exists_min (fun Z : W => Z.val.card)
  refine ⟨V,hv,lt_of_le_of_lt (b.trans (lo ⟨A,q⟩)) s,?_,?_⟩
  · exact fun C hc => b.trans (lo ⟨C,hc⟩)
  · exact fun C hc r => m ⟨C,hc,r.trans b⟩

theorem Atom.half (a : Atom I g A) : A.card ≤ Aᶜ.card := by
  have q : Eligible g Aᶜ := ⟨a.bound.2,by rw [compl_compl];exact a.bound.1⟩
  exact a.min _ q (symmetric I A).le

theorem Atom.large (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g) :
    g ≤ A.card ∧ 2*g ≤ A.card + 5 := by
  apply h.large m g3 a.bound.1 (points_in I A)
  rw [metric I m]
  exact Nat.add_lt_add_left a.few _

theorem Atom.inter (a : Atom I g A) (m : Mesh I)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (big : g ≤ (A ∩ B).card + 2) : A = B := by
  have l := a.half
  have d := card_union_add_card_inter A B
  have r := card_le_univ (A ∪ B)
  have x := card_le_card (inter_subset_left : A ∩ B ⊆ A)
  rw [card_compl] at l
  have ai : Eligible g (A ∩ B) := ⟨big,by rw [card_compl];omega⟩
  have au : Eligible g (A ∪ B) := ⟨by omega,by rw [card_compl];omega⟩
  have li := a.best _ au
  have c := convex I m A B
  have j := a.min _ ai (by omega)
  have f : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left j
  exact eq_of_subset_of_card_le (f ▸ (inter_subset_right : A ∩ B ⊆ B)) card.ge

theorem Atom.diff (a : Atom I g A) (m : Mesh I)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (meet : (A ∩ B).Nonempty) : (A \ B).card + 2 < g := by
  by_contra! big
  have l := a.half
  have d : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter _ _
  have f : (B \ A).card + (A ∩ B).card = B.card := by
    rw [inter_comm,card_sdiff_add_card_inter]
  have lt := card_pos.mpr meet
  rw [card_compl] at l
  have ai : Eligible g (A \ B) := ⟨big,by rw [card_compl];omega⟩
  have au : Eligible g (B \ A) := ⟨by omega,by rw [card_compl];omega⟩
  have li := a.best _ au
  have c := split_cost I m A B
  have j := a.min _ ai (by omega)
  omega

theorem Atom.same (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (meet : (A ∩ B).Nonempty) : A = B := by
  have := a.diff m card eq meet
  have := (a.large m h g3).2
  have d : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter _ _
  exact a.inter m card eq (by omega)


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

def Conn (I : P → E → Prop) := ∀ A : Finset P, A.Nonempty → Aᶜ.Nonempty → 0 < cost I A
def Homogeneous (I : P → E → Prop) := ∀ p q : P, ∃ (f : P ≃ P) (u : E ≃ E),
  f p = q ∧ ∀ x e, I (f x) (u e) ↔ I x e

variable {I : P → E → Prop} {A : Finset P} {g : ℕ}

theorem perm_cuts (A : Finset P) (f : P ≃ P) (u : E ≃ E)
    (h : ∀ x e, I (f x) (u e) ↔ I x e) :
    (cuts I A).map u.toEmbedding = cuts I (A.map f.toEmbedding) := by
  ext e
  obtain ⟨e,rfl⟩ := u.surjective e
  change u.toEmbedding e ∈ _ ↔ _
  rw [mem_map',crossing,crossing]
  have sub (x : P) : f x ∈ A.map f.toEmbedding ↔ x ∈ A := mem_map' _
  constructor
  · rintro ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩
    exact ⟨⟨_,(sub x).mpr hx,(h x e).mpr a⟩,⟨_,fun w => hy ((sub y).mp w),(h y e).mpr b⟩⟩
  rintro ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  exact ⟨⟨x,(sub x).mp hx,(h x e).mp a⟩,⟨y,fun w => hy ((sub y).mpr w),(h y e).mp b⟩⟩

theorem Atom.every (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (vt : Homogeneous I) (conn : Conn I) :
    ∀ q ∈ A, ∃ e ∈ cuts I A, I q e := by
  have b := a.bound
  have ne : A.Nonempty := card_pos.mp (by have := b.1;omega)
  have no : Aᶜ.Nonempty := card_pos.mp (by have := b.2;omega)
  obtain ⟨e,he⟩ := card_pos.mp (conn A ne no)
  obtain ⟨p,hp,t⟩ := ((crossing I).mp he).1
  intro q hq
  obtain ⟨f,u,eq,r⟩ := vt p q
  have key := perm_cuts A f u r
  have w : A = A.map f.toEmbedding := by
    refine a.same m h g3 (card_map _).symm ?_ ⟨q,mem_inter.mpr ⟨hq,?_⟩⟩
    · rw [cost,cost,← key,card_map]
    · rw [← eq]
      exact mem_map_of_mem _ hp
  refine ⟨u e,?_,by rw [← eq];exact (r p e).mpr t⟩
  have k := perm_cuts A f u r
  rw [← w] at k
  rw [← k]
  exact mem_map_of_mem _ he

theorem one_end (m : Mesh I) {e : E} (he : e ∈ cuts I A)
    {p q : P} (hp : p ∈ A) (hq : q ∈ A) (i : I p e) (j : I q e) : p = q := by
  obtain ⟨x,y,d,t,_,s⟩ := edge_cut I m e
  rcases (s A).mp he with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases (t p).mp i with rfl|rfl <;> rcases (t q).mp j with rfl|rfl <;>
    first | rfl | contradiction

/-- Each cut in a cubic vertex-transitive graph with at least g−2 vertices
  on either side costs at least g edges when g is a lower bound on girth. -/
theorem size (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (vt : Homogeneous I) (conn : Conn I) (q : Eligible g A) :
    g ≤ cost I A := by
  by_contra! less
  obtain ⟨B,b⟩ := atom_of_bad q less
  choose f hf step using b.every m h g3 vt conn
  let k := fun x : B => (⟨f x x.property,hf x x.property⟩ : ↥(cuts I B))
  have ki : Function.Injective k := by
    intro x y eq
    have d : f x x.property = f y y.property := congrArg Subtype.val eq
    apply Subtype.ext
    apply one_end m (hf x x.property) x.property y.property (step x x.property)
    rw [d]
    exact step _ _
  have le : B.card ≤ (cuts I B).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective k ki
  exact (not_le_of_gt b.few) ((b.large m h g3).1.trans le)


end
end Gillibert.Clique.Girth
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
/- A parity exchange on a square factor.  A perfect matching between
the squares can be joined to a choice of one pairing inside each square
so as to give connected support. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {A : Type}

structure Swap (f : A → A) : Prop where
  inv : Function.Involutive f
  ne : ∀ x, f x ≠ x

def Locks (a b : A → A) (s : A → Bool) : Prop := ∀ x, s (a x) = s x ∧ s (b x) = s x
def choosePair (a b : A → A) (s : A → Bool) (x : A) := if s x then a x else b x

variable {a b c : A → A}

theorem swap_of_locks (ha : Swap a) (hb : Swap b) {s : A → Bool} (hs : Locks a b s) :
    Swap (choosePair a b s) := by
  constructor
  · intro x
    cases t : s x <;> simp [choosePair,t,(hs x).1,(hs x).2,hb.inv x,ha.inv x]
  · intro x
    unfold choosePair
    split
    · exact ha.ne x
    · exact hb.ne x

def square (a b : A → A) (x : A) : Finset A := {x,a x,b x,a (b x)}

theorem square_closed (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    (x z : A) : (a z ∈ square a b x ↔ z ∈ square a b x) ∧
                  (b z ∈ square a b x ↔ z ∈ square a b x) := by
  have h : ∀ w ∈ square a b x, a w ∈ square a b x ∧ b w ∈ square a b x := by
    intro w hw
    simp only [square,mem_insert,mem_singleton] at hw ⊢
    rcases hw with rfl|rfl|rfl|rfl <;>
      simp [ha.inv _,hb.inv _,← comm _]
  constructor
  · exact ⟨fun hz => ha.inv z ▸ (h _ hz).1,fun hz => (h _ hz).1⟩
  · exact ⟨fun hz => hb.inv z ▸ (h _ hz).2,fun hz => (h _ hz).2⟩

def toggle (a b : A → A) (s : A → Bool) (x z : A) : Bool :=
  if z ∈ square a b x then !(s z) else s z

theorem locks_toggle (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    {s : A → Bool} (hs : Locks a b s) (x : A) : Locks a b (toggle a b s x) := by
  intro z
  simp [toggle,(square_closed ha hb comm x z).1,(square_closed ha hb comm x z).2,
    (hs z).1,(hs z).2]

theorem square_distinct (ha : Swap a) (hb : Swap b) (diff : ∀ x, a x ≠ b x) (x : A) :
    x ≠ a x ∧ x ≠ b x ∧ x ≠ a (b x) ∧ a x ≠ b x ∧ a x ≠ a (b x) ∧ b x ≠ a (b x) := by
  refine ⟨(ha.ne _).symm,(hb.ne _).symm,?_,diff x,?_,(ha.ne _).symm⟩
  · intro h
    exact diff x ((congrArg a h).trans (ha.inv _))
  · exact fun h => hb.ne x (ha.inv.injective h).symm

variable [Fintype A]

theorem sum_swap (hc : Swap c) {g : A → Bit} (h : ∀ x, g (c x) = g x) :
    ∑ x, g x = 0 := by
  exact sum_ninvolution c (fun x => by rw [h]; exact bit_add _)
    (fun x _ => hc.ne x) (fun _ => mem_univ _) hc.inv

theorem square_sum (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    (g : A → Bit) (gc : ∀ z, g (c z) = g z)
    (gm : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z) :
    g x + (g (a x) + (g (b x) + g (a (b x)))) = 0 := by
  let Q := square a b x
  let g' := fun z => if z ∈ Q then 0 else g z
  have hpair : ∀ z, g' (choosePair a b s z) = g' z := by
    intro z
    have iff : choosePair a b s z ∈ Q ↔ z ∈ Q := by
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1
      · exact (square_closed ha hb comm x z).2
    by_cases hz : z ∈ Q
    · simp [g',hz,iff]
    · simp [g',hz,iff,gm z hz]
  have hsum : ∑ z ∈ Q, g z = 0 := by
    calc
      _ = ∑ z ∈ Q, (g z + g' z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g',hz]
      _ = ∑ z, (g z + g' z) := by
        apply Finset.sum_subset (subset_univ _)
        intro z _ hz
        simpa [g',hz] using bit_add (g z)
      _ = 0 := by rw [sum_add_distrib,sum_swap hc gc,sum_swap (swap_of_locks ha hb hs) hpair,zero_add]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := square_distinct ha hb diff x
  simpa [Q,square,h1,h2,h3,h4,h5,h6] using hsum

def Obs (c m : A → A) : Finset (A → Bit) :=
  univ.filter (fun f => (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z)

@[simp] theorem mem_obs {m : A → A} {f : A → Bit} :
    f ∈ Obs c m ↔ (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z := by
  simp [Obs]

theorem obs_decrease (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    {f : A → Bit} (hf : f ∈ Obs c (choosePair a b s)) (ne : f (a x) ≠ f (b x)) :
    Obs c (choosePair a b (toggle a b s x)) ⊂ Obs c (choosePair a b s) := by
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  let t := toggle a b s x
  have tx : t x = !(s x) := by simp [t,toggle,square]
  constructor
  · intro g hg
    obtain ⟨gc,gm⟩ := mem_obs.mp hg
    have hout : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z := by
      intro z hz
      simpa [choosePair,toggle,hz] using gm z
    let w := fun z => if f z = f x then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,fc,gc]
    have wm : ∀ z, z ∉ square a b x → w (choosePair a b s z) = w z := by
      intro z hz
      simp [w,fm,hout z hz]
    have eq := square_sum ha hb hc comm diff hs x w wc wm
    have wx := fm x
    have wa := fm (a x)
    have wb := fm (b x)
    have gx := gm x
    have ga := gm (a x)
    have gb := gm (b x)
    have ht := locks_toggle ha hb comm hs x
    change g (choosePair a b t x) = _ at gx
    change g (choosePair a b t (a x)) = _ at ga
    change g (choosePair a b t (b x)) = _ at gb
    have ht' : Locks a b t := ht
    have all : g (a x) = g x ∧ g (b x) = g x ∧ g (a (b x)) = g x := by
      cases h : s x
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_false, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (a x) ≠ f x := wx ▸ ne
        simp only [w,wa,wx,hn,if_false,if_true,zero_add,add_zero] at eq
        have he : g (b x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨gx,he,gb.trans he⟩
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_true, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (b x) ≠ f x := wx ▸ ne.symm
        simp only [w,wb,wx,hn,if_false,if_true,add_zero] at eq
        have he : g (a x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨he,gx,ga.trans he⟩
    have const : ∀ z ∈ square a b x, g z = g x := by
      intro z hz
      simp only [square,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> rw [h]
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine mem_obs.mpr ⟨gc,?_⟩
    intro z
    by_cases hz : z ∈ square a b x
    · apply Eq.trans _ (const z hz).symm
      apply const
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1.mpr hz
      · exact (square_closed ha hb comm x z).2.mpr hz
    · exact hout z hz
  · intro hin
    have ht := (mem_obs.mp (hin hf)).2 x
    change f (choosePair a b t x) = _ at ht
    have hx := fm x
    cases e : s x <;> simp [choosePair,tx,e] at ht hx <;> exact ne (by rw [ht,hx])

theorem square_linked (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    (joint : ∀ f : A → Bit, (∀ z, f (c z) = f z) → (∀ z, f (a z) = f z) →
      (∀ z, f (b z) = f z) → ∀ x y, f x = f y) :
    ∃ s : A → Bool, Locks a b s ∧ ∀ f ∈ Obs c (choosePair a b s), ∀ x y, f x = f y := by
  let T := {s : A → Bool // Locks a b s}
  have : Nonempty T := ⟨⟨fun _ => true,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_min (fun s : T => (Obs c (choosePair a b s.val)).card)
  refine ⟨s.val,s.property,?_⟩
  intro f hf
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  have same : ∀ x, f (a x) = f (b x) := by
    intro x
    by_contra hn
    have lt := card_lt_card (obs_decrease ha hb hc comm diff s.property x hf hn)
    exact lt.not_ge (hs ⟨_,locks_toggle ha hb comm s.property x⟩)
  apply joint f fc
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z

end
end Gillibert.Clique
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A]

def Pairs (J : E → A → Prop) : Prop :=
  ∀ e x, J e x → ∃ y, y ≠ x ∧ ∀ z, J e z ↔ z = x ∨ z = y

def EvenAt (J : E → A → Prop) : Prop :=
  ∀ x, ∑ e, (if J e x then (1 : Bit) else 0) = 0

def LinksAll (J : E → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ e x y, J e x → J e y → f x = f y) → ∀ x y, f x = f y

lemma two_sum {I : Type} [Fintype I] (p : I → Prop) (x y : I) (h : y ≠ x)
    (hp : ∀ i, p i ↔ i = x ∨ i = y) (f : I → Bit) :
    ∑ i, (if p i then f i else 0) = f x + f y := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset I), (if p i then f i else 0) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hi
      have h' : ¬ p i := fun e => hi (by simpa using (hp i).mp e)
      exact if_neg h'
    _ = _ := by simp [hp,h.symm]

theorem path_of_even [Nonempty E] [DecidableEq E] (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  have pick : ∀ e, ∃ x y, H e x ∧ H e y ∧
      (∀ f : A → Bit, (∑ z, if J e z then f z else 0) = f x + f y) ∧
      ∀ z, J e z → z = x ∨ z = y := by
    intro e
    by_cases h : ∃ z, J e z
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hne,hxy⟩ := pair e x hx
      exact ⟨x,y,hj e x hx,hj e y ((hxy _).mpr (.inr rfl)),two_sum _ x y hne hxy,
        fun z => (hxy z).mp⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hn e
      exact ⟨x,x,hx,hx,fun f => by simp [h,bit_add],fun z hz => (h z hz).elim⟩
  choose l r he using pick
  have hl : Linked l r := by
    intro f hf
    apply linked f
    intro e x y hx hy
    rcases (he e).2.2.2 x hx with rfl|rfl <;>
      rcases (he e).2.2.2 y hy with rfl|rfl <;> simp [hf]
  have hr : Balanced l r := by
    intro f
    calc
      _ = ∑ e, ∑ z, if J e z then f z else 0 := by
        exact Finset.sum_congr rfl fun e _ => ((he e).2.2.1 f).symm
      _ = 0 := by
        rw [sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2.1
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem point_step (s : S) (x : G) : point s x = point s (s * x) := by
  rw [pt_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem point_pair [Finite G] (s : S) (hs : orderOf (s : G) = 2)
    (x z : G) (hz : point s x = point s z) : z = x ∨ z = s * x := by
  have hh := (pt_eq s x z).mp hz
  obtain ⟨i,hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [← pow_mod_orderOf,hs] at hi
  have aux : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have he := (congrArg (· * x) hi).symm
  rw [inv_mul_cancel_right] at he
  rcases aux with h|h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

def byTag (s : S) (x : G) := (s : G) * x

theorem swap_tag (s : S) (hs : orderOf (s : G) = 2) : Swap (byTag s) := by
  constructor
  · intro x
    have hh := pow_orderOf_eq_one (s : G)
    rw [hs,pow_two] at hh
    simp [byTag,← mul_assoc,hh]
  · intro x he
    have h : (s : G) = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    have h' := orderOf_eq_one_iff.mpr h
    omega

variable [Finite G]

theorem tags_observe (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2)
    (same : ∀ x, a (byTag (a x) x) = a x)
    (x : G) :
    ∃ y, y ≠ x ∧ ∀ z, (point (a x) x = point (a z) z ∨ point (a x) x = point (b z) z) ↔
      z = x ∨ z = y := by
  refine ⟨byTag (a x) x,(swap_tag _ (ha x)).ne x,?_⟩
  intro z
  constructor
  · rintro (h|h)
    · have he : a x = a z := congrArg Sigma.fst h
      rw [← he] at h
      exact point_pair _ (ha x) x z h
    · have he : a x = b z := congrArg Sigma.fst h
      rw [← he] at h
      rcases point_pair _ (ha x) x z h with rfl|rfl
      · exact (ne _ he.symm).elim
      · exact (ne _ (he.symm.trans (same x).symm)).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · left
      rw [same]
      exact point_step _ _

/-- Two pointwise distinct labels per point yield a tour if both choices
give involutions on points and their joint orbit is all of G. -/
theorem path_of_pairings (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2) (hb : ∀ x, orderOf (b x : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (joint : ∀ f : G → Bit, (∀ x, f (byTag (a x) x) = f x) →
      (∀ x, f (byTag (b x) x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  refine path_of_even hit J pt_covers ?_ ?_ ?_ ?_ _ hit_adj
  · intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  · intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne ha sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) hb sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  · intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  · intro f hf
    apply joint f
    · intro x
      apply hf (point (a x) x) _ x _ (.inl rfl)
      exact .inl (by rw [sa]; exact point_step _ _)
    · intro x
      apply hf (point (b x) x) _ x _ (.inr rfl)
      exact .inr (by rw [sb]; exact point_step _ _)

theorem path_of_square_system (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : orderOf (a : G) = 2) (hb : orderOf (b : G) = 2) (hc : orderOf (c : G) = 2)
    (comm : Commute (a : G) (b : G))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have com : Function.Commute (byTag a) (byTag b) := by
    intro x
    simp only [byTag,← mul_assoc,comm.eq]
  have diff : ∀ x, byTag a x ≠ byTag b x := fun _ h => ab (Subtype.ext (mul_right_cancel h))
  obtain ⟨s,hs,obs⟩ := square_linked (swap_tag a ha) (swap_tag b hb) (swap_tag c hc)
    com diff joint
  let m := fun x => if s x then a else b
  refine path_of_pairings (fun _ => c) m ?_ (fun _ => hc) ?_ (fun _ => rfl) ?_ ?_
  · intro x
    unfold m
    split <;> assumption
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]
  · intro f fc fm
    apply obs f
    refine mem_obs.mpr ⟨fc,?_⟩
    intro x
    cases t : s x <;> simpa [choosePair,m,t] using fm x

omit [Finite G] in
theorem coloring_constant (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (f : G → Bit) (keep : ∀ s : S, ∀ x, f (byTag s x) = f x) :
    ∀ x y, f x = f y := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc,ha _,hb _]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹*x)).symm }
  have eq := generated_by hs hc K (fun a ha => keep ⟨a,ha⟩)
  intro x y
  have h : x*y⁻¹ ∈ K := eq.ge (Subgroup.mem_top _)
  simpa using h y

/-- Three distinct involutions with a commuting pair. -/
theorem square_tags (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (orders : ∀ s : S, orderOf (s : G) = 2)
    (comm : Commute (a : G) (b : G)) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_square_system a b c ab ac bc (orders a) (orders b) (orders c) comm
  intro f fc fa fb
  apply coloring_constant (S := S) ⟨(a : G),a.property⟩ hc f
  intro s
  rcases all s with h|h|h <;> rw [h] <;> assumption


end
end Gillibert.Clique
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

open OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G}

def incident (x : G) (v : Vertex G S) := hit v x

variable [Fintype G] [Fintype (Vertex G S)]

theorem tagMesh (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2) :
    Mesh (incident (S:=S)) := by
  constructor
  · intro v
    obtain ⟨x,hx⟩ := pt_covers v
    let s := v.1
    have d : x ≠ byTag s x := Ne.symm ((swap_tag s (ord s)).ne x)
    refine card_eq_two.mpr ⟨x,byTag s x,d,?_⟩
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hy
      exact point_pair s (ord s) x y (hx.trans (Eq.symm hy))
    rintro (rfl|rfl)
    · exact hx
    · exact (point_step s x).symm.trans hx
  intro x
  let _ := Fintype.ofFinite S
  have eq : univ.filter (incident x (S:=S)) = univ.image (fun s : S => point s x) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun h => ⟨v.1,h⟩
    rintro ⟨s,rfl⟩
    exact rfl
  have inj : Function.Injective (fun s : S => point s x) := fun _ _ e => congrArg Sigma.fst e
  rw [eq,card_image_of_injective _ inj,card_univ,← Nat.card_eq_fintype_card,three]

omit [Fintype G] in
theorem tagHomogeneous : Homogeneous (incident (S:=S)) := by
  intro p q
  let g := p⁻¹*q
  let f := Equiv.mulRight g
  let s := Equiv.ofBijective (translate g : Vertex G S → Vertex G S)
    (Finite.injective_iff_bijective.mp (translate_injective g))
  refine ⟨f,s,by change p*(p⁻¹*q) = _;simp,?_⟩
  intro x v
  constructor
  · intro e
    have t : point v.1 (x*g) = point v.1 ((pt_covers v).choose*g) := e
    have u := point_translate g⁻¹ t
    rw [mul_inv_cancel_right,mul_inv_cancel_right] at u
    exact u.trans (pt_covers v).choose_spec
  exact fun h => translate_hit g h

theorem tagConn (three : Nat.card S = 3) (hc : (gGraph G S).Connected) :
    Conn (incident (S:=S)) := by
  have hs : S.Nonempty := by
    by_contra! h
    simp [h] at three
  intro A ne full
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := full
  by_contra! low
  have no (e : Vertex G S) : e ∉ cuts incident A := fun he =>
    (not_lt_of_ge low) (card_pos.mpr ⟨e,he⟩)
  let f := fun z => if z ∈ A then (1:Bit) else 0
  have all := coloring_constant hs hc f (by
    intro s z
    have a : incident z (point s z) := rfl
    have b : incident (byTag s z) (point s z) := (point_step s z).symm
    by_cases hz : z ∈ A <;> by_cases hw : byTag s z ∈ A
    · simp [f,hz,hw]
    · exact (no _ ((crossing _).mpr ⟨⟨z,hz,a⟩,⟨_,hw,b⟩⟩)).elim
    · exact (no _ ((crossing _).mpr ⟨⟨_,hw,b⟩,⟨z,hz,a⟩⟩)).elim
    · simp [f,hz,hw])
  have := all x y
  simp [f,hx,mem_compl.mp hy] at this

/-- Sharp restricted cut bound on the point set of three involution tags. -/
theorem tag_size (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2)
    (hc : (gGraph G S).Connected) {g : ℕ} (g3 : 3 ≤ g) (h : AtLeast (incident (S:=S)) g)
    {A : Finset G} (left : g ≤ A.card + 2) (right : g ≤ Aᶜ.card + 2) :
    g ≤ cost (incident (S:=S)) A :=
  size (tagMesh three ord) h g3 tagHomogeneous (tagConn three hc) ⟨left,right⟩


end
end Gillibert.Clique.Girth
end

section
/-! Dominating trails as binary boundaries of edge sets. -/
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type}

lemma strip {l r : Option E → P} {x y : P} {s : List (Option E)}
    (h : Trace l r x y s) (ne : none ∉ s) :
    ∃ t : List E, s = t.map some ∧ Trace (l ∘ some) (r ∘ some) x y t := by
  induction h with
  | nil => exact ⟨[], rfl, .nil _⟩
  | @cons x y z u s hu h ih =>
    obtain ⟨t,rfl,ht⟩ := ih (fun a => ne (List.mem_cons_of_mem _ a))
    cases u with
    | none => exact (ne List.mem_cons_self).elim
    | some e => exact ⟨e::t, rfl, .cons hu ht⟩

lemma strip_loop {l r : Option E → P} {x y : P} {s : List (Option E)}
    (h : Trace l r x y s) (he : none ∈ s) (hn : s.Nodup) :
    ∃ a b : List E, ∃ p q, s = a.map some ++ none :: b.map some ∧
      Trace (l ∘ some) (r ∘ some) x p a ∧ Trace (l ∘ some) (r ∘ some) q y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    obtain ⟨ht,hd⟩ := List.nodup_cons.mp hn
    cases u with
    | none =>
      obtain ⟨b,rfl,hb⟩ := strip h ht
      exact ⟨[],b,x,y,rfl,.nil _,hb⟩
    | some e =>
      obtain ⟨a,b,p,q,rfl,ha,hb⟩ := ih (by simpa using he) hd
      exact ⟨e::a,b,p,q,rfl,.cons hu ha,hb⟩

lemma trail [Fintype E] {l r : E → P} (h : Linked l r) (x y : P)
    (b : ∀ f : P → Bit, ∑ e, (f (l e) + f (r e)) = f x + f y) :
    ∃ p q t, Trace l r p q t ∧ t.Nodup ∧ ∀ e, e ∈ t := by
  let L : Option E → P := fun e => e.elim x l
  let R : Option E → P := fun e => e.elim y r
  have Link : Linked L R := fun f hf => h f fun e => hf (some e)
  have Bal : Balanced L R := by
    intro f
    rw [Fintype.sum_option]
    change (f x + f y) + ∑ e, (f (l e) + f (r e)) = 0
    rw [b,bit_add]
  obtain ⟨u,s,hs,nd,cover⟩ := euler Link Bal
  obtain ⟨a,c,p,q,rfl,ha,hc⟩ := strip_loop hs (cover none) nd
  refine ⟨q,p,c ++ a,hc.append ha,?_,?_⟩
  · have hperm : (a.map some ++ none :: c.map some).Perm ((none :: c.map some) ++ a.map some) := List.perm_append_comm
    have ht := (List.nodup_cons.mp (hperm.nodup_iff.mp nd)).2
    change (c.map some ++ a.map some).Nodup at ht
    rw [← List.map_append] at ht
    exact ht.of_map _
  intro e
  simpa [or_comm] using cover (some e)

variable [Fintype P]

def Connected (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ f : P → Bit, (∀ e ∈ B, ∀ p q, I p e → I q e → f p = f q) →
    ∀ x ∈ points I B, ∀ y ∈ points I B, f x = f y

def Dominates (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ e, ∃ p ∈ points I B, I p e

structure State (I : P → E → Prop) (B : Finset E) : Prop where
  link : Connected I B
  dom : Dominates I B

def odd (I : P → E → Prop) (B : Finset E) :=
  Finset.univ.filter fun p => Odd (part I B p).card

variable {I : P → E → Prop} {B : Finset E}

@[simp] lemma mem_odd {p : P} : p ∈ odd I B ↔ Odd (part I B p).card := by simp [odd]

@[simp] lemma mem_points {p : P} : p ∈ points I B ↔ 0 < (part I B p).card := by simp [points]

omit [Fintype P] in
@[simp] lemma mem_part {p : P} {e : E} : e ∈ part I B p ↔ e ∈ B ∧ I p e := mem_filter

lemma on_support {p : P} {e : E} (he : e ∈ B) (hp : I p e) : p ∈ points I B :=
  mem_points.mpr (card_pos.mpr ⟨e, mem_part.mpr ⟨he,hp⟩⟩)

lemma odd_support (I : P → E → Prop) (B : Finset E) : odd I B ⊆ points I B := by
  intro p hp
  rw [mem_points]
  obtain ⟨k,hk⟩ := mem_odd.mp hp
  omega

variable [Fintype E]

lemma tips_pair (m : Mesh I) (e : E) :
    ∃ x y, x ≠ y ∧ ∀ p, I p e ↔ p = x ∨ p = y := by
  obtain ⟨x,y,hne,h⟩ := card_eq_two.mp (show (tips I e).card = 2 from m.two e)
  exact ⟨x,y,hne,fun p => by rw [← mem_tips I p e, h]; simp⟩

lemma odd_balance (m : Mesh I) (B : Finset E) : Even (odd I B).card := by
  let d := fun p => (part I B p).card
  have h (p : P) : d p = (if Odd (d p) then 1 else 0) + 2 * (d p / 2) := by
    simp only [Nat.odd_iff]
    split <;> omega
  have eq : ∑ p, d p = (odd I B).card + 2 * ∑ p, d p / 2 := by
    simp only [odd, card_filter]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => h p
  rw [show ∑ p, d p = B.card * 2 from balance I m B] at eq
  rw [Nat.even_iff]
  omega


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E] {I : P → E → Prop} {B : Finset E}

lemma star_sum (m : Mesh I) (B : Finset E) (p : P) (a : Bit) :
    (∑ e ∈ B, if I p e then a else 0) = if p ∈ odd I B then a else 0 := by
  rw [← sum_filter,sum_const]
  change (part I B p).card • a = _
  simp only [mem_odd]
  have h := part_three I m B p
  interval_cases d : (part I B p).card <;>
    simp [Nat.odd_iff, show (3:Bit) = 1 by decide, two_mul, bit_add]

lemma total (m : Mesh I) (B : Finset E) (f : P → Bit) :
    ∑ e ∈ B, ∑ p, (if I p e then f p else 0) = ∑ p ∈ odd I B, f p := by
  rw [sum_comm]
  simp only [star_sum m,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma two_odd [Nonempty E] (m : Mesh I) (h : State I B) (small : (odd I B).card ≤ 2) :
    ∃ x ∈ points I B, ∃ y ∈ points I B, ∀ f : P → Bit,
       ∑ p ∈ odd I B, f p = f x + f y := by
  obtain ⟨k,hk⟩ := odd_balance m B
  by_cases z : (odd I B).card = 0
  · obtain ⟨x,hx,_⟩ := h.dom (Classical.arbitrary E)
    exact ⟨x,hx,x,hx,fun f => by rw [card_eq_zero.mp z,sum_empty,bit_add]⟩
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show (odd I B).card = 2 by omega)
  exact ⟨x,odd_support _ _ (by simp [eq]),y,odd_support _ _ (by simp [eq]),fun f => by
    simp [eq,ne]⟩

lemma representatives (m : Mesh I) (h : State I B) (e : E) :
    ∃ x y : ↥(points I B), I x.val e ∧ I y.val e ∧
      (e ∈ B → ∀ p, I p e ↔ p = x.val ∨ p = y.val) ∧
      ∀ f : P → Bit, f x.val + f y.val =
        if e ∈ B then ∑ p, (if I p e then f p else 0) else 0 := by
  by_cases he : e ∈ B
  · obtain ⟨x,y,ne,all⟩ := tips_pair m e
    have hx : I x e := (all _).mpr (.inl rfl)
    have hy : I y e := (all _).mpr (.inr rfl)
    refine ⟨⟨x,on_support he hx⟩,⟨y,on_support he hy⟩,hx,hy,fun _ => all,?_⟩
    intro f
    rw [if_pos he]
    exact (two_sum _ x y ne.symm all f).symm
  obtain ⟨x,hx,hxe⟩ := h.dom e
  exact ⟨⟨x,hx⟩,⟨x,hx⟩,hxe,hxe,fun h => (he h).elim,fun f => by simp [he,bit_add]⟩

/-- The subgraph with edges B is connected on its support, has at most two odd
vertices, and its support meets every label. -/
theorem path_of_few [Nonempty E] [DecidableEq E] (m : Mesh I)
    (h : State I B) (small : (odd I B).card ≤ 2)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨x,hx,y,hy,ends⟩ := two_odd m h small
  choose l r reps using representatives m h
  let ext (f : ↥(points I B) → Bit) : P → Bit := fun p =>
    if hp : p ∈ points I B then f ⟨p,hp⟩ else 0
  have res (f : ↥(points I B) → Bit) (p : ↥(points I B)) : ext f p.val = f p := by
    simp only [ext,dif_pos p.property]
  have link : Linked l r := by
    intro f hf p q
    rw [← res f p,← res f q]
    apply h.link (ext f) _ _ p.property _ q.property
    intro e he a b ha hb
    rcases ((reps e).2.2.1 he _).mp ha with rfl|rfl <;>
      rcases ((reps e).2.2.1 he _).mp hb with rfl|rfl <;> simp only [res,hf]
  have bal : ∀ f : ↥(points I B) → Bit, ∑ e, (f (l e) + f (r e)) = f ⟨x,hx⟩ + f ⟨y,hy⟩ := by
    intro f
    rw [← res f ⟨x,hx⟩, ← res f ⟨y,hy⟩]
    refine Eq.trans ?_ ((total m B (ext f)).trans (ends (ext f)))
    rw [← univ_inter B,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro e _
    rw [← res f (l e),← res f (r e)]
    by_cases he : e ∈ B <;> simpa [he] using (reps e).2.2.2 (ext f)
  obtain ⟨_,_,t,ht,nd,cover⟩ := trail link ⟨x,hx⟩ ⟨y,hy⟩ bal
  have inc (e : E) (p : ↥(points I B)) (a : Touch l r e p) : I p.val e := by
    rcases a with rfl|rfl
    · exact (reps e).1
    exact (reps e).2.1
  exact path_of_order t (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (ht.chain (fun p i j h₁ h₂ => adj _ i j (inc _ p h₁) (inc _ p h₂)) nd) nd cover


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B : Finset E}

structure Optimum (I : P → E → Prop) (B : Finset E) : Prop extends State I B where
  few : ∀ A, State I A → (odd I B).card ≤ (odd I A).card
  large : ∀ A, State I A → (odd I A).card ≤ (odd I B).card →
    (points I A).card ≤ (points I B).card

lemma Optimum.transfer (h : Optimum I B) (a : State I A)
    (low : (odd I A).card ≤ (odd I B).card) (inc : points I B ⊆ points I A) :
    Optimum I A ∧ points I A = points I B ∧ (odd I A).card = (odd I B).card := by
  have eq := le_antisymm low (h.few A a)
  have sup := eq_of_subset_of_card_le inc (h.large A a low)
  refine ⟨⟨a,?_,?_⟩,sup.symm,eq⟩
  · intro C s
    exact low.trans (h.few C s)
  · intro C s le
    exact (h.large C s (le.trans low)).trans (card_le_card inc)

variable [Fintype E]

lemma full (m : Mesh I) (conn : Conn I) : State I univ := by
  constructor
  · intro f hf x _ y _
    by_contra ne
    let C := univ.filter (fun p => f p = f x)
    have h := conn C ⟨x,by simp [C]⟩ ⟨y,by simp [C,Ne.symm ne]⟩
    obtain ⟨e,he⟩ := card_pos.mp h
    obtain ⟨⟨a,ha,ia⟩,b,hb,ib⟩ := (crossing I).mp he
    exact hb (mem_filter.mpr ⟨mem_univ _,(hf e (mem_univ e) b a ib ia).trans (mem_filter.mp ha).2⟩)
  intro e
  obtain ⟨x,_,_,all⟩ := tips_pair m e
  have i : I x e := (all x).mpr (.inl rfl)
  exact ⟨x,on_support (mem_univ _) i,i⟩

lemma exists_optimum (m : Mesh I) (conn : Conn I) : ∃ B, Optimum I B := by
  let T := univ.filter (State I)
  have t (B : Finset E) : B ∈ T ↔ State I B := by simp [T]
  obtain ⟨A,hA,hmin⟩ := T.exists_min_image (fun B => (odd I B).card)
    ⟨univ,(t _).mpr (full m conn)⟩
  let U := T.filter (fun B => (odd I B).card ≤ (odd I A).card)
  obtain ⟨B,hB,hmax⟩ := U.exists_max_image (fun B => (points I B).card)
    ⟨A,mem_filter.mpr ⟨hA,le_rfl⟩⟩
  obtain ⟨inT,le⟩ := mem_filter.mp hB
  refine ⟨B,⟨(t B).mp inT,fun D s => le.trans (hmin D ((t _).mpr s)),?_⟩⟩
  intro D s low
  exact hmax D (mem_filter.mpr ⟨(t _).mpr s,low.trans le⟩)

lemma obstruction [Nonempty E] [DecidableEq E] (m : Mesh I) (conn : Conn I)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j)
    (no : ¬∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ B, Optimum I B ∧ 4 ≤ (odd I B).card := by
  obtain ⟨B,h⟩ := exists_optimum m conn
  refine ⟨B,h,?_⟩
  have large : ¬ (odd I B).card ≤ 2 := fun low => no (path_of_few m h.toState low Γ adj)
  obtain ⟨n,hn⟩ := odd_balance m B
  omega

variable {G : Type} [Group G] [Fintype G] {S : Set G} [Fintype (Vertex G S)]

lemma tag_obstruction (hc : (gGraph G S).Connected)
    (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2)
    (no : ¬ ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian) :
    ∃ B, Optimum (incident (S:=S)) B ∧ 4 ≤ (odd incident B).card := by
  let _ : Nonempty (Vertex G S) := hc.nonempty
  exact obstruction (tagMesh three ord) (tagConn three hc) _ hit_adj no


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {A B : Finset E}

def degree (I : P → E → Prop) (B : Finset E) (p : P) := (part I B p).card

structure Edge (I : P → E → Prop) (e : E) (x y : P) : Prop where
  left : I x e
  right : I y e
  ne : x ≠ y

variable {e : E} {x y : P}
lemma Edge.symm (h : Edge I e x y) : Edge I e y x := ⟨h.right,h.left,h.ne.symm⟩

lemma degree_add (ne : e ∉ B) (p : P) :
    degree I (insert e B) p = degree I B p + if I p e then 1 else 0 := by
  simp only [degree,part,card_filter,sum_insert ne]
  exact add_comm _ _

lemma degree_erase (he : e ∈ B) (p : P) :
    degree I B p = degree I (B.erase e) p + if I p e then 1 else 0 := by
  have t := degree_add (I:=I) (notMem_erase e B) p
  rwa [insert_erase he] at t

variable [Fintype P]
lemma points_mono (I : P → E → Prop) (ab : A ⊆ B) : points I A ⊆ points I B := by
  intro p hp
  obtain ⟨e,he⟩ := card_pos.mp (mem_points.mp hp)
  exact on_support (ab (mem_part.mp he).1) (mem_part.mp he).2

lemma moved (h : Optimum I B) (s : State I A) (inc : points I B ⊆ points I A)
    (hx : x ∈ odd I B) (nx : x ∉ odd I A)
    (same : ∀ p : P, p ≠ x → p ≠ y → degree I A p = degree I B p) :
    Optimum I A ∧ points I A = points I B ∧ y ∈ odd I A ∧ y ∉ odd I B := by
  let R := (odd I B).erase x
  have lt : R.card < (odd I B).card := card_erase_lt_of_mem hx
  have sub : odd I A ⊆ insert y R := by
    intro p hp
    by_cases py : p = y
    · exact mem_insert.mpr (.inl py)
    have px : p ≠ x := fun q => nx (q ▸ hp)
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨px,?_⟩))
    rw [mem_odd]
    change Odd (degree I B p)
    rw [← same _ px py]
    exact mem_odd.mp hp
  have low := card_le_card sub
  have up : (insert y R).card ≤ R.card + 1 := card_insert_le _ _
  have samesize := h.few A s
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨good,supp,_⟩ := h.transfer s (by omega) inc
  have ya : y ∈ odd I A := eq.symm ▸ mem_insert_self _ _
  refine ⟨good,supp,ya,?_⟩
  intro hy
  have yx : y ≠ x := fun q => nx (q ▸ ya)
  have hyR : y ∈ R := mem_erase.mpr ⟨yx,hy⟩
  rw [insert_eq_of_mem hyR] at low
  omega

variable [Fintype E]

lemma Edge.ends (h : Edge I e x y) (m : Mesh I) {p : P} (a : I p e) : p = x ∨ p = y := by
  obtain ⟨u,v,ne,all⟩ := tips_pair m e
  have hx := (all x).mp h.left
  have hy := (all y).mp h.right
  have hp := (all p).mp a
  have := h.ne
  grind

lemma other (m : Mesh I) (h : I x e) : ∃ y, Edge I e x y := by
  obtain ⟨u,v,ne,all⟩ := tips_pair m e
  rcases (all x).mp h with rfl|rfl
  · exact ⟨v,h,(all v).mpr (.inr rfl),ne⟩
  exact ⟨u,h,(all u).mpr (.inl rfl),ne.symm⟩

omit [Fintype E] in
lemma Connected.grow (h : Connected I B) (hx : x ∈ points I B) (a : I x e) :
    Connected I (insert e B) := by
  intro f hf p hp q hq
  have same (u : P) (hu : u ∈ points I (insert e B)) : f u = f x := by
    obtain ⟨v,hv⟩ := card_pos.mp (mem_points.mp hu)
    obtain ⟨av,iu⟩ := mem_part.mp hv
    rcases mem_insert.mp av with rfl|hb
    · exact hf v (mem_insert_self _ _) _ _ iu a
    exact h f (fun w hw => hf w (mem_insert_of_mem hw)) _ (on_support hb iu) _ hx
  exact (same p hp).trans (same q hq).symm

omit [Fintype E] in
lemma State.grow (h : State I B) (hx : x ∈ points I B) (a : I x e) :
    State I (insert e B) := by
  refine ⟨h.link.grow hx a,?_⟩
  intro d
  obtain ⟨p,hp,i⟩ := h.dom d
  exact ⟨p,points_mono I (subset_insert _ _) hp,i⟩

lemma Optimum.add (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (ne : e ∉ B) :
    Optimum I (insert e B) ∧ points I (insert e B) = points I B ∧
    degree I B x = 1 ∧ degree I B y = 2 := by
  have s := h.toState.grow (odd_support I B hx) a.left
  have dx := degree_add (I:=I) ne x
  have dy := degree_add (I:=I) ne y
  rw [if_pos a.left] at dx
  rw [if_pos a.right] at dy
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have nx : x ∉ odd I (insert e B) := by
    rw [mem_odd,Nat.odd_iff]
    change degree I (insert e B) x % 2 ≠ 1
    omega
  have same (p : P) (px : p ≠ x) (py : p ≠ y) : degree I (insert e B) p = degree I B p := by
    rw [degree_add ne,if_neg (fun i => (a.ends m i).elim px py),add_zero]
  obtain ⟨good,supp,_,ny⟩ := moved h s (points_mono _ (subset_insert _ _)) hx nx same
  have dmx : degree I (insert e B) x ≤ 3 := part_three I m _ _
  have dmy : degree I (insert e B) y ≤ 3 := part_three I m _ _
  have pos : 0 < degree I B y := mem_points.mp (supp ▸
    on_support (B:=insert e B) (mem_insert_self _ _) a.right)
  have eveny : degree I B y % 2 ≠ 1 := fun r => ny (mem_odd.mpr (Nat.odd_iff.mpr r))
  exact ⟨good,supp,by omega,by omega⟩


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {B : Finset E}
variable {e : E} {x y : P}

def ConstantOn (I : P → E → Prop) (B : Finset E) (f : P → Bit) : Prop :=
  ∀ d ∈ B, ∀ u v, I u d → I v d → f u = f v

def OnCycle (I : P → E → Prop) (B : Finset E) (e : E) : Prop :=
  ∀ f : P → Bit, ConstantOn I (B.erase e) f → ∀ u v, I u e → I v e → f u = f v

lemma OnCycle.across (h : OnCycle I B e) (f : P → Bit) (a : ConstantOn I (B.erase e) f) :
    ConstantOn I B f := by
  intro d hd
  by_cases same : d = e
  · subst d
    exact h f a
  exact a d (mem_erase.mpr ⟨same,hd⟩)

lemma OnCycle.positive (h : OnCycle I B e) (a : Edge I e x y) :
    0 < degree I (B.erase e) x := by
  by_contra! no
  let f : P → Bit := fun p => if p = x then 1 else 0
  have g : ConstantOn I (B.erase e) f := by
    intro d hd u v iu iv
    have ne (w : P) (iw : I w d) : w ≠ x := by
      intro q
      subst w
      exact (not_lt.mpr no) (card_pos.mpr ⟨d,mem_part.mpr ⟨hd,iw⟩⟩)
    simp [f,ne u iu,ne v iv]
  have z := h f g x y a.left a.right
  simp [f,a.ne.symm] at z

variable [Fintype P]
lemma erase_points (d : degree I B x ≥ 2) (he : e ∈ B) : x ∈ points I (B.erase e) := by
  have eq := degree_erase (I:=I) he x
  rw [mem_points]
  change 0 < degree I (B.erase e) x
  split at eq <;> omega

lemma keep_points (h : x ∈ points I B) (no : ¬ I x e) : x ∈ points I (B.erase e) := by
  obtain ⟨d,hd⟩ := card_pos.mp (mem_points.mp h)
  obtain ⟨hb,i⟩ := mem_part.mp hd
  exact on_support (mem_erase.mpr ⟨fun a => no (a ▸ i),hb⟩) i

variable [Fintype E]
lemma OnCycle.support (h : OnCycle I B e) (m : Mesh I) :
    points I B ⊆ points I (B.erase e) := by
  intro p hp
  by_cases i : I p e
  · obtain ⟨q,a⟩ := other m i
    exact mem_points.mpr (h.positive a)
  exact keep_points hp i

lemma State.erase (h : State I B) (m : Mesh I) (safe : OnCycle I B e) :
    State I (B.erase e) := by
  constructor
  · have sub := points_mono I (erase_subset e B)
    exact fun f hf p hp q hq => h.link f (safe.across f hf) _ (sub hp) _ (sub hq)
  intro d
  obtain ⟨p,hp,i⟩ := h.dom d
  exact ⟨p,safe.support m hp,i⟩

lemma Optimum.erase (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e) :
    Optimum I (B.erase e) ∧ points I (B.erase e) = points I B ∧
    degree I B x = 3 ∧ degree I B y = 2 := by
  have s := h.toState.erase m safe
  have dx := degree_erase (I:=I) he x
  have dy := degree_erase (I:=I) he y
  rw [if_pos a.left] at dx
  rw [if_pos a.right] at dy
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have nx : x ∉ odd I (B.erase e) := by
    rw [mem_odd,Nat.odd_iff]
    change degree I (B.erase e) x % 2 ≠ 1
    omega
  have same (p : P) (px : p ≠ x) (py : p ≠ y) : degree I (B.erase e) p = degree I B p := by
    rw [degree_erase he,if_neg (fun i => (a.ends m i).elim px py),add_zero]
  obtain ⟨good,supp,_,ny⟩ := moved h s (safe.support m) hx nx same
  have dmx : degree I B x ≤ 3 := part_three I m _ _
  have dmy : degree I B y ≤ 3 := part_three I m _ _
  have px := safe.positive a
  have py := safe.positive a.symm
  have eveny : degree I B y % 2 ≠ 1 := fun r => ny (mem_odd.mpr (Nat.odd_iff.mpr r))
  exact ⟨good,supp,by omega,by omega⟩

/-- Adding an inactive edge at a leaf puts this edge on a cycle. -/
lemma Optimum.close (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (ne : e ∉ B) : OnCycle I (insert e B) e := by
  have supp := (h.add m hx a ne).2.1
  intro f hf p q ip iq
  rw [erase_insert ne] at hf
  rw [← h.link f hf p (by rw [← supp];exact on_support (mem_insert_self _ _) ip)
    q (by rw [← supp];exact on_support (mem_insert_self _ _) iq)]



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {B : Finset E}
variable {e : E} {x y : P}

lemma empty_at_leaf (d : degree I B x = 1) (he : e ∈ B) (a : I x e) :
    degree I (B.erase e) x = 0 := by
  have t := degree_erase (I:=I) he x
  rw [if_pos a] at t
  omega

lemma no_leaf (d : degree I B x = 1) (he : e ∈ B) (a : I x e)
    {g : E} (hg : g ∈ B.erase e) : ¬ I x g := by
  intro i
  have l : 0 < degree I (B.erase e) x := card_pos.mpr ⟨g,mem_part.mpr ⟨hg,i⟩⟩
  rw [empty_at_leaf d he a] at l
  exact lt_irrefl _ l

variable [Fintype P]
lemma odd_one (d : degree I B x = 1) : x ∈ odd I B := by
  rw [mem_odd]
  change Odd (degree I B x)
  simp [d]

lemma odd_three (d : degree I B x = 3) : x ∈ odd I B := by
  rw [mem_odd]
  change Odd (degree I B x)
  simp [d,Nat.odd_iff]

variable [Fintype E]
lemma Optimum.leaf_covers (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) : y ∈ points I B := by
  by_cases hb : e ∈ B
  · exact on_support hb a.right
  have t := (h.add m (odd_one d) a hb).2.2.2
  rw [mem_points]
  change 0 < degree I B y
  omega

lemma Optimum.prune (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) (he : e ∈ B) (dy : 2 ≤ degree I B y) :
    State I (B.erase e) := by
  have away (p : P) (hp : p ∈ points I B) (np : p ≠ x) : p ∈ points I (B.erase e) := by
    by_cases pe : I p e
    · have py := (a.ends m pe).resolve_left np
      exact py ▸ erase_points dy he
    exact keep_points hp pe
  constructor
  · intro f hf p hp q hq
    let g : P → Bit := fun u => if u = x then f y else f u
    have act (u : P) (hu : u ∈ points I (B.erase e)) : g u = f u := by
      have ne : u ≠ x := by
        intro ue
        subst u
        have lt : 0 < degree I (B.erase e) x := mem_points.mp hu
        rw [empty_at_leaf d he a.left] at lt
        omega
      exact if_neg ne
    have link : ConstantOn I B g := by
      intro v hv u w ui wi
      by_cases ve : v = e
      · subst v
        rcases a.ends m ui with rfl|rfl <;> rcases a.ends m wi with rfl|rfl <;> simp [g]
      have hv' : v ∈ B.erase e := mem_erase.mpr ⟨ve,hv⟩
      rw [act u (on_support hv' ui),act w (on_support hv' wi)]
      exact hf _ hv' _ _ ui wi
    rw [← act p hp, ← act q hq]
    exact h.link g link _ (points_mono I (erase_subset _ _) hp) _
      (points_mono I (erase_subset _ _) hq)
  intro v
  obtain ⟨p,hp,i⟩ := h.dom v
  by_cases epx : p = x
  · subst p
    obtain ⟨z,t⟩ := other m i
    exact ⟨z,away _ (h.leaf_covers m d t) t.ne.symm,t.right⟩
  exact ⟨p,away _ hp epx,i⟩

lemma Optimum.leaf_near (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) (he : e ∈ B) : degree I B y ≠ 3 := by
  intro dy
  have q := h.prune m d a he (by omega)
  have nx : x ∉ odd I (B.erase e) := by
    rw [mem_odd]
    change ¬ Odd (degree I (B.erase e) x)
    simp [empty_at_leaf d he a.left]
  have ny : y ∉ odd I (B.erase e) := by
    have l := degree_erase (I:=I) he y
    rw [if_pos a.right] at l
    rw [mem_odd]
    change ¬ Odd (degree I (B.erase e) y)
    simp [show degree I (B.erase e) y = 2 by omega]
  have sub : odd I (B.erase e) ⊆ (odd I B).erase x := by
    intro p hp
    have ne : p ≠ x := fun t => nx (t ▸ hp)
    have no : ¬ I p e := fun i => ny ((a.ends m i).resolve_left ne ▸ hp)
    refine mem_erase.mpr ⟨ne,mem_odd.mpr ?_⟩
    change Odd (degree I B p)
    rw [degree_erase he,if_neg no,add_zero]
    exact mem_odd.mp hp
  exact not_lt_of_ge (h.few _ q) ((card_le_card sub).trans_lt (card_erase_lt_of_mem (odd_one d)))

lemma Optimum.vacancy (h : Optimum I B) (m : Mesh I) (d : degree I B x = 3)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {v : E} {z : P} (t : Edge I v y z) (ne : v ∉ B) :
    degree I B z = 2 := by
  obtain ⟨q,_,_,dy⟩ := h.erase m (odd_three d) a he safe
  have l := degree_erase (I:=I) he y
  rw [if_pos a.right] at l
  have dy' := odd_one (show degree I (B.erase e) y = 1 by omega)
  have zz := (q.add m dy' t (fun h => ne (mem_of_mem_erase h))).2.2.2
  have no : ¬ I z e := by
    intro i
    have eq := (a.ends m i).resolve_right t.ne.symm
    subst z
    have cap : degree I (insert v B) x ≤ 3 := part_three I m _ _
    rw [degree_add ne,if_pos t.right] at cap
    omega
  rw [degree_erase he,if_neg no,add_zero,zz]



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B : Finset E}
variable {e : E} {x y : P}

structure Saturated (I : P → E → Prop) (B : Finset E) : Prop extends Optimum I B where
  noLeaf : ∀ p, degree I B p ≠ 1

variable [Fintype E]
lemma full_or_gap (m : Mesh I) (x : P) (B : Finset E) :
    degree I B x = 3 ∨ ∃ e ∉ B, I x e := by
  by_cases h : ∀ e, I x e → e ∈ B
  · have eq : part I B x = row I x := by
      ext e
      rw [mem_part,mem_row]
      exact ⟨And.right,fun a => ⟨h e a,a⟩⟩
    exact .inl ((congrArg Finset.card eq).trans (m.three x))
  push Not at h
  obtain ⟨e,i,ne⟩ := h
  exact .inr ⟨e,ne,i⟩

lemma Optimum.saturate (h : Optimum I B) (m : Mesh I) :
    ∃ C, Saturated I C ∧ points I C = points I B ∧ (odd I C).card = (odd I B).card := by
  let T := univ.filter (fun C => Optimum I C ∧ points I C = points I B)
  obtain ⟨C,hC,hmax⟩ := T.exists_max_image card ⟨B,mem_filter.mpr ⟨mem_univ _,h,rfl⟩⟩
  obtain ⟨opt,supp⟩ := (mem_filter.mp hC).2
  have eq := le_antisymm (opt.few _ h.toState) (h.few _ opt.toState)
  refine ⟨C,⟨opt,?_⟩,supp,eq⟩
  intro p d
  obtain ⟨a,ne,i⟩ := (full_or_gap m p C).resolve_left (by omega)
  obtain ⟨q,t⟩ := other m i
  obtain ⟨z,s,_,_⟩ := opt.add m (odd_one d) t ne
  have le := hmax (insert a C) (mem_filter.mpr ⟨mem_univ _,z,s.trans supp⟩)
  rw [card_insert_of_notMem ne] at le
  omega

lemma Saturated.high (h : Saturated I B) (m : Mesh I) (hx : x ∈ odd I B) :
    degree I B x = 3 := by
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have he := h.noLeaf x
  have cap : degree I B x ≤ 3 := part_three I m _ _
  omega

lemma saturated_obstruction [Nonempty E] [DecidableEq E] (m : Mesh I) (conn : Conn I)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j)
    (no : ¬∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ B, Saturated I B ∧ 4 ≤ (odd I B).card := by
  obtain ⟨B,h,large⟩ := obstruction m conn Γ adj no
  obtain ⟨C,q,_,eq⟩ := h.saturate m
  exact ⟨C,q,eq.symm ▸ large⟩

/-- Two consecutive edges of a cycle from a trivalent vertex cannot
end at another trivalent vertex. -/
lemma Optimum.two_steps (h : Optimum I B) (m : Mesh I) (hx : degree I B x = 3)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {z : P} {d : E} (b : Edge I d y z) (hd : d ∈ B) (ne : d ≠ e)
    (diff : z ≠ x) : degree I B z ≠ 3 := by
  obtain ⟨opt,_,_,dy⟩ := h.erase m (odd_three hx) a he safe
  have deg := degree_erase (I:=I) he y
  rw [if_pos a.right] at deg
  have yleaf : degree I (B.erase e) y = 1 := by omega
  have ok := opt.leaf_near m yleaf b (mem_erase.mpr ⟨ne,hd⟩)
  have no : ¬ I z e := fun i => (a.ends m i).elim diff b.ne.symm
  rw [degree_erase he,if_neg no,add_zero]
  exact ok

lemma Saturated.shift (h : Saturated I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {v : E} {z : P} (t : Edge I v y z) (ne : v ∉ B) :
    Saturated I (insert v (B.erase e)) ∧ points I (insert v (B.erase e)) = points I B ∧
    degree I (insert v (B.erase e)) z = 3 ∧ OnCycle I (insert v (B.erase e)) v := by
  obtain ⟨q,supp,dx,dy⟩ := h.erase m hx a he safe
  have deg := degree_erase (I:=I) he y
  rw [if_pos a.right] at deg
  have yleaf := odd_one (show degree I (B.erase e) y = 1 by omega)
  have nv : v ∉ B.erase e := fun h' => ne (mem_of_mem_erase h')
  obtain ⟨r,s,_,dz⟩ := q.add m yleaf t nv
  refine ⟨⟨r,?_⟩,s.trans supp,?_,q.close m yleaf t nv⟩
  · intro p
    have old := h.noLeaf p
    have da := degree_add (I:=I) nv p
    have de := degree_erase (I:=I) he p
    by_cases pe : I p e
    · rcases a.ends m pe with rfl|rfl
      · rw [if_pos pe] at de
        split at da <;> omega
      rw [if_pos pe] at de
      rw [if_pos t.left] at da
      omega
    rw [if_neg pe] at de
    by_cases pv : I p v
    · rcases t.ends m pv with rfl|rfl
      · exact (pe a.right).elim
      rw [if_pos pv] at da
      omega
    rw [if_neg pv] at da
    omega
  rw [degree_add nv,if_pos t.right,dz]




end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

structure Long (S : Set G) : Prop where
  three : Nat.card S = 3
  ord : ∀ s : S, orderOf (s : G) = 2
  gen : Subgroup.closure S = ⊤
  pair : ∀ a b : S, a ≠ b → ¬ (Commute (a : G) b ∨ ((a : G)*b)^3 = 1)
  other : ∀ a b c : S, a ≠ b → a ≠ c → b ≠ c →
    (c : G) ∉ Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G)
  lamp : ∀ a b c : S, a ≠ b → a ≠ c → b ≠ c → ¬∃ L : Subgroup G, L.Normal ∧ IsMulCommutative L ∧ (a:G) ∈ L

lemma Long.square (h : Long S) (a : S) : (a:G)*a = 1 := by
  simpa only [h.ord,pow_two] using pow_orderOf_eq_one (a:G)

lemma Long.inv (h : Long S) (a : S) : (a:G)⁻¹ = a :=
  inv_eq_of_mul_eq_one_left (h.square a)

lemma Long.nontrivial (h : Long S) (a : S) : (a:G) ≠ 1 := by
  intro e
  have t := h.ord a
  rw [e,orderOf_one] at t
  contradiction

lemma Long.finite (h : Long S) : Finite S :=
  Nat.finite_of_card_ne_zero (show Nat.card S ≠ 0 by rw [h.three]; decide)

omit [Group G] in
lemma all_three (h : Nat.card S = 3) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : S) : s = a ∨ s = b ∨ s = c := by
  let _ : Finite S := Nat.finite_of_card_ne_zero (show Nat.card S ≠ 0 by omega)
  let _ := Fintype.ofFinite S
  have eq : ({a,b,c} : Finset S) = univ := eq_univ_of_card _
    (by simp [ab,ac,bc,← Nat.card_eq_fintype_card,h])
  have t : s ∈ ({a,b,c} : Finset S) := by rw [eq]; exact mem_univ _
  simpa using t

lemma Long.third (h : Long S) {a b : S} (ab : a ≠ b) : ∃ c : S, a ≠ c ∧ b ≠ c := by
  let _ := h.finite
  let _ := Fintype.ofFinite S
  by_contra! no
  have sub : (univ : Finset S) ⊆ {a,b} := by
    intro x _
    by_cases q : a = x
    · simp [q]
    simp [no x q]
  have z := card_le_card sub
  simp [ab,← Nat.card_eq_fintype_card,h.three] at z

lemma Long.norm_gap (h : Long S) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ H : Subgroup G, (a : G) ∈ H ∧ (b : G) ∈ H ∧ (c : G) ∉ H := by
  let H := Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G)
  have both (u : S) (q : (u:G)*((a:G)*b)*(u:G)⁻¹ = ((a:G)*b)⁻¹) : (u : G) ∈ H := by
    rw [show H = Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G) from rfl,
      Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    simp only [MonoidHom.coe_coe,MulAut.conj_apply,q,Subgroup.zpowers_inv]
  refine ⟨H,both a ?_,both b ?_,h.other a b c ab ac bc⟩
  · rw [mul_inv_rev,h.inv,h.inv,← mul_assoc,h.square,one_mul]
  rw [mul_inv_rev,h.inv,h.inv,mul_assoc,mul_assoc,h.square,mul_one]

lemma Long.no_rotation (h : Long S) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (q : (c:G)*((a:G)*b)*c = (a:G)*b ∨ (c:G)*((a:G)*b)*c = ((a:G)*b)⁻¹) : False := by
  apply h.other a b c ab ac bc
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  rcases q with e|e <;> simp only [MonoidHom.coe_coe,MulAut.conj_apply,h.inv,e,Subgroup.zpowers_inv]


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

lemma Long.stable (h : Long S) (s : S) (T : Set G)
    (act : ∀ t ∈ T, (s:G)*t*s ∈ Subgroup.closure T) :
    (s:G) ∈ Subgroup.normalizer (Subgroup.closure T : Set G) := by
  let L := Subgroup.closure T
  have sub : L.map (MulAut.conj (s:G)).toMonoidHom ≤ L := by
    unfold L
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    change (s:G)*x*(s:G)⁻¹ ∈ Subgroup.closure T
    rw [h.inv]
    exact act x hx
  have forward (x : G) (hx : x ∈ L) : (s:G)*x*(s:G)⁻¹ ∈ L := sub ⟨x,hx,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨forward x,fun hx => ?_⟩
  have r := forward _ hx
  rw [h.inv,← mul_assoc,← mul_assoc,h.square,one_mul,mul_assoc,h.square,mul_one] at r
  exact r

lemma Long.klein (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rel : ((a:G)*b)^2 = (c:G)*a*c) : False := by
  let q := ((a:G)*b)^2
  have qi : q⁻¹ = q := by
    unfold q
    rw [rel,mul_inv_rev,mul_inv_rev,h.inv,h.inv,mul_assoc]
  have rev : ((b:G)*a)^2 = q := by
    refine Eq.trans ?_ qi
    simp only [q,← inv_pow,mul_inv_rev,h.inv]
  have aq : (a:G)*q*a = q := by
    calc
      _ = ((b:G)*a)^2 := by simp only [q,pow_two,← mul_assoc,h.square,one_mul]
      _ = q := rev
  have acm : (a:G)*q = q*a := by
    simpa only [mul_assoc,h.square,mul_one] using congrArg (· * (a:G)) aq
  have ba : (b:G)*a*b = (a:G)*q := by simp only [q,pow_two,← mul_assoc,h.square,one_mul]
  have bq : (b:G)*q*b = q := by
    calc
      _ = ((b:G)*a)^2 := by simp only [q,pow_two,mul_assoc,h.square,mul_one]
      _ = q := rev
  have cq : (c:G)*q*c = (a:G) := by
    unfold q
    rw [rel,← mul_assoc,← mul_assoc,h.square,one_mul,mul_assoc,h.square,mul_one]
  let T : Set G := {(a:G),q}
  let L := Subgroup.closure T
  have l : (a:G) ∈ L := Subgroup.subset_closure (by simp [T])
  have r : q ∈ L := Subgroup.subset_closure (by simp [T])
  have comm : IsMulCommutative L := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact acm
    · exact acm.symm
    rfl
  have norm : L.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← h.gen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    let s : S := ⟨g,hg⟩
    change (s:G) ∈ Subgroup.normalizer (L : Set G)
    rcases all_three h.three ab ac bc s with sa|sb|sc
    · rw [sa]
      exact Subgroup.le_normalizer l
    · rw [sb]
      apply h.stable b T
      intro t ht
      rcases (show t = (a:G) ∨ t = q by simpa [T] using ht) with rfl|rfl
      · rw [ba]
        exact L.mul_mem l r
      rw [bq]
      exact r
    rw [sc]
    apply h.stable c T
    intro t ht
    rcases (show t = (a:G) ∨ t = q by simpa [T] using ht) with rfl|rfl
    · rw [← rel]
      exact r
    rw [cq]
    exact l
  exact h.lamp _ _ _ ab ac bc ⟨L,norm,comm,l⟩


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

lemma Long.double (h : Long S) (ab : a ≠ b) (w : (a:G)*b = 1) : False := by
  have inv : (a:G)⁻¹ = b := inv_eq_of_mul_eq_one_right w
  rw [h.inv] at inv
  exact ab (Subtype.ext inv)

lemma Long.four (h : Long S) (ab : a ≠ b) (w : (a:G)*b*a*b = 1) : False := by
  have eq : ((a:G)*b)*((a:G)*b) = 1 := by rw [← mul_assoc,w]
  have rev := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,h.inv,h.inv] at rev
  exact h.pair a b ab (.inl rev.symm)

lemma Long.six (h : Long S) (ab : a ≠ b) (w : (a:G)*b*a*b*a*b = 1) : False := by
  apply h.pair a b ab
  right
  simpa only [pow_succ,pow_zero,one_mul,← mul_assoc] using w

lemma Long.ring (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*c*a*b*c = 1) : False := by
  apply h.no_rotation ab ac bc
  right
  apply inv_eq_of_mul_eq_one_right _ |>.symm
  simpa only [← mul_assoc] using w

lemma Long.flats (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*a*c*b*c = 1) : False := by
  apply h.no_rotation ac ab bc.symm
  left
  have eq : (a:G)*b*a*(c*b*c) = 1 := by simpa only [← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,← mul_assoc] at f
  calc
    _ = (a:G)*(a*b*a)*c*b := by simp only [← mul_assoc,h.square,one_mul]
    _ = _ := by rw [← f, mul_assoc (a:G), mul_assoc ((c:G)*b), h.square, mul_one, mul_assoc, mul_assoc, h.square, mul_one]

lemma Long.sevenA (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*a*b*c*a*c = 1) : False := by
  have eq : ((a:G)*b)^2*(c*a*c) = 1 := by simpa only [pow_two,← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,← mul_assoc] at f
  exact h.klein ab ac bc f.symm

lemma Long.sevenB (h : Long S) (ab : a ≠ b) (_ac : a ≠ c) (_bc : b ≠ c)
    (w : (a:G)*b*a*c*a*b*c = 1) : False := by
  have eq : (a:G)*b*a*c*(a*b*c) = 1 := by simpa only [← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,h.inv,← mul_assoc] at f
  have t : (c:G)*a*b*a*c = (b:G)*a := by
    calc
      _ = (c:G)*(a*b*a*c) := by simp only [← mul_assoc]
      _ = _ := by rw [← f]; simp only [← mul_assoc,h.square,one_mul]
  have i : ((b:G)*a)⁻¹ = b*a := by
    rw [← t]
    simp only [mul_inv_rev,h.inv,mul_assoc]
  rw [mul_inv_rev,h.inv,h.inv] at i
  exact h.pair _ _ ab (.inl i)

lemma singleton_letter (H : Subgroup G) {l r x : G} (hl : l ∈ H) (hr : r ∈ H)
    (hx : x ∉ H) (w : l*x*r = 1) : False := by
  apply hx
  have f : r⁻¹ = l*x := inv_eq_of_mul_eq_one_left w
  simpa only [f,inv_mul_cancel_left] using H.mul_mem (H.inv_mem hl) (H.inv_mem hr)

lemma peel (h : Long S) (a : S) {w : G} (eq : (a:G)*w*a = 1) : w = 1 := by
  have f := inv_eq_of_mul_eq_one_left eq
  rw [h.inv] at f
  exact mul_left_cancel (show (a:G)*w = a*1 by rw [mul_one,← f])



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

def Avoid (p : S) (u : G) (k : ℕ) : Prop :=
  ∀ l : List S, l.length ≤ k → (p::l).IsChain (· ≠ ·) →
    u * (l.map Subtype.val).prod ≠ 1

lemma stop {p : S} {u : G} (ne : u ≠ 1) : Avoid p u 0 := by
  intro l hl _
  have : l = [] := by simpa using hl
  simpa [this] using ne

lemma fork {u : G} {k : ℕ} (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ne : u ≠ 1) (l : Avoid b (u*b) k) (r : Avoid c (u*c) k) :
    Avoid a u (k+1) := by
  rintro (_|⟨s,t⟩) ht ch
  · simpa using ne
  have next := List.isChain_cons_cons.mp ch
  have size : t.length ≤ k := by simpa using ht
  simp only [List.map_cons,List.prod_cons,← mul_assoc]
  rcases all_three h.three ab ac bc s with sa|sb|sc
  · exact (next.1 sa.symm).elim
  · subst s; exact l t size next.2
  subst s; exact r t size next.2

lemma rotate {u v : G} (ne : v * u ≠ 1) : u * v ≠ 1 := fun q => ne (mul_eq_one_comm.mp q)

lemma strip_ends (h : Long S) (a : S) {w : G} (ne : w ≠ 1) : (a:G)*w*a ≠ 1 :=
  fun eq => ne (peel h a eq)

lemma gap (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (l r : G) (hl : ∀ H : Subgroup G, (a:G) ∈ H → (b:G) ∈ H → l ∈ H)
    (hr : ∀ H : Subgroup G, (a:G) ∈ H → (b:G) ∈ H → r ∈ H) : l*c*r ≠ 1 := by
  obtain ⟨H,ma,mb,nc⟩ := h.norm_gap ab ac bc
  exact singleton_letter H (hl H ma mb) (hr H ma mb) nc


end
end Gillibert.Line
end

section
/-! Case split on the two possible continuations at each step of a reduced
word. Line/words.py emits these terms, all checked by the Lean kernel. -/
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

private lemma start_abab (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)*(a:G)*(b:G)) 3 :=
  (fork h ab.symm bc ac
    (h.four ab)
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)) (h.nontrivial a)))))
      (fork h ab.symm bc ac
        (h.six ab)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(b:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)) (h.nontrivial b))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)*(b:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma) mb)) (fun H ma mb => H.one_mem)))))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma)) (fun H ma mb => H.one_mem)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((b:G)*(a:G)*(b:G)*(a:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem mb ma) mb) ma)) (fun H ma mb => H.one_mem))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma)) (fun H ma mb => mb))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => H.one_mem)))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((b:G)*(c:G)) (fun H mb mc => mb) (fun H mb mc => (H.mul_mem mb mc))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => (H.mul_mem ma mb)))))
        (stop (h.sevenA ab ac bc)))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => mb)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem mb mc)))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)) (v:=(b:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA bc ab.symm ac.symm))))))))

private lemma start_abac (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid c ((a:G)*(b:G)*(a:G)*(c:G)) 3 :=
  (fork h ac.symm bc.symm ab
    (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem ma mc))))
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((c:G)) (fun H mb mc => mb) (fun H mb mc => mc)))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => (H.mul_mem ma mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(c:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(c:G)) (h.nontrivial c))))))))
        (stop (h.sevenB ab ac bc)))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem ma mc) ma) mc))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((1:G)) ((a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => H.one_mem) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem ma mc) ma) mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)) (v:=(a:G)*(c:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ac ab bc.symm)))))))
    (fork h ab.symm bc ac
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => mb)))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(c:G)) (h.double ac)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => (H.mul_mem (H.mul_mem mb ma) mb)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)*(c:G)*(b:G)) (v:=(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ac ab bc.symm))))))
      (fork h ac.symm bc.symm ab
        (h.flats ab ac bc)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((c:G)*(b:G)*(c:G)) (fun H mb mc => mb) (fun H mb mc => (H.mul_mem (H.mul_mem mc mb) mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)*(c:G)*(b:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ab.symm bc ac))))))))

private lemma start_abca (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid a ((a:G)*(b:G)*(c:G)*(a:G)) 3 :=
  (fork h ab ac bc
    (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)) (h.double bc)))
    (fork h ab.symm bc ac
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem ma mb))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(a:G)) (h.double ac.symm)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((a:G)*(b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)) (v:=(a:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ab ac bc))))))
      (fork h ac.symm bc.symm ab
        (h.ring ab ac bc)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)) ((b:G)*(c:G)) (fun H mb mc => (H.mul_mem mb mc)) (fun H mb mc => (H.mul_mem mb mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)) (v:=(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB bc ab.symm ac.symm)))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem mc ma) mc))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)) ((c:G)) (fun H mb mc => (H.mul_mem mb mc)) (fun H mb mc => mc)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)*(c:G)) (v:=(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ab ac bc)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((c:G)*(a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mc ma) mc) ma) mc))))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.flats ab.symm bc ac))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h c (w:=(a:G)) (h.nontrivial a))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)) (v:=(c:G)*(a:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ac.symm bc.symm ab))))))))

private lemma start_abcb (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)*(c:G)*(b:G)) 3 :=
  (fork h ab.symm bc ac
    (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem mb mc) mb))))
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)) (h.nontrivial c)))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem (H.mul_mem mb ma) mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(b:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((c:G)*(b:G)) ((1:G)) (fun H mb mc => (H.mul_mem mc mb)) (fun H mb mc => H.one_mem))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)) (v:=(b:G)*(c:G)*(b:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB bc ab.symm ac.symm))))))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)) (v:=(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.flats ac ab bc.symm))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)*(b:G)) ((c:G)) (fun H mb mc => (H.mul_mem (H.mul_mem mb mc) mb)) (fun H mb mc => mc))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)*(a:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ab.symm bc ac)))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(c:G)) (h.four bc)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)) (v:=(b:G)*(c:G)*(b:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA bc ab.symm ac.symm)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)) (v:=(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ac.symm bc.symm ab))))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)*(b:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc) mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h c (w:=(b:G)) (h.nontrivial b))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)*(b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc) mb) mc))))))))

private lemma start_ab (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)) 5 :=
  (fork h ab.symm bc ac
    (h.double ab)
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)) (h.nontrivial b)))
      (start_abab h ab ac bc)
      (start_abac h ab ac bc))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem mb mc))))
      (start_abca h ab ac bc)
      (start_abcb h ab ac bc)))

theorem Long.short (h : Long S) (l : List S) (ne : l ≠ []) (len : l.length ≤ 7)
    (ch : l.IsChain (· ≠ ·)) : (l.map Subtype.val).prod ≠ 1 := by
  rcases l with _|⟨a,_|⟨b,t⟩⟩
  · contradiction
  · simpa using h.nontrivial a
  obtain ⟨ab,hb⟩ := List.isChain_cons_cons.mp ch
  obtain ⟨c,ac,bc⟩ := h.third ab
  have bound : t.length ≤ 5 := by simp at len; omega
  simpa only [List.map_cons,List.prod_cons,mul_assoc] using start_ab h ab ac bc t bound hb


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {B : Finset E}

def Ample (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ p ∈ points I B, 2 ≤ (part I B p).card

variable [Fintype E]

lemma Ample.size (h : Ample I B) (m : Mesh I) : (points I B).card ≤ B.card := by
  have t : ∑ p, (if p ∈ points I B then 2 else (0 : ℕ)) ≤
      ∑ p, (part I B p).card := by
    refine sum_le_sum fun p _ => ?_
    split
    · exact h p ‹_›
    exact Nat.zero_le _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,balance I m] at t
  omega

lemma ample_of_even (u : Vectors E) (even : checks I u = 0) :
    Ample I (univ.filter fun e => u e = 1) := by
  let B := univ.filter fun e => u e = 1
  have off : ∀ e ∉ B, u e = 0 := fun e he =>
    (casesF (u e)).resolve_right fun q => he (mem_filter.mpr ⟨mem_univ _,q⟩)
  intro x hx
  have pos : 0 < (part I B x).card := mem_points.mp hx
  change 2 ≤ (part I B x).card
  by_contra! low
  obtain ⟨e,he⟩ := card_eq_one.mp (show (part I B x).card = 1 by omega)
  have heB := (mem_part.mp (show e ∈ part I B x by rw [he]; simp)).1
  have t := local_checks I B off x
  rw [even,he,sum_singleton,(mem_filter.mp heB).2] at t
  exact zero_ne_one t

variable {G : Type} [Group G] {S : Set G} [Fintype G]
variable {B' : Finset (Vertex G S)}

lemma Ample.step (h : Ample incident B') {x : G} {t : S} (e : point t x ∈ B') :
    ∃ s : S, t ≠ s ∧ point s x ∈ B' := by
  have i : incident x (point t x) := rfl
  have a := h x (on_support e i)
  by_contra! no
  have sub : part incident B' x ⊆ {point t x} := by
    intro v hv
    obtain ⟨b,i⟩ := mem_part.mp hv
    change point v.1 x = v at i
    by_cases q : t = v.1
    · rw [q,i]
      exact mem_singleton_self _
    exact (no v.1 q (i.symm ▸ b : point v.1 x ∈ B')).elim
  have := card_le_card sub
  rw [card_singleton] at this
  omega

lemma Long.ray (h : Long S) (a : Ample incident B') (k : ℕ) (bound : k ≤ 7)
    (x : G) (t : S) (e : point t x ∈ B') :
    ∃ U : Finset G, U ⊆ points incident B' ∧ U.card = k+1 ∧
      ∀ y ∈ U, ∃ l : List S, l.length ≤ k ∧ (t::l).IsChain (· ≠ ·) ∧ x = (l.map Subtype.val).prod * y := by
  have ix : incident x (point t x) := rfl
  have here := on_support e ix
  induction k generalizing x t with
  | zero =>
    refine ⟨{x},singleton_subset_iff.mpr here,rfl,?_⟩
    intro y hy
    refine ⟨[],le_rfl,by simp,?_⟩
    simp [mem_singleton.mp hy]
  | succ k ih =>
    obtain ⟨s,ts,b⟩ := a.step e
    have e' : point s (byTag s x) ∈ B' := by rw [byTag,← point_step]; exact b
    obtain ⟨U,sub,card,r⟩ := ih (by omega) _ _ e' rfl (on_support e' (show incident _ _ from rfl))
    have nw (y) (hy : y ∈ U) :
        ∃ l : List S, l ≠ [] ∧ l.length ≤ k+1 ∧ (t::l).IsChain (· ≠ ·) ∧ x = (l.map Subtype.val).prod * y := by
      obtain ⟨l,len,ch,q⟩ := r y hy
      refine ⟨s::l,List.cons_ne_nil _ _,Nat.succ_le_succ len,List.isChain_cons_cons.mpr ⟨ts,ch⟩,?_⟩
      rw [List.map_cons,List.prod_cons,mul_assoc,← q]
      change x = (s:G)*(s*x)
      rw [← mul_assoc,h.square,one_mul]
    have fresh : x ∉ U := by
      intro hx
      obtain ⟨l,ne,len,ch,q⟩ := nw x hx
      exact h.short l ne (len.trans bound) ch.tail (mul_right_cancel (q.symm.trans (one_mul _).symm))
    refine ⟨insert x U,insert_subset here sub,by rw [card_insert_of_notMem fresh,card],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact ⟨[],Nat.zero_le _,by simp,by simp⟩
    obtain ⟨l,_,a,b,c⟩ := nw y u
    exact ⟨l,a,b,c⟩

variable [Fintype (Vertex G S)]

theorem Long.girth (h : Long S) : AtLeast (incident (S:=S)) 8 := by
  intro u even ne
  let D := univ.filter fun e => u e = 1
  have a := ample_of_even u even
  have ex : ∃ v, u v = 1 := by
    by_contra! no
    exact ne (funext fun v => (casesF (u v)).resolve_right (no v))
  obtain ⟨v,hv⟩ := ex
  obtain ⟨x,hx⟩ := pt_covers v
  have start : point v.1 x ∈ D := by rw [hx]; exact mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨U,sub,c,_⟩ := h.ray a 7 le_rfl _ _ start
  exact (show 8 ≤ U.card by omega).trans ((card_le_card sub).trans (a.size (tagMesh h.three h.ord)))


end
end Gillibert.Line
end


section
/-! Elementary incidence identities for the terminal reduction. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

lemma positive : x ∈ points I B ↔ 0 < degree I B x := mem_points

lemma absent (n : x ∉ points I B) : degree I B x = 0 := by
  by_contra! h
  exact n (positive.mpr (Nat.pos_of_ne_zero h))

lemma witness (h : x ∈ points I B) : ∃ e ∈ B, I x e := by
  obtain ⟨i,hi⟩ := card_pos.mp (mem_points.mp h)
  exact ⟨i,(mem_part.mp hi).1,(mem_part.mp hi).2⟩

lemma on_union : x ∈ points I (A ∪ B) ↔ x ∈ points I A ∨ x ∈ points I B := by
  constructor
  · intro h
    obtain ⟨e,he,hx⟩ := witness h
    exact (mem_union.mp he).imp (fun a => on_support a hx) (fun b => on_support b hx)
  rintro (a|b)
  · exact points_mono I subset_union_left a
  exact points_mono I subset_union_right b

omit [Fintype P] in
lemma add_degree (h : Disjoint A B) (p : P) :
    degree I (A ∪ B) p = degree I A p + degree I B p := by
  simp only [degree,part,filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

omit [Fintype P] in
lemma sub_degree (s : A ⊆ B) (p : P) :
    degree I B p = degree I A p + degree I (B \ A) p := by
  have q := add_degree (I:=I) (show Disjoint A (B \ A) from
      disjoint_left.mpr fun _ ai bi => (mem_sdiff.mp bi).2 ai) p
  rwa [union_sdiff_of_subset s] at q

omit [Fintype P] in
lemma degree_mono (I : P → E → Prop) (s : A ⊆ B) (p : P) :
    degree I A p ≤ degree I B p := by
  exact card_le_card (filter_subset_filter _ s)

omit [Fintype P] in
lemma degree_empty (I : P → E → Prop) (p : P) :
    degree I ∅ p = 0 := by simp [degree,part]

lemma join (a : Connected I A) (b : Connected I B)
    (u : x ∈ points I A) (v : x ∈ points I B) : Connected I (A ∪ B) := by
  intro f hf p hp q hq
  have go (y : P) (hy : y ∈ points I (A ∪ B)) : f y = f x := by
    rcases on_union.mp hy with l|r
    · exact a f (fun i hi => hf i (mem_union_left _ hi)) _ l _ u
    exact b f (fun i hi => hf i (mem_union_right _ hi)) _ r _ v
  exact (go p hp).trans (go q hq).symm

/-- Two sites lie in the same component, allowing equality off the support. -/
def Same (I : P → E → Prop) (B : Finset E) (x y : P) : Prop :=
  ∀ f, ConstantOn I B f → f x = f y

omit [Fintype P] in
lemma Same.refl (I : P → E → Prop) (B : Finset E) (x : P) : Same I B x x :=
  fun _ _ => rfl

omit [Fintype P] in
lemma Same.symm (h : Same I B x y) : Same I B y x := fun f hf => (h f hf).symm

omit [Fintype P] in
lemma Same.trans (h : Same I B x y) (k : Same I B y z) : Same I B x z :=
  fun f hf => (h f hf).trans (k f hf)

omit [Fintype P] in
lemma Same.mono (h : Same I A x y) (s : A ⊆ B) : Same I B x y :=
  fun f hf => h f (fun i hi => hf i (s hi))

omit [Fintype P] in
lemma Same.edge (h : e ∈ B) (a : I x e) (b : I y e) : Same I B x y :=
  fun _ hf => hf e h x y a b

lemma same_of_conn (h : Connected I B) (a : x ∈ points I B) (b : y ∈ points I B) :
    Same I B x y := fun f hf => h f hf x a y b

/-- A nonempty simple path described by its degree conditions. -/
structure Stroke (I : P → E → Prop) (B : Finset E) (x y : P) : Prop where
  link : Connected I B
  ne : x ≠ y
  first : degree I B x = 1
  last : degree I B y = 1
  mid : ∀ p, p ≠ x → p ≠ y → degree I B p = 0 ∨ degree I B p = 2

lemma Stroke.left (h : Stroke I B x y) : x ∈ points I B :=
  positive.mpr (by rw [h.first]; decide)

lemma Stroke.right (h : Stroke I B x y) : y ∈ points I B :=
  positive.mpr (by rw [h.last]; decide)

lemma Stroke.same (h : Stroke I B x y) : Same I B x y :=
  same_of_conn h.link h.left h.right

lemma Stroke.two (h : Stroke I B x y)
    (a : p ∈ points I B) (ax : p ≠ x) (ay : p ≠ y) : degree I B p = 2 :=
  (h.mid p ax ay).resolve_left (Nat.ne_of_gt (positive.mp a))

/-- The nonzero part of a connected 2-regular subgraph. -/
structure Ring (I : P → E → Prop) (C : Finset E) : Prop where
  link : Connected I C
  flat : ∀ p, degree I C p = 0 ∨ degree I C p = 2

lemma Ring.two (h : Ring I C) (a : p ∈ points I C) : degree I C p = 2 :=
  (h.flat p).resolve_left (Nat.ne_of_gt (positive.mp a))

variable [Fintype E]

lemma cap (m : Mesh I) (B : Finset E) (p : P) : degree I B p ≤ 3 := part_three I m B p

lemma full_edge (m : Mesh I) (h : degree I B x = 3) (a : I x e) : e ∈ B := by
  by_contra n
  have d := degree_add (I:=I) n x
  rw [if_pos a,h] at d
  have := cap m (insert e B) x
  omega

lemma degree_of_all (m : Mesh I) (a : ∀ e, I x e → e ∈ B) : degree I B x = 3 := by
  rcases full_or_gap m x B with h|⟨i,n,g⟩
  · exact h
  exact (n (a i g)).elim

lemma disj_of_points (m : Mesh I) (a : Disjoint (points I A) (points I B)) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u,_,_,all⟩ := tips_pair m i
  have h : I u i := (all u).mpr (.inl rfl)
  exact disjoint_left.mp a (on_support hi h) (on_support hj h)



end
end Gillibert.Harbor
end

section
/-! Extracting a simple path using only the two-color definition of connectivity. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

private inductive Rail (I : P → E → Prop) (x : P) : P → Finset E → Prop
  | start : Rail I x x ∅
  | add {y z : P} {e : E} {D : Finset E} :
      Rail I x y D → Edge I e y z → z ≠ x → z ∉ points I D → Rail I x z (insert e D)

private lemma Rail.pre [Fintype E] (m : Mesh I) (h : Rail I x y A) (a : z ∈ points I A) :
    ∃ B ⊆ A, Rail I x z B := by
  induction h with
  | start =>
    have t := positive.mp a
    rw [degree_empty] at t
    omega
  | @add u v e D h f n q ih =>
    by_cases zv : z = v
    · exact ⟨_,Subset.rfl,zv.symm ▸ h.add f n q⟩
    by_cases zu : z = u
    · exact ⟨_,subset_insert _ _,zu.symm ▸ h⟩
    have old : z ∈ points I D := by
      obtain ⟨i,hi,hz⟩ := witness a
      rcases mem_insert.mp hi with rfl|b
      · exact False.elim ((f.ends m hz).elim zu zv)
      exact on_support b hz
    obtain ⟨S,sub,r⟩ := ih old
    exact ⟨_,sub.trans (subset_insert _ _),r⟩

private def Reach (I : P → E → Prop) (A : Finset E) (x y : P) :=
  ∃ D ⊆ A, Rail I x y D

private lemma Reach.refl (I : P → E → Prop) (A : Finset E) (x : P) : Reach I A x x :=
  ⟨∅,empty_subset _,.start⟩

variable [Fintype E]

private lemma Reach.step (m : Mesh I) (h : Reach I A x y)
    (b : e ∈ A) (u : I y e) (v : I z e) : Reach I A x z := by
  by_cases yz : y = z
  · exact yz ▸ h
  by_cases zx : z = x
  · exact zx.symm ▸ Reach.refl I A x
  obtain ⟨D,s,r⟩ := h
  by_cases q : z ∈ points I D
  · obtain ⟨B,t,hb⟩ := r.pre m q
    exact ⟨B,t.trans s,hb⟩
  exact ⟨_,insert_subset b s,.add r ⟨u,v,yz⟩ zx q⟩

private lemma Rail.shape (m : Mesh I) (h : Rail I x y D) :
    (x = y ∧ D = ∅) ∨ Stroke I D x y := by
  induction h with
  | start => exact .inl ⟨rfl,rfl⟩
  | @add u v e A h f n q ih =>
    have ne : e ∉ A := fun he => q (on_support he f.right)
    have upd (p : P) (pu : p ≠ u) (pv : p ≠ v) :
        degree I (insert e A) p = degree I A p := by
      rw [degree_add ne,if_neg (fun i => (f.ends m i).elim pu pv),add_zero]
    have right : degree I (insert e A) v = 1 := by
      rw [degree_add ne,if_pos f.right,absent q]
    right
    rcases ih with ⟨rfl,rfl⟩|d
    · refine ⟨?_,n.symm,?_,right,?_⟩
      · intro g hg p hp t ht
        obtain ⟨i,hi,hp⟩ := witness hp
        obtain ⟨j,hj,ht⟩ := witness ht
        rw [show i = e from by simpa using hi] at hp
        rw [show j = e from by simpa using hj] at ht
        exact hg e (mem_insert_self _ _) p t hp ht
      · rw [degree_add ne,if_pos f.left,degree_empty]
      intro p px pv
      exact .inl ((upd _ px pv).trans (degree_empty _ _))
    refine ⟨d.link.grow d.right f.left,n.symm,(upd _ d.ne n.symm).trans d.first,right,?_⟩
    intro p px pv
    by_cases pu : p = u
    · right
      rw [pu,degree_add ne,if_pos f.left,d.last]
    rw [upd p pu pv]
    exact d.mid p px pu

lemma stroke_of_same (m : Mesh I) (a : Same I A x y) (n : x ≠ y) :
    ∃ D ⊆ A, Stroke I D x y := by
  let f : P → Bit := fun p => if Reach I A x p then 1 else 0
  have const : ConstantOn I A f := by
    intro e he p q hp hq
    have eq : Reach I A x p ↔ Reach I A x q :=
      ⟨fun h => h.step m he hp hq,fun h => h.step m he hq hp⟩
    simp [f,eq]
  have yes : Reach I A x y := by
    by_contra no
    simpa [f,Reach.refl I A x,no] using a f const
  obtain ⟨D,s,r⟩ := yes
  exact ⟨D,s,(r.shape m).resolve_left (fun h => n h.1)⟩

lemma Stroke.strict (h : Stroke I D x y) (m : Mesh I)
    (a : z ∈ points I D) (zx : z ≠ x) (zy : z ≠ y) :
    ∃ A ⊆ D, A.card < D.card ∧ Stroke I A y z := by
  obtain ⟨A,s,r⟩ := stroke_of_same m (same_of_conn h.link h.right a) zy.symm
  refine ⟨_,s,card_lt_card ⟨s,?_⟩,r⟩
  intro t
  have u := degree_mono I s x
  have v := degree_mono I t x
  have w := h.first
  rcases r.mid x h.ne zx.symm <;> omega



end
end Gillibert.Harbor
end

section
/-! Rotations of a path rooted at a prescribed position. -/
namespace Gillibert.Line.Signal
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e j : E} {r x y z p : P}

/-- Two odd vertices must be in the same component. -/
lemma same_odd (m : Mesh I) (a : odd I B = {x,y}) (n : x ≠ y) : Same I B x y := by
  intro f hf
  have bal := total m B f
  have h (i) (hi : i ∈ B) : ∑ p, (if I p i then f p else 0) = 0 := by
    obtain ⟨u,v,ne,all⟩ := tips_pair m i
    rw [two_sum (fun p => I p i) u v ne.symm all f]
    rw [hf i hi u v ((all _).mpr (.inl rfl)) ((all _).mpr (.inr rfl)),bit_add]
  rw [sum_eq_zero h,a,sum_insert (by simpa using n),sum_singleton] at bal
  exact add_right_cancel (bal.symm.trans (bit_add _).symm)

lemma erase_connected (m : Mesh I) (c : Connected I B)
    (a : Edge I e x y) (l : Same I (B.erase e) x y) :
    Connected I (B.erase e) := by
  intro f hf p hp q hq
  have all : ConstantOn I B f := by
    intro i hi u v hu hv
    by_cases ne : i = e
    · subst i
      rcases a.ends m hu with rfl|rfl <;> rcases a.ends m hv with rfl|rfl <;>
        first | rfl | exact l f hf | exact (l f hf).symm
    exact hf _ (mem_erase.mpr ⟨ne,hi⟩) _ _ hu hv
  have s := points_mono I (erase_subset e B)
  exact c f all _ (s hp) _ (s hq)

/-- Deleting an edge from a ring opens it into a simple spanning path. -/
lemma cut_ring (m : Mesh I) (c : Ring I C) (h : e ∈ C) (a : Edge I e x y) :
    Stroke I (C.erase e) x y ∧ points I (C.erase e) = points I C := by
  have drop (p : P) (i : I p e) : degree I (C.erase e) p = 1 := by
    have d := degree_erase (I:=I) h p
    rw [if_pos i,c.two (on_support h i)] at d
    omega
  have mid (p : P) (px : p ≠ x) (py : p ≠ y) :
      degree I (C.erase e) p = 0 ∨ degree I (C.erase e) p = 2 := by
    have d := degree_erase (I:=I) h p
    rw [if_neg (fun i => (a.ends m i).elim px py),add_zero] at d
    rw [← d]
    exact c.flat p
  have o : odd I (C.erase e) = {x,y} := by
    ext p
    rw [mem_insert,mem_singleton]
    constructor
    · intro hp
      by_cases px : p = x
      · exact .inl px
      by_cases py : p = y
      · exact .inr py
      have u : Odd (degree I (C.erase e) p) := mem_odd.mp hp
      rcases mid p px py with eq|eq <;> simp [eq,Nat.odd_iff] at u
    rintro (rfl|rfl)
    · exact odd_one (drop _ a.left)
    exact odd_one (drop _ a.right)
  refine ⟨⟨erase_connected m c.link a (same_odd m o a.ne),
    a.ne,drop _ a.left,drop _ a.right,mid⟩,?_⟩
  exact Subset.antisymm (points_mono I (erase_subset _ _))
    (fun p hp => erase_points (le_of_eq (c.two hp).symm) h)

/-- Truncate a path at an endpoint, retaining all other vertices. -/
lemma trim (m : Mesh I) (s : Stroke I B r y) (h : e ∈ B) (a : Edge I e y z)
    (n : r ≠ z) :
    Stroke I (B.erase e) r z ∧ points I (B.erase e) = (points I B).erase y := by
  have gone : y ∉ points I (B.erase e) := by
    intro u
    have d := positive.mp u
    rw [empty_at_leaf s.last h a.left] at d
    omega
  have eq : points I (B.erase e) = (points I B).erase y := by
    apply Subset.antisymm
    · exact fun p hp => mem_erase.mpr
        ⟨fun hy => gone (hy ▸ hp),points_mono I (erase_subset _ _) hp⟩
    intro p hp
    obtain ⟨py,on⟩ := mem_erase.mp hp
    by_cases i : I p e
    · have pz := (a.ends m i).resolve_left py
      subst p
      exact erase_points (le_of_eq (s.two on n.symm a.ne.symm).symm) h
    exact keep_points on i
  have drop (p : P) (py : p ≠ y) (pz : p ≠ z) :
      degree I B p = degree I (B.erase e) p := by
    rw [degree_erase h,if_neg (fun i => (a.ends m i).elim py pz),add_zero]
  refine ⟨⟨?_,n,(drop _ s.ne n).symm.trans s.first,?_,?_⟩,eq⟩
  · intro f hf p hp q hq
    let g : P → Bit := fun u => if u = y then f z else f u
    have act (u : P) (hu : u ∈ points I (B.erase e)) : g u = f u :=
      if_neg (fun uy : u = y => gone (uy ▸ hu))
    have l : ConstantOn I B g := by
      intro i hi u v hu hv
      by_cases ne : i = e
      · subst i
        rcases a.ends m hu with rfl|rfl <;> rcases a.ends m hv with rfl|rfl <;> simp [g]
      have he := mem_erase.mpr ⟨ne,hi⟩
      rw [act u (on_support he hu),act v (on_support he hv)]
      exact hf _ he _ _ hu hv
    rw [← act p hp,← act q hq]
    have sub := points_mono I (erase_subset e B)
    exact s.link g l _ (sub hp) _ (sub hq)
  · have d := degree_erase (I:=I) h z
    rw [if_pos a.right,s.two (on_support h a.right) n.symm a.ne.symm] at d
    omega
  intro p pr pz
  by_cases py : p = y
  · exact .inl (py.symm ▸ absent gone)
  rw [← drop p py pz]
  exact s.mid p pr py

/-- An added path to an interior position allows one Pósa rotation. -/
lemma pivot (m : Mesh I) (s : Stroke I A r x) (t : Stroke I B x y)
    (d : Disjoint A B) (h : y ∈ points I A) (n : r ≠ y)
    (sep : ∀ p ∈ points I B, p ∈ points I A → p = x ∨ p = y) :
    ∃ j ∈ A, ∃ z, Edge I j y z ∧ Stroke I ((A ∪ B).erase j) r z ∧
      points I ((A ∪ B).erase j) = points I A ∪ points I B := by
  obtain ⟨D,l,u⟩ := stroke_of_same m (same_of_conn s.link s.right h) t.ne
  obtain ⟨j,hj,b⟩ := Harbor.witness u.right
  obtain ⟨z,e⟩ := other m b
  have q := l hj
  have k := mem_union_left B q
  have dz : j ∉ B := disjoint_left.mp d q
  have zx : Same I (D.erase j) x z := by
    by_cases v : x = z
    · exact v ▸ Same.refl I (D.erase j) x
    exact (trim m u hj e v).1.same
  have link : Same I ((A ∪ B).erase j) y z := by
    have sb : B ⊆ (A ∪ B).erase j := fun i iB =>
      mem_erase.mpr ⟨fun eq => dz (eq ▸ iB),mem_union_right _ iB⟩
    exact (t.same.symm.mono sb).trans
      (zx.mono (erase_subset_erase j (l.trans subset_union_left)))
  have keep : points I ((A ∪ B).erase j) = points I A ∪ points I B := by
    have ac : OnCycle I (A ∪ B) j := by
      intro f hf p w hp hw
      rcases e.ends m hp with rfl|rfl <;> rcases e.ends m hw with rfl|rfl <;>
        first | rfl | exact link f hf | exact (link f hf).symm
    rw [Subset.antisymm (points_mono I (erase_subset j (A ∪ B))) (ac.support m)]
    ext p
    rw [on_union,mem_union]
  have first : degree I (A ∪ B) r = 1 := by
    have a : r ∉ points I B := fun i => (sep _ i s.left).elim s.ne n
    rw [add_degree d,s.first,Harbor.absent a]
  have nz : r ≠ z := by
    intro eq
    subst z
    have i : r ∈ points I ((A ∪ B).erase j) := by
      rw [keep]
      exact mem_union_left _ s.left
    have a := positive.mp i
    rw [empty_at_leaf first k e.right] at a
    omega
  have dy : degree I (A ∪ B) y = 3 := by
    rw [add_degree d,t.last,s.two h n.symm t.ne.symm]
  have mid (p : P) (pr : p ≠ r) (py : p ≠ y) :
      degree I (A ∪ B) p = 0 ∨ degree I (A ∪ B) p = 2 := by
    rw [add_degree d]
    by_cases px : p = x
    · right
      rw [px,s.last,t.first]
    by_cases pa : p ∈ points I A
    · have nb : p ∉ points I B := fun pb => (sep _ pb pa).elim px py
      right
      rw [s.two pa pr px,Harbor.absent nb]
    rw [Harbor.absent pa,zero_add]
    exact t.mid _ px py
  have deg : degree I (A ∪ B) z = 2 :=
    (mid _ nz.symm e.ne.symm).resolve_left (Nat.ne_of_gt (positive.mp (on_support k e.right)))
  have away (p : P) (py : p ≠ y) (pz : p ≠ z) :
      degree I (A ∪ B) p = degree I ((A ∪ B).erase j) p := by
    rw [degree_erase k,if_neg (fun i => (e.ends m i).elim py pz),add_zero]
  refine ⟨j,q,z,e,⟨erase_connected m (join s.link t.link s.right t.left) e link,
    nz,(away _ n nz).symm.trans first,?_,?_⟩,keep⟩
  · rw [degree_erase k,if_pos e.right] at deg
    omega
  intro p pr pz
  by_cases py : p = y
  · subst p
    rw [degree_erase k,if_pos e.left] at dy
    right
    omega
  rw [← away _ py pz]
  exact mid _ pr py

/-- Single-edge paths. -/
lemma one_stroke (m : Mesh I) (a : Edge I e x y) :
    Stroke I {e} x y ∧ points I {e} = {x,y} := by
  have eq (p : P) : degree I {e} p = if I p e then 1 else 0 := by
    simp only [degree,part,card_filter,sum_singleton]
  have inc (p : P) : I p e ↔ p = x ∨ p = y := by
    refine ⟨a.ends m,?_⟩
    rintro (rfl|rfl)
    · exact a.left
    exact a.right
  have supp (p : P) : p ∈ points I {e} ↔ I p e := by
    rw [positive,eq]
    by_cases q : I p e <;> simp only [q,if_false,if_true] <;> decide
  refine ⟨⟨?_,a.ne,(eq _).trans (if_pos a.left),(eq _).trans (if_pos a.right),?_⟩,?_⟩
  · intro f hf p hp q hq
    exact hf e (mem_singleton_self _) p q ((supp _).mp hp) ((supp _).mp hq)
  · intro p px py
    exact .inl ((eq _).trans (if_neg (fun i => (a.ends m i).elim px py)))
  ext p
  rw [supp,inc,mem_insert,mem_singleton]

/-- Append a point to a stroke. -/
lemma append_tip (m : Mesh I) (s : Stroke I A r x) (a : Edge I e x y)
    (n : y ∉ points I A) :
    Stroke I (insert e A) r y ∧ points I (insert e A) = insert y (points I A) := by
  have ne : e ∉ A := fun u => n (on_support u a.right)
  have ry : r ≠ y := fun h => n (h ▸ s.left)
  have away (p : P) (px : p ≠ x) (py : p ≠ y) :
      degree I (insert e A) p = degree I A p := by
    rw [degree_add ne,if_neg (fun i => (a.ends m i).elim px py),add_zero]
  refine ⟨⟨s.link.grow s.right a.left,ry,(away _ s.ne ry).trans s.first,?_,?_⟩,?_⟩
  · rw [degree_add ne,if_pos a.right,Harbor.absent n]
  · intro p pr py
    by_cases px : p = x
    · right
      rw [px,degree_add ne,if_pos a.left,s.last]
    rw [away _ px py]
    exact s.mid _ pr px
  ext p
  rw [mem_insert]
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := Harbor.witness h
    rcases mem_insert.mp hi with rfl|b
    · rcases a.ends m hp with rfl|rfl
      · exact .inr s.right
      exact .inl rfl
    exact .inr (on_support b hp)
  rintro (rfl|q)
  · exact on_support (mem_insert_self _ _) a.right
  exact points_mono I (subset_insert _ _) q

omit [Fintype E] in
lemma no_end_edge (s : Stroke I A r x) (q : p ∈ points I A) (pr : p ≠ r) (px : p ≠ x)
    (h : e ∈ A) (a : Edge I e r x) (m : ∀ t, I t e → t = r ∨ t = x) : False := by
  let f : P → Bit := fun u => if u = r ∨ u = x then 1 else 0
  have link : ConstantOn I A f := by
    intro i hi u v hu hv
    by_cases ne : i = e
    · subst i
      exact (if_pos (m _ hu)).trans (if_pos (m _ hv)).symm
    have old := mem_erase.mpr ⟨ne,hi⟩
    have other (z) (hz : I z i) : ¬(z = r ∨ z = x) := by
      rintro (rfl|rfl)
      · exact no_leaf s.first h a.left old hz
      exact no_leaf s.last h a.right old hz
    exact (if_neg (other _ hu)).trans (if_neg (other _ hv)).symm
  have g := s.link f link _ q _ s.left
  simp [f,pr,px] at g







end
end Gillibert.Line.Signal
end

section
/-! Maximum coverage for connected trails. All comparisons are in the ambient mesh. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E]

def covered (I : P → E → Prop) (B : Finset E) :=
  Finset.univ.filter (fun e => ∃ p ∈ points I B, I p e)

lemma seen : e ∈ covered I B ↔ ∃ p ∈ points I B, I p e := by simp [covered]

lemma covered_mono (I : P → E → Prop) (s : A ⊆ B) : covered I A ⊆ covered I B := by
  intro i hi
  obtain ⟨p,hp,r⟩ := seen.mp hi
  exact seen.mpr ⟨p,points_mono I s hp,r⟩

lemma all_covered : covered I B = univ ↔ Dominates I B := by
  constructor
  · intro h i
    exact seen.mp (h.symm ▸ mem_univ i)
  intro h
  exact eq_univ_of_forall (fun i => seen.mpr (h i))

/-- A nonempty proper maximum coverage. Ties are kept so we can reroute a cycle. -/
structure Best (I : P → E → Prop) (B : Finset E) : Prop where
  link : Connected I B
  few : (odd I B).card ≤ 2
  nonempty : (covered I B).Nonempty
  miss : covered I B ≠ univ
  max : ∀ A, Connected I A → (odd I A).card ≤ 2 → (covered I A).card ≤ (covered I B).card

lemma Best.shift (h : Best I B) (a : Connected I A) (q : (odd I A).card ≤ 2)
    (s : covered I B ⊆ covered I A) : Best I A ∧ covered I A = covered I B := by
  have eq := eq_of_subset_of_card_le s (h.max _ a q)
  refine ⟨⟨a,q,h.nonempty.mono s,?_,?_⟩,eq.symm⟩
  · rw [← eq]
    exact h.miss
  rw [← eq]
  exact h.max

lemma Best.add (h : Best I B) (m : Mesh I) (a : I x e) (n : e ∉ B)
    (v : x ∈ odd I B) : Best I (insert e B) ∧ covered I (insert e B) = covered I B := by
  obtain ⟨y,d⟩ := other m a
  refine h.shift (h.link.grow (odd_support I B v) a) ?_ (covered_mono I (subset_insert _ _))
  have s : odd I (insert e B) ⊆ insert y ((odd I B).erase x) := by
    intro p hp
    by_cases q : p = y
    · exact mem_insert.mpr (.inl q)
    have t : degree I (insert e B) p % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hp)
    rw [degree_add n] at t
    have px : p ≠ x := by
      intro eq
      have u : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp v)
      rw [eq,if_pos a] at t
      omega
    rw [if_neg (fun hi => (d.ends m hi).elim px q),add_zero] at t
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨px,mem_odd.mpr (Nat.odd_iff.mpr t)⟩))
  have r := (card_le_card s).trans (card_insert_le _ _)
  have := card_erase_lt_of_mem v
  have := h.few
  omega

lemma Best.not_closed (h : Best I B) (m : Mesh I) (conn : Conn I) (flat : odd I B = ∅) :
    False := by
  let R := Finset.univ.filter (fun p => ∀ i, I p i → i ∈ covered I B)
  have on (p : P) (a : p ∈ points I B) : p ∈ R :=
    mem_filter.mpr ⟨mem_univ _,fun _ i => seen.mpr ⟨p,a,i⟩⟩
  have live : R.Nonempty := by
    obtain ⟨i,hi⟩ := h.nonempty
    obtain ⟨p,hp,_⟩ := seen.mp hi
    exact ⟨p,on p hp⟩
  have out : Rᶜ.Nonempty := by
    by_contra no
    apply h.miss
    apply eq_univ_of_forall
    intro i
    obtain ⟨p,_,_,hp⟩ := tips_pair m i
    have use : p ∈ R := by
      by_contra n
      exact no ⟨p,mem_compl.mpr n⟩
    exact (mem_filter.mp use).2 i ((hp p).mpr (.inl rfl))
  obtain ⟨i,hi⟩ := card_pos.mp (conn R live out)
  obtain ⟨⟨p,hp,a⟩,q,hq,b⟩ := (crossing I).mp hi
  have d : Edge I i p q := ⟨a,b,fun e => hq (e ▸ hp)⟩
  have nq : q ∉ points I B := fun u => hq (on q u)
  have ni : i ∉ B := fun u => nq (on_support u b)
  obtain ⟨u,hu,iu⟩ := seen.mp ((mem_filter.mp hp).2 i a)
  have eq := (d.ends m iu).resolve_right (fun k => nq (k ▸ hu))
  have use : p ∈ points I B := eq ▸ hu
  have small : (odd I (insert i B)).card ≤ 2 := by
    have sub : odd I (insert i B) ⊆ {p,q} := by
      intro v hv
      have t : Odd (degree I (insert i B) v) := mem_odd.mp hv
      rw [degree_add ni] at t
      by_cases k : I v i
      · simpa only [mem_insert,mem_singleton] using d.ends m k
      rw [if_neg k,add_zero] at t
      have w : v ∈ odd I B := mem_odd.mpr t
      simp [flat] at w
    exact (card_le_card sub).trans (by simp [d.ne])
  have same := (h.shift (h.link.grow use a) small (covered_mono I (subset_insert _ _))).2
  apply hq
  refine mem_filter.mpr ⟨mem_univ _,fun j ij => ?_⟩
  rw [← same]
  exact seen.mpr ⟨q,on_support (mem_insert_self _ _) b,ij⟩

lemma Best.two (h : Best I B) (m : Mesh I) (conn : Conn I) : (odd I B).card = 2 := by
  have pos : 0 < (odd I B).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (h.not_closed m conn))
  obtain ⟨k,q⟩ := odd_balance m B
  have := h.few
  omega

/-- Two trivalent sites, with all remaining degrees even. -/
structure Profile (I : P → E → Prop) (B : Finset E) (x y : P) : Prop extends Best I B where
  ne : x ≠ y
  first : degree I B x = 3
  last : degree I B y = 3
  mid : ∀ p, p ≠ x → p ≠ y → degree I B p = 0 ∨ degree I B p = 2

lemma Profile.left (h : Profile I B x y) : x ∈ points I B :=
  positive.mpr (by rw [h.first]; decide)

lemma Profile.right (h : Profile I B x y) : y ∈ points I B :=
  positive.mpr (by rw [h.last]; decide)

lemma exists_best [Nonempty E] (m : Mesh I)
    (no : ¬∃ A, State I A ∧ (odd I A).card ≤ 2) : ∃ B, Best I B := by
  let e := Classical.arbitrary E
  obtain ⟨x,y,n,eq⟩ := tips_pair m e
  have all : ∀ p, I p e → p = x ∨ p = y := fun p => (eq p).mp
  have i : I x e := (eq x).mpr (.inl rfl)
  let T := Finset.univ.filter (fun A => Connected I A ∧ (odd I A).card ≤ 2)
  have ht : {e} ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro f hf p hp q hq
      obtain ⟨a,ha,pa⟩ := witness hp
      obtain ⟨b,hb,qb⟩ := witness hq
      rw [mem_singleton.mp ha] at pa
      rw [mem_singleton.mp hb] at qb
      exact hf e (mem_singleton_self e) p q pa qb
    have sub : odd I {e} ⊆ {x,y} := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := witness (odd_support _ _ hp)
      rw [mem_singleton.mp ha] at pa
      simpa only [mem_insert,mem_singleton] using all p pa
    exact (card_le_card sub).trans (by simp [n])
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image (fun A => (covered I A).card) ⟨_,ht⟩
  obtain ⟨a,b⟩ := (mem_filter.mp hB).2
  refine ⟨B,⟨a,b,?_,fun u => no ⟨B,⟨a,all_covered.mp u⟩,b⟩,?_⟩⟩
  · have ne : (covered I {e}).Nonempty :=
      ⟨e,seen.mpr ⟨x,on_support (mem_singleton_self e) i,i⟩⟩
    exact card_pos.mp ((card_pos.mpr ne).trans_le (hmax _ ht))
  exact fun A a b => hmax _ (mem_filter.mpr ⟨mem_univ _,a,b⟩)

lemma exists_profile [Nonempty E] (m : Mesh I) (conn : Conn I)
    (no : ¬∃ A, State I A ∧ (odd I A).card ≤ 2) : ∃ B x y, Profile I B x y := by
  obtain ⟨A,a⟩ := exists_best m no
  let T := Finset.univ.filter (Best I)
  obtain ⟨B,hB,bmax⟩ := T.exists_max_image card
    ⟨A,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have b := (mem_filter.mp hB).2
  obtain ⟨x,y,n,eq⟩ := card_eq_two.mp (b.two m conn)
  have sat (p : P) (hp : p ∈ odd I B) : degree I B p = 3 := by
    apply degree_of_all m
    intro e i
    by_contra ne
    have add := (b.add m i ne hp).1
    have le := bmax _ (mem_filter.mpr ⟨mem_univ _,add⟩)
    rw [card_insert_of_notMem ne] at le
    omega
  refine ⟨B,x,y,⟨b,n,sat x (by simp [eq]),sat y (by simp [eq]),?_⟩⟩
  intro p px py
  have u : p ∉ odd I B := by simp [eq,px,py]
  have v : degree I B p % 2 ≠ 1 := fun k => u (mem_odd.mpr (Nat.odd_iff.mpr k))
  have := cap m B p
  omega



end
end Gillibert.Harbor
end

section
/-! A local terminal problem for a cycle with chords and independent extra vertices. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {L : Finset E}

def terminals (I : P → E → Prop) (L : Finset E) :=
  Finset.univ.filter fun p => degree I L p = 2

omit [Fintype E] in
lemma is_terminal : p ∈ terminals I L ↔ degree I L p = 2 := by simp [terminals]

/-- The selected edges L consist of C, some chords and some three-edge stars
with their centers off C. The terminals on C are precisely the sites of L-degree two. -/
structure Socket (I : P → E → Prop) (C L : Finset E) (x : P) : Prop where
  ring : Ring I C
  sub : C ⊆ L
  off : ∀ p ∈ points I L, p ∉ points I C →
    degree I L p = 3 ∧ ∀ (i : E) (u : P), Edge I i p u → u ∈ points I C
  root : x ∈ terminals I L
  another : ∃ t ∈ terminals I L, t ≠ x

/-- A simple dominating path which keeps all terminals and has two of them as ends. -/
structure Answer (I : P → E → Prop) (L A : Finset E) (x y : P) : Prop where
  path : Stroke I A x y
  sub : A ⊆ L
  finish : y ∈ terminals I L
  keep : terminals I L ⊆ points I A
  hits : L ⊆ covered I A

def Terminal (I : P → E → Prop) : Prop :=
  ∀ C L x, Socket I C L x → ∃ A y, Answer I L A x y

omit [Fintype E] in
lemma Socket.on_ring (h : Socket I C L x) : terminals I L ⊆ points I C := by
  intro p hp
  have two := is_terminal.mp hp
  by_contra no
  have bad := (h.off p (positive.mpr (by omega)) no).1
  omega

lemma Socket.terminal_of_gap (h : Socket I C L x) (m : Mesh I)
    (a : p ∈ points I C) (i : I p e) (n : e ∉ L) : p ∈ terminals I L := by
  have d := h.ring.two a
  have s := degree_mono I h.sub p
  have lt : degree I L p ≠ 3 := fun t => n (full_edge m t i)
  have := cap m L p
  exact is_terminal.mpr (by omega)



end
end Gillibert.Harbor
end

section
/-! Rotations through previously omitted tripod centers are monotone in support. -/
namespace Gillibert.Line.Signal
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C L : Finset E}
variable {e i j : E} {r x y z p t w : P}

def Separate (I : P → E → Prop) : Prop :=
  ∀ ⦃i j x y⦄, Edge I i x y → Edge I j x y → i = j

lemma separate_of_girth (m : Mesh I) {g : ℕ} (g3 : 3 ≤ g) (girth : AtLeast I g) :
    Separate I := by
  intro i j x y a b
  by_contra n
  let v : Vectors E := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have zero : checks I v = 0 := by
    funext p
    have same : I p i ↔ I p j := by
      constructor
      · intro pi
        rcases a.ends m pi with rfl|rfl
        · exact b.left
        exact b.right
      intro pj
      rcases b.ends m pj with rfl|rfl
      · exact a.left
      exact a.right
    change ∑ k ∈ row I p, v k = 0
    simp only [v,sum_add_distrib,sum_ite_eq',mem_row,same,twice]
  have ne : v ≠ 0 := by
    intro q
    have eq := congrFun q i
    simp [v,n] at eq
  have sub : (univ.filter fun k => v k = 1) ⊆ ({i,j} : Finset E) := by
    intro k h
    have r := (mem_filter.mp h).2
    rw [mem_insert,mem_singleton]
    by_contra! h
    simp [v,h.1,h.2] at r
  have le := (girth v zero ne).trans (card_le_card sub)
  rw [card_pair n] at le
  omega

lemma gap_unique (m : Mesh I) (d : degree I C x = 2)
    (n : i ∉ C) (a : I x i) (k : I x j) : j = i ∨ j ∈ C := by
  have u : degree I (insert i C) x = 3 := by rw [degree_add n,if_pos a,d]
  exact mem_insert.mp (full_edge m u k)

omit [Fintype P] [Fintype E] in
lemma at_leaf (d : degree I A x = 1) (h : i ∈ A) (a : I x i)
    (q : j ∈ A) (b : I x j) : j = i := by
  by_contra n
  exact no_leaf d h a (mem_erase.mpr ⟨n,q⟩) b

omit [Fintype P] [Fintype E] in
lemma at_two (s : C ⊆ L) (c : degree I C x = 2) (l : degree I L x = 2)
    (h : i ∈ L) (a : I x i) : i ∈ C := by
  by_contra n
  have u := degree_mono I (insert_subset h s) x
  rw [degree_add n,if_pos a,c,l] at u
  omega

/-- At a ring site with one specified edge removed there is exactly one remaining neighbor. -/
lemma remaining (m : Mesh I) (c : Ring I C) (h : e ∈ C) (a : I x e) :
    ∃ i ∈ C.erase e, ∃ w, Edge I i x w ∧
      ∀ ⦃j y⦄, j ∈ C.erase e → Edge I j x y → y = w := by
  obtain ⟨r,k⟩ := other m a
  have s := (cut_ring m c h k).1
  obtain ⟨i,u,q⟩ := Harbor.witness s.left
  obtain ⟨w,d⟩ := other m q
  refine ⟨i,u,w,d,?_⟩
  intro j y v f
  have ji := at_leaf s.first u q v f.left
  subst j
  exact (d.ends m f.right).resolve_left f.ne.symm

/-- The selected support pt_covers the whole ring and avoids a fixed edge at the root. -/
structure Rooted (I : P → E → Prop) (C L A : Finset E) (e : E) (r z : P) : Prop where
  path : Stroke I A r z
  sub : A ⊆ L
  active : points I C ⊆ points I A
  open_end : e ∉ A
  end_ring : z ∈ points I C

namespace Rooted
variable (a : Rooted I C L A e r z) (m : Mesh I) (s : Socket I C L r)
    (he : e ∈ C) (d : Edge I e r x)

include a m s in
lemma turn (b : Stroke I B z y) (l : Disjoint A B) (sub : B ⊆ L)
    (sep : ∀ p ∈ points I B, p ∈ points I A → p = z ∨ p = y)
    (corner : y ∈ points I C) (ext : e ∉ B)
    (tip : i ∈ B) (qi : I y i) (nc : i ∉ C)
    (avoid : ∀ ⦃j⦄, j ∈ C.erase e → ¬ Edge I j x y) :
    ∃ D u, Rooted I C L D e r u ∧ u ≠ x ∧ points I D = points I A ∪ points I B := by
  have ry : r ≠ y := by
    intro q
    subst y
    exact nc (at_two s.sub (s.ring.two corner) (is_terminal.mp s.root) (sub tip) qi)
  obtain ⟨j,hj,u,f,p,k⟩ := pivot m a.path b l (a.active corner) ry sep
  have jC : j ∈ C := (gap_unique m (s.ring.two corner) nc qi f.left).resolve_left
    (fun h => disjoint_left.mp l hj (h.symm ▸ tip))
  have ne : u ≠ x := by
    intro ux
    subst u
    exact avoid (mem_erase.mpr ⟨fun je => a.open_end (je ▸ hj),jC⟩) f.symm
  refine ⟨_,u,⟨p,(erase_subset _ _).trans (union_subset a.sub sub),?_,?_,on_support jC f.right⟩,ne,k⟩
  · rw [k]
    exact a.active.trans subset_union_left
  intro h
  exact (mem_union.mp (mem_erase.mp h).2).elim a.open_end ext

include a m s he d in
lemma activate (simple : Separate I) (hi : i ∈ L) (q : Edge I i z t)
    (out : t ∉ points I A) :
    ∃ D u, Rooted I C L D e r u ∧ u ≠ x ∧ (points I A).card < (points I D).card := by
  obtain ⟨_,_,w,_,only⟩ := remaining m s.ring he d.right
  have off : t ∉ points I C := fun h => out (a.active h)
  obtain ⟨three,neighbors⟩ := s.off t (on_support hi q.right) off
  have two : degree I (L.erase i) t = 2 := by
    rw [degree_erase hi,if_pos q.right] at three
    omega
  have pick : ∃ j ∈ L.erase i, ∃ y, Edge I j t y ∧ y ≠ w := by
    obtain ⟨j,k,n,b⟩ := card_eq_two.mp two
    obtain ⟨jL,tj⟩ := mem_part.mp (show j ∈ part I (L.erase i) t by simp [b])
    obtain ⟨kL,tk⟩ := mem_part.mp (show k ∈ part I (L.erase i) t by simp [b])
    obtain ⟨u,h⟩ := other m tj
    obtain ⟨v,g⟩ := other m tk
    by_cases uw : u = w
    · refine ⟨k,kL,v,g,?_⟩
      intro vw
      subst u v
      exact n (simple h g)
    exact ⟨j,jL,u,h,uw⟩
  obtain ⟨j,jL,y,f,yw⟩ := pick
  have cy := neighbors _ y f
  have yz : y ≠ z := by
    intro h
    subst y
    exact (mem_erase.mp jL).1 (simple f q.symm)
  obtain ⟨one,u⟩ := one_stroke m q
  have n : y ∉ points I {i} := by simp [u,yz,f.ne.symm]
  obtain ⟨b,v⟩ := append_tip m one f n
  let B : Finset E := insert j {i}
  have meet (k : E) (hk : k ∈ B) : I t k := by
    rcases mem_insert.mp hk with rfl|a
    · exact f.left
    rw [mem_singleton.mp a]
    exact q.right
  have dis : Disjoint A B := disjoint_left.mpr
    (fun k ka kb => out (on_support ka (meet k kb)))
  have sub : B ⊆ L := insert_subset (mem_erase.mp jL).2 (singleton_subset_iff.mpr hi)
  have sep (p : P) (pb : p ∈ points I B) (pa : p ∈ points I A) : p = z ∨ p = y := by
    change p ∈ points I (insert j {i}) at pb
    rw [v,u,mem_insert,mem_insert,mem_singleton] at pb
    rcases pb with rfl|rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
    exact (out pa).elim
  have eB : e ∉ B := fun h => off (on_support he (meet _ h))
  have jC : j ∉ C := fun h => off (on_support h f.left)
  have avoid : ∀ ⦃k⦄, k ∈ C.erase e → ¬ Edge I k x y :=
    fun _ hk g => yw (only hk g)
  obtain ⟨D,o,hD,nD,pts⟩ := a.turn m s b dis sub sep cy eB
    (mem_insert_self _ _) f.right jC avoid
  refine ⟨D,o,hD,nD,card_lt_card ⟨?_,?_⟩⟩
  · rw [pts]
    exact subset_union_left
  intro l
  exact out (l (by rw [pts]; exact mem_union_right _ (on_support
    (mem_insert_self _ _) f.left)))

end Rooted

variable (m : Mesh I) (simple : Separate I) (s : Socket I C L r)
    (he : e ∈ C) (d : Edge I e r x)

def can_trim (I : P → E → Prop) (L A : Finset E) (z : P) :=
  ∀ ⦃i y⦄, i ∈ L → Edge I i z y → y ∈ points I A

include m s he d in
lemma start_rooted : Rooted I C L (C.erase e) e r x := by
  obtain ⟨p,h⟩ := cut_ring m s.ring he d
  exact ⟨p,(erase_subset _ _).trans s.sub,h.ge,notMem_erase _ _,on_support he d.right⟩

include m simple s he d in
lemma turn_once (ordinary : x ∉ terminals I L) :
    ∃ A z, Rooted I C L A e r z ∧ z ≠ x := by
  have a := start_rooted m s he d
  have hx := on_support he d.right
  obtain ⟨i,ni,ix⟩ := (full_or_gap m x C).resolve_left (by rw [s.ring.two hx]; decide)
  have il : i ∈ L := by
    by_contra n
    exact ordinary (s.terminal_of_gap m hx ix n)
  obtain ⟨y,q⟩ := other m ix
  by_cases cy : y ∈ points I C
  · obtain ⟨b,t⟩ := one_stroke m q
    have l : Disjoint (C.erase e) {i} := disjoint_singleton_right.mpr
      fun u => ni (mem_of_mem_erase u)
    have sep (p : P) (pb : p ∈ points I {i}) (_ : p ∈ points I (C.erase e)) :
        p = x ∨ p = y := by simpa [t] using pb
    have eB : e ∉ ({i} : Finset E) := fun h => ni ((mem_singleton.mp h) ▸ he)
    have avoid : ∀ ⦃j⦄, j ∈ C.erase e → ¬ Edge I j x y :=
      fun _ h g => ni (simple g q ▸ mem_of_mem_erase h)
    obtain ⟨A,z,ra,nz,_⟩ := a.turn m s b l (singleton_subset_iff.mpr il) sep cy eB
      (mem_singleton_self _) q.right ni avoid
    exact ⟨A,z,ra,nz⟩
  obtain ⟨A,z,ra,nz,_⟩ := a.activate m s he d simple il q
    (fun h => cy (points_mono I (erase_subset _ _) h))
  exact ⟨A,z,ra,nz⟩

include m simple s he d in
/-- Some path through the ring has a free end distinct from the original broken
edge's other end. Every neighbor of the free end is already active. -/
theorem ready (ordinary : x ∉ terminals I L) :
    ∃ A z, Rooted I C L A e r z ∧ z ≠ x ∧ can_trim I L A z := by
  let T := univ.filter fun A => ∃ z, Rooted I C L A e r z ∧ z ≠ x
  obtain ⟨B,h⟩ := turn_once m simple s he d ordinary
  obtain ⟨A,u,best⟩ := T.exists_max_image (fun b => (points I b).card)
    ⟨B,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨z,a,nz⟩ := (mem_filter.mp u).2
  refine ⟨A,z,a,nz,?_⟩
  intro i y il q
  by_contra n
  obtain ⟨D,w,ad,nw,lt⟩ := a.activate m s he d simple il q n
  exact (not_lt.mpr (best D (mem_filter.mpr ⟨mem_univ _,w,ad,nw⟩))) lt





end
end Gillibert.Line.Signal
end

section
/-! A short ordinary interval between terminals always permits a terminal path
when this bound holds everywhere, including rings with tripod links. -/
namespace Gillibert.Line.Signal
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C L : Finset E}
variable {e i j : E} {r x y z p t w : P}

def NoAnswer (I : P → E → Prop) (L : Finset E) (r : P) :=
  ∀ ⦃A z⦄, ¬ Answer I L A r z

/-- An interval between consecutive terminals contains at most two ordinary sites. -/
def Short (I : P → E → Prop) (C L : Finset E) :=
  ∀ z ∈ points I C, z ∉ terminals I L → ∃ i ∈ C, ∃ t ∈ terminals I L, Edge I i z t

variable (m : Mesh I) (simple : Separate I) (s : Socket I C L r)
    (he : e ∈ C) (d : Edge I e r x) (no : NoAnswer I L r)

include m s in
lemma ring_hits : L ⊆ covered I C := by
  intro i hi
  obtain ⟨p,q,n,b⟩ := tips_pair m i
  have a : Edge I i p q := ⟨(b _).mpr (.inl rfl),(b _).mpr (.inr rfl),n⟩
  by_cases c : p ∈ points I C
  · exact seen.mpr ⟨p,c,a.left⟩
  exact seen.mpr ⟨q,(s.off p (on_support hi a.left) c).2 i q a,a.right⟩

namespace Rooted
variable (a : Rooted I C L A e r z)

include m s a in
lemma hits : L ⊆ covered I A := by
  intro i hi
  obtain ⟨p,c,b⟩ := seen.mp (ring_hits m s hi)
  exact seen.mpr ⟨p,a.active c,b⟩

include m s a in
lemma answer (t : z ∈ terminals I L) : Answer I L A r z :=
  ⟨a.path,a.sub,t,s.on_ring.trans a.active,a.hits m s⟩

include m s a in
lemma end_at_predecessor (safe : can_trim I L A z) (ordinary : z ∉ terminals I L)
    (u : i ∈ A) (q : Edge I i z t) (terminal : t ∈ terminals I L) (n : r ≠ t) :
    Answer I L (A.erase i) r t := by
  obtain ⟨path,keep⟩ := trim m a.path u q n
  refine ⟨path,(erase_subset _ _).trans a.sub,terminal,?_,?_⟩
  · rw [keep]
    intro p hp
    exact mem_erase.mpr ⟨fun pz => ordinary (pz ▸ hp),a.active (s.on_ring hp)⟩
  intro j hj
  obtain ⟨p,c,b⟩ := seen.mp (a.hits m s hj)
  by_cases pz : p = z
  · subst p
    obtain ⟨y,k⟩ := other m b
    exact seen.mpr ⟨y,by rw [keep];exact mem_erase.mpr ⟨k.ne.symm,safe hj k⟩,k.right⟩
  exact seen.mpr ⟨p,by rw [keep];exact mem_erase.mpr ⟨pz,c⟩,b⟩

include m s he d no a in
lemma not_near (nz : z ≠ x) (safe : can_trim I L A z)
    (u : i ∈ L) (q : Edge I i z t) : t ∉ terminals I L := by
  intro terminal
  have lt := is_terminal.mp terminal
  have ordinary : z ∉ terminals I L := fun ht => no (a.answer m s ht)
  by_cases rt : r = t
  · subst t
    have ne : i ≠ e := by
      intro h
      subst i
      exact (d.ends m q.left).elim q.ne nz
    have two : degree I (insert e A) r = 2 := by
      rw [degree_add a.open_end,if_pos d.left,a.path.first]
    have use : i ∈ A := (mem_insert.mp
      (at_two (insert_subset (s.sub he) a.sub) two lt u q.right)).resolve_left ne
    exact no_end_edge a.path (a.active (on_support he d.right)) d.ne.symm nz.symm
      use q.symm (fun _ h => q.symm.ends m h)
  have two := a.path.two (safe u q) (Ne.symm rt) q.ne.symm
  have use := at_two a.sub two lt u q.right
  exact no (a.end_at_predecessor m s safe ordinary use q terminal rt)

end Rooted

include m simple s he d no in
/-- Each chosen direction out of the root yields a path whose exposed tip can be
removed and has no terminal neighbor, unless there is already a terminal path. -/
theorem deep_end : ∃ A z, Rooted I C L A e r z ∧ z ≠ x ∧ can_trim I L A z ∧
    z ∉ terminals I L ∧ ∀ ⦃i t⦄, i ∈ L → Edge I i z t → t ∉ terminals I L := by
  have ordinary : x ∉ terminals I L :=
    fun ht => no ((start_rooted m s he d).answer m s ht)
  obtain ⟨A,z,a,nz,u⟩ := ready m simple s he d ordinary
  exact ⟨A,z,a,nz,u,fun ht => no (a.answer m s ht),fun _ _ h g =>
    a.not_near m s he d no nz u h g⟩

include m simple s in
theorem answer_short (short : Short I C L) : ∃ A z, Answer I L A r z := by
  by_contra! h
  obtain ⟨e,he,b⟩ := Harbor.witness (s.on_ring s.root)
  obtain ⟨x,d⟩ := other m b
  obtain ⟨_,z,a,_,_,n,t⟩ := deep_end m simple s he d (fun _ _ => h _ _)
  obtain ⟨i,u,p,v,q⟩ := short z a.end_ring n
  exact t (s.sub u) q v



end
end Gillibert.Line.Signal
end

section
/-! The local path extension forced by girth eight. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

omit [Fintype P] in
lemma few_even_edges (girth : AtLeast I 8) (nem : A.Nonempty)
    (flat : ∀ p, degree I A p = 0 ∨ degree I A p = 2) : 8 ≤ A.card := by
  let V : Vectors E := fun i => if i ∈ A then 1 else 0
  have off : ∀ i ∉ A, V i = 0 := fun _ h => if_neg h
  have on : ∀ i ∈ A, V i = 1 := fun _ h => if_pos h
  have zero : checks I V = 0 := by
    funext p
    have eq : ∑ i ∈ part I A p, V i = ∑ _ ∈ part I A p, (1 : F) :=
      sum_congr rfl fun _ h => on _ (mem_part.mp h).1
    rw [local_checks I A off,eq,sum_const]
    change degree I A p • (1 : F) = 0
    rcases flat p with h|h
    · rw [h,zero_smul]
    rw [h,two_smul,twice]
  have ne : V ≠ 0 := by
    obtain ⟨i,hi⟩ := nem
    intro eq
    exact one_ne_zero ((on _ hi).symm.trans (congrFun eq i))
  refine (girth V zero ne).trans (card_le_card ?_)
  intro i hi
  by_contra n
  exact one_ne_zero ((mem_filter.mp hi).2.symm.trans (off _ n))

lemma Stroke.long_return (a : Stroke I A x y) (m : Mesh I) (girth : AtLeast I 8)
    (d : Edge I e x y) (n : e ∉ A) : 7 ≤ A.card := by
  have flat (p : P) : degree I (insert e A) p = 0 ∨ degree I (insert e A) p = 2 := by
    rw [degree_add n]
    by_cases h : I p e
    · rw [if_pos h]
      rcases d.ends m h with rfl|rfl
      · right
        rw [a.first]
      right
      rw [a.last]
    rw [if_neg h,add_zero]
    exact a.mid p (fun px => h (px ▸ d.left)) (fun py => h (py ▸ d.right))
  have := few_even_edges girth (insert_nonempty _ _) flat
  rw [card_insert_of_notMem n] at this
  omega

/-- A path of at most n edges, ending with edge e. -/
def Track (I : P → E → Prop) (n : ℕ) (x y : P) (e : E) :=
  ∃ A : Finset E, Stroke I A x y ∧ e ∈ A ∧ I y e ∧ A.card ≤ n

lemma begin_track (m : Mesh I) (d : Edge I e x y) : Track I 1 x y e :=
  ⟨{e},(one_stroke m d).1,mem_singleton_self _,d.right,by simp⟩

variable {n : ℕ}

omit [Fintype E] in
lemma Track.ne (a : Track I n x y e) : x ≠ y := by
  obtain ⟨_,s,_⟩ := a
  exact s.ne

lemma Track.extend (a : Track I n x y e) (m : Mesh I) (girth : AtLeast I 8)
    (d : Edge I i y z) (ne : i ≠ e) (small : n < 7 := by decide) :
    Track I (n+1) x z i := by
  obtain ⟨A,s,h,q,u⟩ := a
  have ni : i ∉ A := fun k => ne (at_leaf s.last h q k d.left)
  have out : z ∉ points I A := by
    intro act
    obtain ⟨B,sub,b⟩ := stroke_of_same m (same_of_conn s.link s.right act) d.ne
    have le := b.long_return m girth d (fun k => ni (sub k))
    have := card_le_card sub
    omega
  exact ⟨_,(append_tip m s d out).1,mem_insert_self _ _,d.right,
    (card_insert_le _ _).trans (Nat.add_le_add_right u _)⟩

lemma Track.far (a : Track I n x y e) (m : Mesh I) (girth : AtLeast I 8)
    (avoid : ¬ I x e) (d : Edge I i y z) (small : n < 7 := by decide) : z ≠ x := by
  intro eq
  subst z
  exact (a.extend m girth d (fun h => avoid (h ▸ d.right)) small).ne rfl



end
end Gillibert.Harbor
end

section
/-! Local paths whose omitted ordinary positions form an independent set. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

/-- A site outside the terminal set and away from every terminal. -/
def Deep (I : P → E → Prop) (L : Finset E) (x : P) :=
  x ∉ terminals I L ∧ ∀ ⦃i y⦄, i ∈ L → Edge I i x y → y ∉ terminals I L

/-- At most three ordinary positions occur between consecutive terminals. -/
def Three (I : P → E → Prop) (C L : Finset E) :=
  ∀ ⦃i x y⦄, i ∈ C → Edge I i x y → Deep I L x → ¬ Deep I L y

/-- A terminal answer that avoids a specified edge at the root. -/
def Escape (I : P → E → Prop) (L : Finset E) (e : E) (r : P) :=
  ∃ A z, Answer I L A r z ∧ e ∉ A

/-- A hypothetical counterexample on a ring with no tripod centers. -/
structure Rim (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop where
  mesh : Mesh I
  girth : AtLeast I 8
  sock : Socket I C L r
  short : Three I C L
  pure : points I L ⊆ points I C
  he : e ∈ C
  cut : Edge I e r x
  no : ¬ Escape I L e r

structure Route (I : P → E → Prop) (L A : Finset E) (e : E) (r z : P) : Prop where
  path : Stroke I A r z
  sub : A ⊆ L
  keep : terminals I L ⊆ points I A
  hits : L ⊆ covered I A
  gap : e ∉ A

namespace Rim
variable (h : Rim I C L e r x)
include h

lemma sep : Separate I := separate_of_girth h.mesh (by decide : 3 ≤ 8) h.girth

lemma ordinary (a : i ∈ L) (n : i ∉ C) (q : I p i) : p ∉ terminals I L :=
  fun hp => n (at_two h.sock.sub (h.sock.ring.two (h.sock.on_ring hp))
    (is_terminal.mp hp) a q)

lemma mate (pc : p ∈ points I C) (np : p ∉ terminals I L) :
    ∃ i ∈ L, i ∉ C ∧ ∃ q, Edge I i p q := by
  obtain ⟨i,n,g⟩ := (full_or_gap h.mesh p C).resolve_left
    (by rw [h.sock.ring.two pc]; decide)
  exact ⟨i,by_contradiction fun a => np (h.sock.terminal_of_gap h.mesh pc g a),
    n,other h.mesh g⟩

lemma free (a : Route I L A e r z) : z ∉ terminals I L :=
  fun hz => h.no ⟨_,_,⟨a.path,a.sub,hz,a.keep,a.hits⟩,a.gap⟩

lemma forced (a : Route I L A e r z) (u : i ∈ L) (q : I t i)
    (ht : t ∈ terminals I L) (n : i ≠ e) : i ∈ A := by
  by_cases tr : t = r
  · subst t
    have two : degree I (insert e A) r = 2 := by
      rw [degree_add a.gap,if_pos h.cut.left,a.path.first]
    exact (mem_insert.mp (at_two (insert_subset (h.sock.sub h.he) a.sub) two
      (is_terminal.mp ht) u q)).resolve_left n
  exact at_two a.sub (a.path.two (a.keep ht) tr (fun tz => h.free a (tz ▸ ht)))
    (is_terminal.mp ht) u q

lemma shrink (a : Route I L A e r z) (safe : can_trim I L A z)
    (u : i ∈ A) (q : Edge I i z t) :
    Route I L (A.erase i) e r t ∧ points I (A.erase i) = (points I A).erase z := by
  obtain ⟨p,hp,tp⟩ := h.sock.another
  have rt : r ≠ t := by
    intro eq
    subst t
    exact no_end_edge a.path (a.keep hp) tp (fun pz => h.free a (pz ▸ hp)) u
      q.symm (fun _ l => q.symm.ends h.mesh l)
  obtain ⟨path,keep⟩ := trim h.mesh a.path u q rt
  refine ⟨⟨path,(erase_subset _ _).trans a.sub,?_,?_,fun v => a.gap (mem_of_mem_erase v)⟩,keep⟩
  · rw [keep]
    intro y hy
    exact mem_erase.mpr ⟨fun yz => h.free a (yz ▸ hy),a.keep hy⟩
  intro j hj
  obtain ⟨y,c,b⟩ := seen.mp (a.hits hj)
  by_cases yz : y = z
  · subst y
    obtain ⟨w,k⟩ := other h.mesh b
    exact seen.mpr ⟨w,by rw [keep];exact mem_erase.mpr ⟨k.ne.symm,safe hj k⟩,k.right⟩
  exact seen.mpr ⟨y,by rw [keep];exact mem_erase.mpr ⟨yz,c⟩,b⟩

lemma deep (a : Route I L A e r z) (safe : can_trim I L A z) (nz : z ≠ x) :
    Deep I L z := by
  refine ⟨h.free a,?_⟩
  intro i t u q ht
  have n : i ≠ e := by
    intro eq
    subst i
    exact (h.cut.ends h.mesh q.left).elim a.path.ne.symm nz
  have use := h.forced a u q.right ht n
  exact h.free (h.shrink a safe use q).1 ht

lemma start : Route I L (C.erase e) e r x ∧ points I C ⊆ points I (C.erase e) := by
  have b := start_rooted h.mesh h.sock h.he h.cut
  exact ⟨⟨b.path,b.sub,h.sock.on_ring.trans b.active,b.hits h.mesh h.sock,b.open_end⟩,b.active⟩

lemma safe (full : points I C ⊆ points I A) : can_trim I L A z :=
  fun _ _ u q => full (h.pure (on_support u q.right))

end Rim



end
end Gillibert.Harbor
end

section
/-! Initial opening, single-edge rotations and the constraints preserved while
increasing the number of selected chords. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

lemma Rim.spin (h : Rim I C L e r x) (a : Route I L A e r z)
    (u : i ∈ L) (n : i ∉ A) (q : Edge I i z y) (act : y ∈ points I A) (ne : i ≠ e) :
    ∃ j ∈ A, ∃ w, Edge I j y w ∧ Route I L ((insert i A).erase j) e r w ∧
       points I ((insert i A).erase j) = points I A := by
  have ry : r ≠ y := by
    intro eq
    subst y
    exact n (h.forced a u q.right h.sock.root ne)
  obtain ⟨b,t⟩ := one_stroke h.mesh q
  have sep (p : P) (pb : p ∈ points I {i}) (_ : p ∈ points I A) :
      p = z ∨ p = y := by simpa [t] using pb
  obtain ⟨j,hj,w,d,p,k⟩ := pivot h.mesh a.path b (disjoint_singleton_right.mpr n) act ry sep
  rw [union_singleton] at p k
  rw [t,union_eq_left.mpr (insert_subset a.path.right (singleton_subset_iff.mpr act))] at k
  refine ⟨j,hj,w,d,⟨p,(erase_subset _ _).trans (insert_subset u a.sub),?_,?_,?_⟩,k⟩
  · rw [k]
    exact a.keep
  · intro l hl
    obtain ⟨p,c,b⟩ := seen.mp (a.hits hl)
    exact seen.mpr ⟨p,k.symm ▸ c,b⟩
  intro l
  exact (mem_insert.mp (mem_of_mem_erase l)).elim ne.symm a.gap

/-- The selected support has no pair of adjacent deep sites. -/
def Clean (I : P → E → Prop) (L A : Finset E) :=
  ∀ ⦃j x y⦄, j ∈ A → Edge I j x y → Deep I L x → ¬ Deep I L y

/-- Except for the initial cut, every missing ring edge has a deep end. -/
def Lost (I : P → E → Prop) (C L A : Finset E) (e : E) :=
  ∀ ⦃j x y⦄, j ∈ C → j ∉ A → j ≠ e → Edge I j x y → ¬ Deep I L x → Deep I L y

/-- The first chord and the detached edge opposite it. -/
structure Ridge (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P)
    (f : E) (b : P) (g : E) (v : P) : Prop extends Rim I C L e r x where
  fl : f ∈ L
  fc : f ∉ C
  spoke : Edge I f x b
  gc : g ∈ C
  side : Edge I g b v
  dv : Deep I L v

structure Opening (I : P → E → Prop) (C L A : Finset E) (e : E) (r z : P)
    (f g : E) : Prop extends Route I L A e r z where
  full : points I C ⊆ points I A
  used : f ∈ A
  missed : g ∉ A
  clean : Clean I L A
  lost : Lost I C L A e
  deep : Deep I L z

lemma other_endpoint {i : E} (m : Mesh I) {a b c d : P}
    (l : Edge I i a b) (h : Edge I i c d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  rcases l.ends m h.left with rfl|rfl
  · exact .inl ⟨rfl,(l.ends m h.right).resolve_left h.ne.symm⟩
  exact .inr ⟨rfl,(l.ends m h.right).resolve_right h.ne.symm⟩

lemma Rim.initial (h : Rim I C L e r x) :
    ∃ f b g v A, Ridge I C L e r x f b g v ∧ Opening I C L A e r v f g := by
  obtain ⟨a,full⟩ := h.start
  obtain ⟨f,fl,fc,b,q⟩ := h.mate (on_support h.he h.cut.right) (h.free a)
  have miss : f ∉ C.erase e := fun l => fc (mem_of_mem_erase l)
  have act := full (h.pure (on_support fl q.right))
  obtain ⟨g,ga,v,d,p,k⟩ := h.spin a fl miss q act (fun u => fc (u ▸ h.he))
  have gc := mem_of_mem_erase ga
  have fg : f ≠ g := fun eq => fc (eq ▸ gc)
  have all := full.trans k.ge
  have vx : v ≠ x := by
    intro eq
    subst v
    exact fg (h.sep q d.symm)
  have dv := h.deep p (h.safe all) vx
  refine ⟨f,b,g,v,_,⟨h,fl,fc,q,gc,d,dv⟩,⟨p,all,mem_erase.mpr
    ⟨fg,mem_insert_self _ _⟩,notMem_erase _ _,?_,?_,dv⟩⟩
  · intro j u w jA edge du dw
    rcases mem_insert.mp (mem_of_mem_erase jA) with rfl|t
    · exact (q.ends h.mesh edge.left).elim (fun eq =>
        du.2 (h.sock.sub h.he) (eq ▸ h.cut.symm) h.sock.root)
        (fun eq => h.short gc d (eq ▸ du) dv)
    exact h.short (mem_of_mem_erase t) edge du dw
  intro j u w jc ja je edge nu
  have jg : j = g := by
    by_contra n
    exact ja (mem_erase.mpr ⟨n,mem_insert_of_mem (mem_erase.mpr ⟨je,jc⟩)⟩)
  subst j
  rcases other_endpoint h.mesh d edge with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact dv
  exact (nu dv).elim



end
end Gillibert.Harbor
end

section
/-! The basic path operations in any hypothetical failure of a prescribed opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

structure Impasse (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop where
  mesh : Mesh I
  girth : AtLeast I 8
  sock : Socket I C L r
  he : e ∈ C
  cut : Edge I e r x
  no : ¬ Escape I L e r

namespace Impasse
variable (h : Impasse I C L e r x)
include h

lemma sep : Separate I := separate_of_girth h.mesh (by decide : 3 ≤ 8) h.girth

lemma ordinary (a : i ∈ L) (n : i ∉ C) (q : I p i) : p ∉ terminals I L :=
  fun hp => n (at_two h.sock.sub (h.sock.ring.two (h.sock.on_ring hp))
    (is_terminal.mp hp) a q)

lemma mate (pc : p ∈ points I C) (np : p ∉ terminals I L) :
    ∃ i ∈ L, i ∉ C ∧ ∃ q, Edge I i p q := by
  obtain ⟨i,n,g⟩ := (full_or_gap h.mesh p C).resolve_left
    (by rw [h.sock.ring.two pc]; decide)
  exact ⟨i,by_contradiction fun a => np (h.sock.terminal_of_gap h.mesh pc g a),
    n,other h.mesh g⟩

lemma free (a : Route I L A e r z) : z ∉ terminals I L :=
  fun hz => h.no ⟨_,_,⟨a.path,a.sub,hz,a.keep,a.hits⟩,a.gap⟩

lemma forced (a : Route I L A e r z) (u : i ∈ L) (q : I t i)
    (ht : t ∈ terminals I L) (n : i ≠ e) : i ∈ A := by
  by_cases tr : t = r
  · subst t
    have two : degree I (insert e A) r = 2 := by
      rw [degree_add a.gap,if_pos h.cut.left,a.path.first]
    exact (mem_insert.mp (at_two (insert_subset (h.sock.sub h.he) a.sub) two
      (is_terminal.mp ht) u q)).resolve_left n
  exact at_two a.sub (a.path.two (a.keep ht) tr (fun tz => h.free a (tz ▸ ht)))
    (is_terminal.mp ht) u q

lemma shrink (a : Route I L A e r z) (safe : can_trim I L A z)
    (u : i ∈ A) (q : Edge I i z t) :
    Route I L (A.erase i) e r t ∧ points I (A.erase i) = (points I A).erase z := by
  obtain ⟨p,hp,tp⟩ := h.sock.another
  have rt : r ≠ t := by
    intro eq
    subst t
    exact no_end_edge a.path (a.keep hp) tp (fun pz => h.free a (pz ▸ hp)) u
      q.symm (fun _ l => q.symm.ends h.mesh l)
  obtain ⟨path,keep⟩ := trim h.mesh a.path u q rt
  refine ⟨⟨path,(erase_subset _ _).trans a.sub,?_,?_,fun v => a.gap (mem_of_mem_erase v)⟩,keep⟩
  · rw [keep]
    intro y hy
    exact mem_erase.mpr ⟨fun yz => h.free a (yz ▸ hy),a.keep hy⟩
  intro j hj
  obtain ⟨y,c,b⟩ := seen.mp (a.hits hj)
  by_cases yz : y = z
  · subst y
    obtain ⟨w,k⟩ := other h.mesh b
    exact seen.mpr ⟨w,by rw [keep];exact mem_erase.mpr ⟨k.ne.symm,safe hj k⟩,k.right⟩
  exact seen.mpr ⟨y,by rw [keep];exact mem_erase.mpr ⟨yz,c⟩,b⟩

lemma deep (a : Route I L A e r z) (safe : can_trim I L A z) (nz : z ≠ x) :
    Deep I L z := by
  refine ⟨h.free a,?_⟩
  intro i t u q ht
  have n : i ≠ e := by
    intro eq
    subst i
    exact (h.cut.ends h.mesh q.left).elim a.path.ne.symm nz
  have use := h.forced a u q.right ht n
  exact h.free (h.shrink a safe use q).1 ht

lemma start : Route I L (C.erase e) e r x ∧ points I C ⊆ points I (C.erase e) := by
  have b := start_rooted h.mesh h.sock h.he h.cut
  exact ⟨⟨b.path,b.sub,h.sock.on_ring.trans b.active,b.hits h.mesh h.sock,b.open_end⟩,b.active⟩

lemma spin (a : Route I L A e r z)
    (u : i ∈ L) (n : i ∉ A) (q : Edge I i z y) (act : y ∈ points I A) (ne : i ≠ e) :
    ∃ j ∈ A, ∃ w, Edge I j y w ∧ Route I L ((insert i A).erase j) e r w ∧
       points I ((insert i A).erase j) = points I A := by
  have ry : r ≠ y := by
    intro eq
    subst y
    exact n (h.forced a u q.right h.sock.root ne)
  obtain ⟨b,t⟩ := one_stroke h.mesh q
  have sep (p : P) (pb : p ∈ points I {i}) (_ : p ∈ points I A) :
      p = z ∨ p = y := by simpa [t] using pb
  obtain ⟨j,hj,w,d,p,k⟩ := pivot h.mesh a.path b (disjoint_singleton_right.mpr n) act ry sep
  rw [union_singleton] at p k
  rw [t,union_eq_left.mpr (insert_subset a.path.right (singleton_subset_iff.mpr act))] at k
  refine ⟨j,hj,w,d,⟨p,(erase_subset _ _).trans (insert_subset u a.sub),?_,?_,?_⟩,k⟩
  · rw [k]
    exact a.keep
  · intro l hl
    obtain ⟨p,c,b⟩ := seen.mp (a.hits hl)
    exact seen.mpr ⟨p,k.symm ▸ c,b⟩
  intro l
  exact (mem_insert.mp (mem_of_mem_erase l)).elim ne.symm a.gap


lemma attach (a : Route I L A e r z) (u : i ∈ L) (q : Edge I i z y)
    (out : y ∉ points I A) :
    Route I L (insert i A) e r y ∧ points I (insert i A) = insert y (points I A) := by
  obtain ⟨s,t⟩ := append_tip h.mesh a.path q out
  have sub : A ⊆ insert i A := subset_insert i A
  refine ⟨⟨s,insert_subset u a.sub,a.keep.trans (points_mono I sub),?_,?_⟩,t⟩
  · intro l hl
    obtain ⟨w,f,b⟩ := seen.mp (a.hits hl)
    exact seen.mpr ⟨w,(points_mono I sub) f,b⟩
  intro l
  have ie := (mem_insert.mp l).resolve_right a.gap
  subst i
  exact (h.cut.ends h.mesh q.left).elim a.path.ne.symm (fun eq =>
    out ((h.cut.ends h.mesh q.right).elim (fun yr => yr ▸ a.path.left)
      (fun yx => (q.ne (eq.trans yx.symm)).elim)))

end Impasse



end
end Gillibert.Harbor
end

section
/-! A rooted path has a first encounter with any specified set of its vertices. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}


omit [Fintype P] [Fintype E] in
lemma local_force (s : A ⊆ B) (d : degree I A p = degree I B p)
    (hi : i ∈ B) (hp : I p i) : i ∈ A := by
  have eq : part I A p = part I B p :=
    eq_of_subset_of_card_le (filter_subset_filter _ s) (le_of_eq d.symm)
  exact (mem_part.mp (eq.symm ▸ (mem_part.mpr ⟨hi,hp⟩ : i ∈ part I B p))).1

lemma Stroke.unique (m : Mesh I) (h : Stroke I A r t) (k : Stroke I B r t) (s : A ⊆ B) : A = B := by
  have eq (p : P) (a : p ∈ points I A) : degree I A p = degree I B p := by
    by_cases pr : p = r
    · exact pr.symm ▸ (h.first.trans k.first.symm)
    by_cases pt : p = t
    · exact pt.symm ▸ (h.last.trans k.last.symm)
    exact (h.two a pr pt).trans (k.two (points_mono I s a) pr pt).symm
  let f : P → Bit := fun y => if y ∈ points I A then 1 else 0
  have fc : ConstantOn I B f := by
    intro i hi x y hx hy
    by_cases a : x ∈ points I A
    · exact (if_pos a).trans (if_pos (on_support (local_force s (eq x a) hi hx) hy)).symm
    have b : y ∉ points I A := fun u => a (on_support (local_force s (eq y u) hi hy) hx)
    exact (if_neg a).trans (if_neg b).symm
  refine Subset.antisymm s ?_
  intro i hi
  obtain ⟨x,_,_,all⟩ := tips_pair m i
  have hx : I x i := (all x).mpr (.inl rfl)
  have ax : x ∈ points I A := by
    have e := k.link f fc _ k.left x (on_support hi hx)
    by_contra no
    exact one_ne_zero ((if_pos h.left).symm.trans (e.trans (if_neg no)))
  exact local_force s (eq x ax) hi hx

omit [Fintype E] in
lemma Stroke.reversed (h : Stroke I A r z) : Stroke I A z r :=
  ⟨h.link,h.ne.symm,h.last,h.first,fun p a b => h.mid p b a⟩

lemma first_site (m : Mesh I) (h : Stroke I A r z)
    (U : Finset P) (nr : r ∉ U) (touch : ∃ t ∈ U, t ∈ points I A) :
    ∃ B ⊆ A, ∃ t ∈ U, Stroke I B r t ∧ ∀ u ∈ U, u ∈ points I B → u = t := by
  let S := (A.powerset).filter fun B => ∃ t ∈ U, Stroke I B r t
  have hs : S.Nonempty := by
    obtain ⟨t,tm,ta⟩ := touch
    obtain ⟨B,s,b⟩ := stroke_of_same m (same_of_conn h.link h.left ta)
      (by rintro rfl; exact nr tm)
    exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr s,t,tm,b⟩⟩
  obtain ⟨B,q,small⟩ := exists_min_image S Finset.card hs
  obtain ⟨sub,t,tm,b⟩ := mem_filter.mp q
  refine ⟨B,mem_powerset.mp sub,t,tm,b,?_⟩
  intro u um ua
  by_contra ut
  obtain ⟨D,s,l,d⟩ := b.reversed.strict m ua ut (by rintro rfl;exact nr um)
  exact Nat.not_le.mpr l (small D (mem_filter.mpr
    ⟨mem_powerset.mpr (s.trans (mem_powerset.mp sub)),u,um,d⟩))



end
end Gillibert.Harbor
end

section
/-! Rotations along an alternating circuit of exposed contacts. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}


/-- The two sites of a slot belong to distinct cores. -/
structure Turns (I : P → E → Prop) (r : P) (J : U → V → Prop)
    (R : Finset V) (core : U → P) (wire : U → V → E)
    (live : Finset E → U → Prop) : Prop where
  ambient : Mesh I
  mesh : Mesh J
  inject : Function.Injective core
  sep : ∀ a, r ≠ core a
  meet : ∀ ⦃a s⦄, J a s → I (core a) (wire a s)
  unique : ∀ ⦃a s c l⦄, J a s → J c l → wire a s = wire c l → s = l
  path : ∀ ⦃A a⦄, live A a → Stroke I A r (core a)
  spin : ∀ ⦃A a c s⦄, live A a → s ∈ R → Edge J s a c → wire c s ∈ A →
    ∃ B, live B c ∧ A.erase (wire c s) ⊆ B ∧ points I B = points I A
  trade : ∀ ⦃A a c s⦄, live A a → s ∈ R → Edge J s a c → wire a s ∈ A →
    core c ∉ points I A →
    ∃ B, live B c ∧ A.erase (wire a s) ⊆ B ∧ points I B ⊆ insert (core c) (points I A)

/-- A route along the circuit toward the first occupied core on a rooted path.
The prefix D is kept unchanged throughout. -/
structure Approach (I : P → E → Prop) (J : U → V → Prop) (R : Finset V) (H : Finset U)
    (core : U → P) (wire : U → V → E)
    (D A : Finset E) (K : Finset V) (a q : U) : Prop where
  keep : D ⊆ A
  way : Stroke J K q a
  inside : K ⊆ R
  bare : a ∉ H
  chosen : q ∈ H
  split : ∀ ⦃s u v⦄, s ∈ K → Edge J s u v → (u ∈ H ↔ v ∉ H)
  free : ∀ ⦃s u⦄, s ∈ K → u ∈ H → J u s → wire u s ∈ A ∧ wire u s ∉ D
  out : ∀ ⦃u⦄, u ∈ points J K → u ∉ H → u ≠ a → core u ∉ points I A

namespace Turns
variable (m : Turns I r J R core wire live)
include m

lemma approach {A : Finset E} {a : U} {K : Finset V} (p : live A a) (pr : Stroke I D r (core q))
    (h : Approach I J R H core wire D A K a q) : False := by
  obtain ⟨s,sk,sa⟩ := Harbor.witness h.way.right
  obtain ⟨c,sc⟩ := other m.mesh sa
  have hc : c ∈ H := (h.split sk sc.symm).mpr h.bare
  obtain ⟨ca,cd⟩ := h.free sk hc sc.right
  obtain ⟨B,pb,ab,pts⟩ := m.spin p (h.inside sk) sc ca
  have db : D ⊆ B := fun i di => ab (mem_erase.mpr
    ⟨fun eq => cd (eq ▸ di),h.keep di⟩)
  by_cases cq : c = q
  · subst c
    have eq := Stroke.unique m.ambient pr (m.path pb) db
    have anew : core a ∈ points I D := eq.symm ▸ pts.symm ▸ (m.path p).right
    have a1 := degree_mono I h.keep (core a)
    rw [pr.two anew (m.sep a).symm (m.inject.ne sc.ne),(m.path p).last] at a1
    omega
  obtain ⟨w1,pm⟩ := trim m.mesh h.way sk sc (Ne.symm cq)
  obtain ⟨l,lk,lc⟩ := Harbor.witness w1.right
  obtain ⟨d,ld⟩ := other m.mesh lc
  have lk0 := mem_of_mem_erase lk
  have ls := (mem_erase.mp lk).1
  have hd : d ∉ H := (h.split lk0 ld).mp hc
  have dq : d ≠ q := by rintro rfl; exact hd h.chosen
  have ds := mem_erase.mp (pm ▸ on_support lk ld.right)
  have outd := h.out ds.2 hd ds.1
  obtain ⟨cl,dl⟩ := h.free lk0 hc lc
  have clb := ab (mem_erase.mpr ⟨fun e => ls (m.unique lc sc.right e),cl⟩)
  obtain ⟨C,pc,bc,ptc⟩ := m.trade pb (h.inside lk0) ld clb (pts ▸ outd)
  obtain ⟨w2,pm'⟩ := trim m.mesh w1 lk ld dq.symm
  have ss : (K.erase s).erase l ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have h2 : Approach I J R H core wire D C ((K.erase s).erase l) d q := by
    refine ⟨fun i di => bc (mem_erase.mpr ⟨fun eq => dl (eq ▸ di),db di⟩),
      w2,ss.trans h.inside,hd,h.chosen,fun _ _ _ it => h.split (ss it),?_,?_⟩
    · intro i u it um ui
      obtain ⟨ia,id⟩ := h.free (ss it) um ui
      obtain ⟨il,i'⟩ := mem_erase.mp it
      have is := (mem_erase.mp i').1
      refine ⟨bc (mem_erase.mpr ⟨fun e => il (m.unique ui lc e),
        ab (mem_erase.mpr ⟨fun e => is (m.unique ui sc.right e),ia⟩)⟩),id⟩
    intro u ut um ud ua
    have ub := (mem_insert.mp (ptc ua)).resolve_left (m.inject.ne ud)
    have u1 := mem_erase.mp (pm ▸ (points_mono J (erase_subset _ _) ut))
    exact h.out u1.2 um u1.1 (pts ▸ ub)
  exact approach pc pr h2
termination_by K.card
decreasing_by exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem sk)

end Turns



end
end Gillibert.Harbor
end

section
/-! No alternating circuit can be present at the tip of an admissible route. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}


theorem Turns.no_sweep (m : Turns I r J R core wire live)
    (p : live A a) (ring : Ring J R) (ta : a ∈ points J R) (tn : a ∉ H)
    (split : ∀ i ∈ R, ∀ u v, Edge J i u v → (u ∈ H ↔ v ∉ H))
    (use : ∀ i ∈ R, ∀ u ∈ H, J u i → wire u i ∈ A)
    (free : ∀ w ∈ points J R, w ∉ H → w ≠ a → core w ∉ points I A) : False := by
  let W := (H ∩ points J R).image core
  have nr : r ∉ W := by
    intro hr
    obtain ⟨u,_,eq⟩ := mem_image.mp hr
    exact m.sep u eq.symm
  have touch : ∃ t ∈ W, t ∈ points I A := by
    obtain ⟨i,ir,ia⟩ := Harbor.witness ta
    obtain ⟨u,ed⟩ := other m.mesh ia
    have hu := (split i ir u a ed.symm).mpr tn
    exact ⟨core u,mem_image.mpr ⟨u,mem_inter.mpr ⟨hu,on_support ir ed.right⟩,rfl⟩,
      on_support (use i ir u hu ed.right) (m.meet ed.right)⟩
  obtain ⟨D,s,z,zw,d,first⟩ := first_site m.ambient (m.path p) W nr touch
  obtain ⟨q,qw,rfl⟩ := mem_image.mp zw
  obtain ⟨qh,qr⟩ := mem_inter.mp qw
  obtain ⟨i,ir,iq,only⟩ :
      ∃ i ∈ R, J q i ∧ ∀ l ∈ R, J q l → wire q l ∈ D → l = i := by
    by_cases hit : ∃ i ∈ R, J q i ∧ wire q i ∈ D
    · obtain ⟨i,ir,iq,id⟩ := hit
      exact ⟨i,ir,iq,fun _ _ lq ld =>
        m.unique lq iq (at_leaf d.last id (m.meet iq) ld (m.meet lq))⟩
    obtain ⟨i,ir,iq⟩ := Harbor.witness qr
    exact ⟨i,ir,iq,fun _ lr lq ld => (hit ⟨_,lr,lq,ld⟩).elim⟩
  obtain ⟨b,ib⟩ := other m.mesh iq
  obtain ⟨openR,pts⟩ := cut_ring m.mesh ring ir ib
  obtain ⟨K,sub,way⟩ := stroke_of_same m.mesh
    (same_of_conn openR.link openR.left (pts ▸ ta)) (by rintro rfl;exact tn qh)
  have ss := sub.trans (erase_subset _ _)
  apply m.approach p d (H:=H) (K:=K)
  refine ⟨s,way,ss,tn,qh,fun _ _ _ l => split _ (ss l) _ _,?_,
    fun _ c => free _ (points_mono J ss c)⟩
  intro l u lk uh ul
  have lr := ss lk
  refine ⟨use l lr u uh ul,?_⟩
  intro ld
  have uw : core u ∈ W :=
    mem_image.mpr ⟨u,mem_inter.mpr ⟨uh,on_support lr ul⟩,rfl⟩
  have uq := m.inject (first _ uw (on_support ld (m.meet ul)))
  subst u
  exact (mem_erase.mp (sub lk)).1 (only l lr ul ld)



end
end Gillibert.Harbor
end

section
/-! The tip game on a trivalent graph with one fixed double slot. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}

/-- Set the sole owner of slot e to t. -/
def assign (O : D → B → Prop) (e : B) (t : D) : D → B → Prop :=
  fun p i => if i = e then p = t else O p i

/-- Drop t and restore u. -/
def exchange (A : Finset D) (t u : D) : Finset D := insert u (A.erase t)

/-- Slots that point to a given center. -/
def owned (O : D → B → Prop) (p : D) : Finset B := univ.filter (O p)

/-- The single exceptional slot x points at both ends. -/
structure Board (F : D → B → Prop) (x : B) (A : Finset D)
    (O : D → B → Prop) (t : D) : Prop where
  tip : t ∈ A
  here : ∀ ⦃p i⦄, O p i → F p i
  both : ∀ ⦃p⦄, F p x → O p x
  one : ∀ ⦃i p q⦄, Edge F i p q → i ≠ x → (O p i ↔ ¬O q i)
  count : ∀ p, (owned O p).card = if p = t then 1 else if p ∈ A then 2 else 0

/-- Candidate boards with no path to a terminal. -/
abbrev Positions (D B : Type) := Finset D → (D → B → Prop) → D → Prop

variable {V : Positions D B}

/-- Closure rules witnessed by the actual open paths. -/
structure Moves (F : D → B → Prop) (x : B) (V : Positions D B) : Prop where
  start : ∃ A O t, V A O t
  board : ∀ ⦃A O t⦄, V A O t → Board F x A O t
  pivot : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → ¬O t e →
    V A (assign O e t) u
  direct : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → O t e → u ∉ A →
    V (exchange A t u) (assign O e u) u
  via : ∀ ⦃A O t e p⦄, V A O t → Edge F e t p → O t e → e ≠ x → p ∈ A →
    ∃ c, c ≠ e ∧ O p c ∧ (c = x ∨
      ∃ j, Edge F c p j ∧ j ∉ A ∧ V (exchange A t j) (assign (assign O e p) c j) j)

/-- An alternating cycle exposed to two opposing sweeps. -/
def Sweeps (F : D → B → Prop) (x : B) (A : Finset D)
    (O : D → B → Prop) (t : D) : Prop :=
  ∃ (R : Finset B) (H : Finset D), Ring F R ∧ x ∉ R ∧ t ∈ points F R ∧ t ∉ H ∧
    (∀ i ∈ R, ∀ u v, Edge F i u v → (u ∈ H ↔ v ∉ H)) ∧
    (∀ i ∈ R, ∀ u ∈ H, F u i → O u i) ∧
    (∀ w ∈ points F R, w ∉ H → w ≠ t → w ∉ A)

/-- A rotation contradiction is being sought from this abstract game. -/
def Objective : Prop :=
  ∀ (D B : Type) [Fintype D] [Fintype B] (F : D → B → Prop) (x : B)
    (V : Positions D B), Mesh F → AtLeast F 4 → Moves F x V →
    ∃ A O t, V A O t ∧ Sweeps F x A O t

end
end Gillibert.Line.Signal.Bike
end

section
/-! A once-subdivided trivalent graph in a terminal socket. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}


/-- Core sites and slots, with each slot incident to its own terminal contact.
The x cut itself will be specified separately. -/
structure Grid (I : P → E → Prop) (L : Finset E) (J : U → V → Prop)
    (core : U → P) (slot : V → P) (wire : U → V → E) : Prop where
  ambient : Mesh I
  mesh : Mesh J
  girth : AtLeast J 4
  pin : Function.Injective core
  distinct : Function.Injective slot
  apart : ∀ a s, core a ≠ slot s
  link : ∀ ⦃a s⦄, J a s → wire a s ∈ L ∧ Edge I (wire a s) (core a) (slot s)
  spoke : ∀ s, ∃ i ∈ L, ∃ t ∈ terminals I L, Edge I i (slot s) t

/-- Reading off all contacts selected at the core positions. -/
def owners (J : U → V → Prop) (wire : U → V → E) (A : Finset E) :=
  fun a s => J a s ∧ wire a s ∈ A

/-- The active core positions. -/
def active (I : P → E → Prop) (core : U → P) (A : Finset E) :=
  univ.filter (fun a => core a ∈ points I A)

omit [Fintype E] in
lemma at_active : a ∈ active I core A ↔ core a ∈ points I A := by simp [active]

namespace Grid
variable (n : Grid I L J core slot wire)
include n

lemma wires (x : J a s) (y : J c l) (eq : wire a s = wire c l) :
    a = c ∧ s = l := by
  have f := (n.link x).2
  rw [eq] at f
  rcases other_endpoint n.ambient (n.link y).2 f with ⟨eq1,eq2⟩|⟨eq1,_⟩
  · exact ⟨n.pin eq1,n.distinct eq2⟩
  exact False.elim (n.apart _ _ eq1)

lemma row_eq (a : U) : (row J a).image (wire a) = row I (core a) := by
  have sub : (row J a).image (wire a) ⊆ row I (core a) := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (mem_row ..).mpr (n.link ((mem_row ..).mp hs)).2.left
  have eq : ((row J a).image (wire a)).card = 3 :=
    (card_image_of_injOn (fun _ x _ y eq =>
      (n.wires ((mem_row ..).mp x) ((mem_row ..).mp y) eq).2)).trans (n.mesh.three a)
  exact eq_of_subset_of_card_le sub (le_of_eq ((n.ambient.three _).trans eq.symm))

lemma only (v : I (core a) i) : ∃ s, J a s ∧ wire a s = i := by
  have r := (mem_row I _ _).mpr v
  rw [← n.row_eq] at r
  obtain ⟨s,x,y⟩ := mem_image.mp r
  exact ⟨s,(mem_row ..).mp x,y⟩

lemma core_full (a : U) : degree I L (core a) = 3 := by
  apply degree_of_all n.ambient
  intro i hi
  obtain ⟨s,x,rfl⟩ := n.only hi
  exact (n.link x).1

lemma ordinary (a : U) : core a ∉ terminals I L := by
  rw [is_terminal,n.core_full]
  decide

lemma counts (A : Finset E) (a : U) :
    (Bike.owned (owners J wire A) a).card = degree I A (core a) := by
  have eq : (Bike.owned (owners J wire A) a).image (wire a) = part I A (core a) := by
    ext i
    rw [mem_image,mem_part]
    constructor
    · rintro ⟨s,h,rfl⟩
      obtain ⟨x,y⟩ := (mem_filter.mp h).2
      exact ⟨y,(n.link x).2.left⟩
    rintro ⟨h,i⟩
    obtain ⟨s,x,rfl⟩ := n.only i
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,x,h⟩,rfl⟩
  rw [degree,← eq]
  exact (card_image_of_injOn (fun _ x _ y f =>
    (n.wires (mem_filter.mp x).2.1 (mem_filter.mp y).2.1 f).2)).symm

end Grid



end
end Gillibert.Harbor
end

section
/-! The three contacts at a slot of the subdivision. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

namespace Grid
variable (n : Grid I L J core slot wire)
include n


lemma pair (s : V) : ∃ a c, Edge J s a c := by
  obtain ⟨a,c,ne,all⟩ := tips_pair n.mesh s
  exact ⟨a,c,(all _).mpr (.inl rfl),(all _).mpr (.inr rfl),ne⟩

lemma wire_ne (u : J a s) (ht : t ∈ terminals I L) (y : Edge I i (slot s) t) :
    wire a s ≠ i := by
  intro eq
  have v := (n.link u).2
  rw [eq] at v
  have et := (y.ends n.ambient v.left).resolve_left v.ne
  exact n.ordinary a (et.symm ▸ ht)

lemma triple (d : Edge J s a c) (ht : t ∈ terminals I L) (y : Edge I i (slot s) t) :
    row I (slot s) = {wire a s,wire c s,i} := by
  have ac : wire a s ≠ wire c s := fun eq => d.ne (n.wires d.left d.right eq).1
  have ai := n.wire_ne d.left ht y
  have ci := n.wire_ne d.right ht y
  have sub : {wire a s,wire c s,i} ⊆ row I (slot s) := by
    refine insert_subset ((mem_row ..).mpr (n.link d.left).2.right) ?_
    exact insert_subset ((mem_row ..).mpr (n.link d.right).2.right)
      (singleton_subset_iff.mpr ((mem_row ..).mpr y.left))
  have card : ({wire a s,wire c s,i} : Finset E).card = 3 := by
    rw [card_insert_of_notMem (by simp [ac,ai]),card_pair ci]
  exact (eq_of_subset_of_card_le sub (le_of_eq ((n.ambient.three _).trans card.symm))).symm

lemma exhaust (d : Edge J s a c) (ht : t ∈ terminals I L) (y : Edge I i (slot s) t)
    (u : I (slot s) j) : j = wire a s ∨ j = wire c s ∨ j = i := by
  have v := (mem_row ..).mpr u
  rwa [n.triple d ht y,mem_insert,mem_insert,mem_singleton] at v

lemma slot_full (s : V) : degree I L (slot s) = 3 := by
  obtain ⟨a,c,d⟩ := n.pair s
  obtain ⟨i,il,t,ht,y⟩ := n.spoke s
  refine degree_of_all n.ambient ?_
  intro j u
  rcases n.exhaust d ht y u with rfl|rfl|rfl
  · exact (n.link d.left).1
  · exact (n.link d.right).1
  exact il

lemma not_end (s : V) : slot s ∉ terminals I L := by
  rw [is_terminal,n.slot_full]
  decide

lemma by_edge (h : i ∉ A) (d : Edge J s a c) (ht : t ∈ terminals I L)
    (y : Edge I i (slot s) t) (u : degree I A (slot s) = 2) :
    wire a s ∈ A ∧ wire c s ∈ A := by
  have both (j : E) (x : I (slot s) j) (ne : j ≠ i) : j ∈ A :=
    (gap_unique n.ambient u h y.left x).resolve_left ne
  exact ⟨both _ (n.link d.left).2.right (n.wire_ne d.left ht y),
    both _ (n.link d.right).2.right (n.wire_ne d.right ht y)⟩

lemma split (h : i ∈ A) (d : Edge J s a c) (ht : t ∈ terminals I L)
    (y : Edge I i (slot s) t) (u : degree I A (slot s) = 2) :
    (wire a s ∈ A ↔ wire c s ∉ A) := by
  have ac : wire a s ≠ wire c s := fun eq => d.ne (n.wires d.left d.right eq).1
  have rem : degree I (A.erase i) (slot s) = 1 := by
    rw [degree_erase h,if_pos y.left] at u
    omega
  constructor
  · intro ua uc
    have af := mem_erase.mpr ⟨n.wire_ne d.left ht y,ua⟩
    have cf := mem_erase.mpr ⟨n.wire_ne d.right ht y,uc⟩
    exact ac (at_leaf rem cf (n.link d.right).2.right af (n.link d.left).2.right)
  intro nc
  obtain ⟨j,hj,b⟩ := Harbor.witness (positive.mpr
    (by rw [rem];decide : 0 < degree I (A.erase i) (slot s)))
  have eq := ((n.exhaust d ht y b).resolve_right (fun k =>
    k.elim (fun jc => nc (jc ▸ mem_of_mem_erase hj)) (mem_erase.mp hj).1))
  exact eq ▸ mem_of_mem_erase hj

end Grid



end
end Gillibert.Harbor
end

section
/-! The projected board of a rooted path through all slots. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}


structure Dock (I : P → E → Prop) (C L : Finset E) (e : E) (r : P)
    (J : U → V → Prop) (core : U → P) (slot : V → P) (wire : U → V → E)
    (o : V) : Prop where
  grid : Grid I L J core slot wire
  fail : Impasse I C L e r (slot o)

structure AllIn (I : P → E → Prop) (L : Finset E) (e : E) (r : P)
    (slot : V → P) (A : Finset E) (z : P) : Prop extends Route I L A e r z where
  slots : ∀ s, slot s ∈ points I A

def InPlay (I : P → E → Prop) (L : Finset E) (e : E) (r : P)
    (core : U → P) (slot : V → P) (A : Finset E) (a : U) :=
  AllIn I L e r slot A (core a)

def Arises (I : P → E → Prop) (L : Finset E) (e : E) (r : P)
    (J : U → V → Prop) (core : U → P) (slot : V → P) (wire : U → V → E) :
    Bike.Positions U V := fun S O a =>
    ∃ A, InPlay I L e r core slot A a ∧ S = active I core A ∧ O = owners J wire A

namespace Dock
variable (n : Dock I C L e r J core slot wire o)
include n

lemma root_ne (a : U) : r ≠ core a :=
  fun eq => n.grid.ordinary a (eq ▸ n.fail.sock.root)

lemma away (as : J a s) : wire a s ≠ e := by
  intro eq
  have v := (n.grid.link as).2
  rw [eq] at v
  exact (n.fail.cut.ends n.fail.mesh v.left).elim (n.root_ne _).symm (n.grid.apart _ _)

lemma required (p : Route I L A e r z) (ne : s ≠ o)
    (hl : i ∈ L) (ht : t ∈ terminals I L) (y : Edge I i (slot s) t) : i ∈ A := by
  apply n.fail.forced p hl y.right ht
  intro eq
  subst i
  exact (n.fail.cut.ends n.fail.mesh y.left).elim
    (fun h => n.grid.not_end s (h.symm ▸ n.fail.sock.root)) (n.grid.distinct.ne ne)

lemma deg (p : InPlay I L e r core slot A a) (s : V) : degree I A (slot s) = 2 := by
  exact p.path.two (p.slots s) (fun eq => n.grid.not_end s (eq.symm ▸ n.fail.sock.root))
    (n.grid.apart _ _).symm

lemma board (p : InPlay I L e r core slot A a) :
    Bike.Board J o (active I core A) (owners J wire A) a := by
  refine ⟨at_active.mpr p.path.right,fun _ _ h => h.1,?_,?_,?_⟩
  · intro q qo
    obtain ⟨d,y⟩ := other n.grid.mesh qo
    exact ⟨qo,(n.grid.by_edge p.gap y n.fail.sock.root n.fail.cut.symm (n.deg p o)).1⟩
  · intro i q v d ne
    obtain ⟨j,jl,t,ht,f⟩ := n.grid.spoke i
    have jt := n.required p.toRoute ne jl ht f
    simpa only [owners,d.left,d.right,true_and] using n.grid.split jt d ht f (n.deg p i)
  intro u
  rw [n.grid.counts]
  by_cases ua : u = a
  · subst u
    rw [if_pos rfl,p.path.last]
  rw [if_neg ua]
  by_cases h : u ∈ active I core A
  · rw [if_pos h]
    exact p.path.two (at_active.mp h) (n.root_ne u).symm (n.grid.pin.ne ua)
  rw [if_neg h]
  exact absent (fun m => h (at_active.mpr m))

lemma safe (p : InPlay I L e r core slot A a) : can_trim I L A (core a) := by
  intro i y _ d
  obtain ⟨s,x,rfl⟩ := n.grid.only d.left
  have eq := ((n.grid.link x).2.ends n.fail.mesh d.right).resolve_left d.ne.symm
  exact eq.symm ▸ p.slots s

end Dock



end
end Gillibert.Harbor
end

section
/-! Flipping a slot and projecting the change to a board. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}


def retie (wire : U → V → E) (A : Finset E) (s : V) (a c : U) :=
  insert (wire a s) (A.erase (wire c s))

omit [Fintype E] in
lemma exchange_active (inj : Function.Injective core)
    (eq : points I B = insert (core c) ((points I A).erase (core a))) :
    active I core B = Bike.exchange (active I core A) a c := by
  ext u
  rw [at_active,eq,Bike.exchange,mem_insert,mem_insert,mem_erase,mem_erase,at_active,
    inj.eq_iff,Ne,inj.eq_iff]

namespace Grid
variable (n : Grid I L J core slot wire)
include n

lemma update (d : Edge J s a c) (A : Finset E) :
    owners J wire (retie wire A s a c) = Bike.assign (owners J wire A) s a := by
  funext u l
  apply propext
  simp only [owners,Bike.assign,retie,mem_insert,mem_erase]
  by_cases ls : l = s
  · subst l
    rw [if_pos rfl]
    constructor
    · rintro ⟨us,h|h⟩
      · exact (n.wires us d.left h).1
      exact (d.ends n.mesh us).resolve_right (fun eq => h.1 (eq ▸ rfl))
    rintro rfl
    exact ⟨d.left,.inl rfl⟩
  rw [if_neg ls]
  constructor
  · rintro ⟨ul,h|h⟩
    · exact (ls (n.wires ul d.left h).2).elim
    exact ⟨ul,h.2⟩
  rintro ⟨ul,h⟩
  exact ⟨ul,.inr ⟨fun eq => ls (n.wires ul d.right eq).2,h⟩⟩

lemma revise (d : Edge J s a c) (A : Finset E) :
    (insert (wire a s) A).erase (wire c s) = retie wire A s a c := by
  have ne : wire c s ≠ wire a s :=
    fun eq => d.ne.symm (n.wires d.right d.left eq).1
  exact erase_insert_of_ne ne.symm

end Grid

namespace Dock
variable (n : Dock I C L e r J core slot wire o)
include n

lemma drop (p : InPlay I L e r core slot A a) (as : J a s) (turn : wire a s ∈ A) :
    AllIn I L e r slot (A.erase (wire a s)) (slot s) ∧
    points I (A.erase (wire a s)) = (points I A).erase (core a) := by
  obtain ⟨b,pts⟩ := n.fail.shrink p.toRoute (n.safe p) turn (n.grid.link as).2
  exact ⟨⟨b,fun l => pts ▸ mem_erase.mpr ⟨(n.grid.apart _ _).symm,p.slots l⟩⟩,pts⟩

lemma append (p : AllIn I L e r slot A (slot s)) (as : J a s)
    (out : core a ∉ points I A) :
    InPlay I L e r core slot (insert (wire a s) A) a ∧
    points I (insert (wire a s) A) = insert (core a) (points I A) := by
  obtain ⟨u,b⟩ := n.grid.link as
  obtain ⟨h,pts⟩ := n.fail.attach p.toRoute u b.symm out
  exact ⟨⟨h,fun l => pts ▸ mem_insert_of_mem (p.slots l)⟩,pts⟩

lemma direct (p : InPlay I L e r core slot A a) (d : Edge J s a c)
    (turn : wire a s ∈ A) (out : core c ∉ points I A) :
    InPlay I L e r core slot (retie wire A s c a) c ∧
    points I (retie wire A s c a) = insert (core c) ((points I A).erase (core a)) := by
  obtain ⟨b,pts⟩ := n.drop p d.left turn
  obtain ⟨h,ph⟩ := n.append b d.right
    (fun x => out (points_mono I (erase_subset _ _) x))
  rw [pts] at ph
  exact ⟨h,ph⟩

end Dock



end
end Gillibert.Harbor
end

section
/-! Every outward contact permits a rotation exposing its owner. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}

namespace Dock
variable (n : Dock I C L e r J core slot wire o)
include n


lemma outward (p : InPlay I L e r core slot A a) (d : Edge J s a c)
    (miss : wire a s ∉ A) :
    InPlay I L e r core slot (retie wire A s a c) c ∧
    points I (retie wire A s a c) = points I A := by
  obtain ⟨il,b⟩ := n.grid.link d.left
  obtain ⟨j,ja,w,jw,pb,ps⟩ :=
    n.fail.spin p.toRoute il miss b (p.slots s) (n.away d.left)
  obtain ⟨i,_,t,ht,it⟩ := n.grid.spoke s
  have eq : j = wire c s := by
    rcases n.grid.exhaust d ht it jw.left with eq|eq|eq
    · exact (miss (eq ▸ ja)).elim
    · exact eq
    subst i
    have wt := (it.ends n.fail.mesh jw.right).resolve_left jw.ne.symm
    exact (n.fail.free pb (wt.symm ▸ ht)).elim
  subst j
  have wc := ((n.grid.link d.right).2.ends n.fail.mesh jw.right).resolve_right jw.ne.symm
  subst w
  rw [n.grid.revise d] at pb ps
  exact ⟨⟨pb,fun l => ps ▸ p.slots l⟩,ps⟩

lemma turns (no : o ∉ R) :
    Turns I r J R core wire (InPlay I L e r core slot) := by
  refine ⟨n.fail.mesh,n.grid.mesh,n.grid.pin,n.root_ne,
    fun _ _ h => (n.grid.link h).2.left,fun _ _ _ _ a b h => (n.grid.wires a b h).2,
    fun _ _ p => p.path,?_,?_⟩
  · intro A a c s p sr d own
    have ne : s ≠ o := by rintro rfl; exact no sr
    have miss : wire a s ∉ A :=
      fun h => ((n.board p).one d ne).mp ⟨d.left,h⟩ ⟨d.right,own⟩
    obtain ⟨q,pts⟩ := n.outward p d miss
    exact ⟨_,q,subset_insert _ _,pts⟩
  intro A a c s p _ d own out
  obtain ⟨q,pts⟩ := n.direct p d own out
  exact ⟨_,q,subset_insert _ _,pts.le.trans (insert_subset_insert _ (erase_subset _ _))⟩

lemma no_sweep (p : InPlay I L e r core slot A a)
    (sw : Bike.Sweeps J o (active I core A) (owners J wire A) a) : False := by
  obtain ⟨R,H,ring,no,tip,nH,split,use,free⟩ := sw
  exact (n.turns no).no_sweep p ring tip nH split (fun _ s _ u g => (use _ s _ u g).2)
    (fun _ c u t w => free _ c u t (at_active.mpr w))

end Dock



end
end Gillibert.Harbor
end

section
/-! Rotating after dropping the free endpoint. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}

namespace Dock
variable (n : Dock I C L e r J core slot wire o)
include n


lemma blocked (p : AllIn I L e r slot A (slot s)) (d : Edge J s a c) (ne : s ≠ o)
    (act : core a ∈ points I A) : core c ∉ points I A := by
  intro actc
  obtain ⟨i,il,t,ht,y⟩ := n.grid.spoke s
  refine n.fail.deep p.toRoute ?_ (n.grid.distinct.ne ne) |>.2 il y ht
  intro j u _ b
  rcases n.grid.exhaust d ht y b.left with rfl|rfl|rfl
  · have eq := ((n.grid.link d.left).2.ends n.fail.mesh b.right).resolve_right b.ne.symm
    exact eq.symm ▸ act
  · have eq := ((n.grid.link d.right).2.ends n.fail.mesh b.right).resolve_right b.ne.symm
    exact eq.symm ▸ actc
  have eq := (y.ends n.fail.mesh b.right).resolve_left b.ne.symm
  exact eq.symm ▸ p.keep ht

lemma through (p : AllIn I L e r slot A (slot s)) (as : J a s)
    (miss : wire a s ∉ A) (act : core a ∈ points I A) :
    ∃ l, l ≠ s ∧ owners J wire A a l ∧
      (l = o ∨ ∃ d, Edge J l a d ∧ core d ∉ points I A ∧
        InPlay I L e r core slot (retie wire (insert (wire a s) A) l d a) d ∧
        points I (retie wire (insert (wire a s) A) l d a) = insert (core d) (points I A)) := by
  obtain ⟨u,v⟩ := n.grid.link as
  obtain ⟨i,ia,w,b,pb,pts⟩ :=
    n.fail.spin p.toRoute u miss v.symm act (n.away as)
  obtain ⟨l,al,rfl⟩ := n.grid.only b.left
  have ls : l ≠ s := by rintro rfl;exact miss ia
  have eq := ((n.grid.link al).2.ends n.fail.mesh b.right).resolve_left b.ne.symm
  subst w
  refine ⟨l,ls,⟨al,ia⟩,?_⟩
  by_cases lo : l = o
  · exact .inl lo
  right
  have q : AllIn I L e r slot ((insert (wire a s) A).erase (wire a l)) (slot l) :=
    ⟨pb,fun i => pts ▸ p.slots i⟩
  obtain ⟨d,f⟩ := other n.grid.mesh al
  have out := n.blocked q f lo (pts ▸ act)
  obtain ⟨h,hs⟩ := n.append q f.right out
  rw [pts] at out hs
  exact ⟨d,f,out,h,hs⟩

lemma start : ∃ A a, InPlay I L e r core slot A a := by
  obtain ⟨p,full⟩ := n.fail.start
  have q : AllIn I L e r slot (C.erase e) (slot o) := by
    refine ⟨p,?_⟩
    intro s
    by_cases so : s = o
    · exact so.symm ▸ p.path.right
    obtain ⟨i,il,t,ht,y⟩ := n.grid.spoke s
    exact on_support (n.required p so il ht y) y.left
  obtain ⟨u,c,d⟩ := n.grid.pair o
  obtain ⟨a,ao,miss⟩ : ∃ a, J a o ∧ wire a o ∉ C.erase e := by
    by_cases h : wire u o ∈ C.erase e
    · exact ⟨c,d.right,fun b => d.ne
        (n.grid.wires d.left d.right (at_leaf p.path.last b (n.grid.link d.right).2.right
          h (n.grid.link d.left).2.right)).1⟩
    exact ⟨u,d.left,h⟩
  by_cases act : core a ∈ points I (C.erase e)
  · obtain ⟨_,ne,_,v⟩ := n.through q ao miss act
    obtain ⟨w,_,_,ready,_⟩ := v.resolve_left ne
    exact ⟨_,w,ready⟩
  exact ⟨_,a,(n.append q ao act).1⟩

end Dock



end
end Gillibert.Harbor
end

section
/-! All board transitions hold for projections of actual paths. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}

namespace Dock
variable (n : Dock I C L e r J core slot wire o)
include n


lemma via (p : InPlay I L e r core slot A a) (ed : Edge J s a c)
    (turn : owners J wire A a s) (ne : s ≠ o) (act : c ∈ active I core A) :
    ∃ l, l ≠ s ∧ owners J wire A c l ∧
      (l = o ∨ ∃ d, Edge J l c d ∧ d ∉ active I core A ∧
        Arises I L e r J core slot wire (Bike.exchange (active I core A) a d)
          (Bike.assign (Bike.assign (owners J wire A) s c) l d) d) := by
  obtain ⟨b,pts⟩ := n.drop p ed.left turn.2
  have miss : wire c s ∉ A.erase (wire a s) := fun h =>
    ((n.board p).one ed ne).mp turn ⟨ed.right,mem_of_mem_erase h⟩
  have ca : core c ∈ points I (A.erase (wire a s)) := by
    rw [pts]
    exact mem_erase.mpr ⟨n.grid.pin.ne ed.ne.symm,at_active.mp act⟩
  obtain ⟨l,ls,cl,alt⟩ := n.through b ed.right miss ca
  refine ⟨l,ls,⟨cl.1,mem_of_mem_erase cl.2⟩,?_⟩
  rcases alt with lo|⟨d,f,no,h,hs⟩
  · exact .inl lo
  have da : d ≠ a := by
    rintro rfl
    exact ls (separate_of_girth n.grid.mesh (by decide : 3 ≤ 4) n.grid.girth f ed.symm)
  rw [pts] at no hs
  refine .inr ⟨d,f,fun u => no (mem_erase.mpr ⟨n.grid.pin.ne da,at_active.mp u⟩),
    _,h,(exchange_active n.grid.pin hs).symm,?_⟩
  exact ((n.grid.update f.symm _).trans (congrArg (fun M => Bike.assign M l d)
    (n.grid.update ed.symm A))).symm

lemma moves : Bike.Moves J o (Arises I L e r J core slot wire) := by
  constructor
  · obtain ⟨A,a,p⟩ := n.start
    exact ⟨_,_,a,A,p,rfl,rfl⟩
  · rintro _ _ _ ⟨_,p,rfl,rfl⟩
    exact n.board p
  · rintro _ _ _ _ _ ⟨A,p,rfl,rfl⟩ d miss
    obtain ⟨q,pts⟩ := n.outward p d (fun u => miss ⟨d.left,u⟩)
    exact ⟨_,q,by unfold active;rw [pts],(n.grid.update d A).symm⟩
  · rintro _ _ _ _ _ ⟨A,p,rfl,rfl⟩ d own out
    obtain ⟨q,pts⟩ := n.direct p d own.2 (fun u => out (at_active.mpr u))
    exact ⟨_,q,(exchange_active n.grid.pin pts).symm,(n.grid.update d.symm A).symm⟩
  · rintro _ _ _ _ _ ⟨A,p,rfl,rfl⟩ d own ne act
    exact n.via p d own ne act

end Dock

/-- Only the abstract finite game remains for a once-subdivided trivalent core. -/
theorem Grid.escape (n : Grid I L J core slot wire) (game : Bike.Objective)
    (girth : AtLeast I 8) (sock : Socket I C L r)
    (he : e ∈ C) (cut : Edge I e r (slot o)) : Escape I L e r := by
  by_contra no
  have b : Dock I C L e r J core slot wire o :=
    ⟨n,n.ambient,girth,sock,he,cut,no⟩
  obtain ⟨_,_,_,⟨_,path,rfl,rfl⟩,sw⟩ := game U V J o _ n.mesh n.girth b.moves
  exact b.no_sweep path sw




end
end Gillibert.Harbor
end

section
/-! Any simple subdivision inside a graph of girth eight has girth at least four. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}


structure Loom (I : P → E → Prop) (J : U → V → Prop)
    (core : U → P) (slot : V → P) (wire : U → V → E) : Prop where
  ambient : Mesh I
  mesh : Mesh J
  pin : Function.Injective core
  distinct : Function.Injective slot
  apart : ∀ a s, core a ≠ slot s
  link : ∀ ⦃a s⦄, J a s → Edge I (wire a s) (core a) (slot s)

def bothSides (J : U → V → Prop) (wire : U → V → E) (R : Finset V) :=
  R.biUnion (fun s => (tips J s).image (fun a => wire a s))

omit [Fintype P] [Fintype E] [Fintype V] in
lemma at_both : i ∈ bothSides J wire R ↔ ∃ s ∈ R, ∃ a, J a s ∧ wire a s = i := by
  simp only [bothSides,mem_biUnion,mem_image,mem_tips]

namespace Loom
variable (n : Loom I J core slot wire)
include n

lemma bound (R : Finset V) : (bothSides J wire R).card ≤ R.card * 2 := by
  unfold bothSides
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun s _ => card_image_le.trans (le_of_eq (n.mesh.two s)))

lemma core_eq (R : Finset V) (a : U) :
    degree I (bothSides J wire R) (core a) = degree J R a := by
  have eq : part I (bothSides J wire R) (core a) = (part J R a).image (wire a) := by
    ext i
    rw [mem_part,mem_image]
    constructor
    · rintro ⟨h,hi⟩
      obtain ⟨s,sr,c,cs,rfl⟩ := at_both.mp h
      have ac := n.pin (((n.link cs).ends n.ambient hi).resolve_right (n.apart _ _))
      subst c
      exact ⟨s,mem_part.mpr ⟨sr,cs⟩,rfl⟩
    rintro ⟨s,sp,rfl⟩
    obtain ⟨sr,y⟩ := mem_part.mp sp
    exact ⟨at_both.mpr ⟨s,sr,a,y,rfl⟩,(n.link y).left⟩
  rw [degree,eq,degree]
  apply card_image_of_injOn
  intro s u l v e
  have x := n.link (mem_part.mp u).2
  rw [e] at x
  exact n.distinct (((n.link (mem_part.mp v).2).ends n.ambient x.right).resolve_left
    (n.apart _ _).symm)

lemma slot_two (sr : s ∈ R) :
    degree I (bothSides J wire R) (slot s) = 2 := by
  have eq : part I (bothSides J wire R) (slot s) =
      (tips J s).image (fun a => wire a s) := by
    ext i
    rw [mem_part,mem_image]
    constructor
    · rintro ⟨h,hi⟩
      obtain ⟨l,lr,c,cl,rfl⟩ := at_both.mp h
      have sl := n.distinct (((n.link cl).ends n.ambient hi).resolve_left (n.apart _ _).symm)
      subst l
      exact ⟨c,(mem_tips ..).mpr cl,rfl⟩
    rintro ⟨a,y,rfl⟩
    have d := (mem_tips ..).mp y
    exact ⟨at_both.mpr ⟨s,sr,a,d,rfl⟩,(n.link d).right⟩
  rw [degree,eq]
  refine Eq.trans (card_image_of_injOn ?_) (n.mesh.two s)
  intro a u c v e
  have x := n.link ((mem_tips ..).mp u)
  change wire a s = wire c s at e
  rw [e] at x
  exact n.pin (((n.link ((mem_tips ..).mp v)).ends n.ambient x.left).resolve_right
    (n.apart _ _))

end Loom



end
end Gillibert.Harbor
end

section
/-! Transporting the girth condition from both halves of each slot. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {slot : V → P} {o : V} {O : U → V → Prop}

variable {S : Finset U}


lemma flat_of_checks (m : Mesh J) {g : Vectors V} (z : checks J g = 0) (a : U) :
    degree J (univ.filter (fun s => g s = 1)) a = 0 ∨
    degree J (univ.filter (fun s => g s = 1)) a = 2 := by
  let R := univ.filter (fun s => g s = 1)
  have off : ∀ s ∉ R, g s = 0 := fun s n =>
    (casesF (g s)).resolve_right (fun u => n (mem_filter.mpr ⟨mem_univ _,u⟩))
  have p := local_checks J R off a
  have eq : ∑ s ∈ part J R a, g s = ∑ _ ∈ part J R a, (1 : F) :=
    sum_congr rfl fun s h => (mem_filter.mp (mem_part.mp h).1).2
  rw [z,eq,sum_const] at p
  change 0 = degree J R a • (1 : F) at p
  change degree J R a = 0 ∨ degree J R a = 2
  have all := cap m R a
  have n1 : degree J R a ≠ 1 := by intro q;rw [q] at p;exact (by decide : (0:F) ≠ (1:ℕ) • (1:F)) p
  have n3 : degree J R a ≠ 3 := by intro q;rw [q] at p;exact (by decide : (0:F) ≠ (3:ℕ) • (1:F)) p
  omega

theorem Loom.half (n : Loom I J core slot wire) (girth : AtLeast I 8) : AtLeast J 4 := by
  intro g z nz
  let R := univ.filter (fun s => g s = 1)
  have nem : (bothSides J wire R).Nonempty := by
    obtain ⟨s,sr⟩ : R.Nonempty := by
      by_contra h
      exact nz (funext fun s => (casesF (g s)).resolve_right
        (fun a => h (show R.Nonempty from ⟨s,mem_filter.mpr ⟨mem_univ _,a⟩⟩)))
    obtain ⟨a,_,_,all⟩ := tips_pair n.mesh s
    exact ⟨wire a s,at_both.mpr ⟨s,sr,a,(all a).mpr (.inl rfl),rfl⟩⟩
  have flat (p : P) : degree I (bothSides J wire R) p = 0 ∨
      degree I (bothSides J wire R) p = 2 := by
    by_cases h : p ∈ points I (bothSides J wire R)
    · obtain ⟨i,u,v⟩ := Harbor.witness h
      obtain ⟨s,sr,a,sa,rfl⟩ := at_both.mp u
      rcases (n.link sa).ends n.ambient v with rfl|rfl
      · rw [n.core_eq]
        exact flat_of_checks n.mesh z a
      exact .inr (n.slot_two sr)
    exact .inl (absent h)
  have := (few_even_edges girth nem flat).trans (n.bound R)
  change 4 ≤ R.card
  omega



end
end Gillibert.Harbor
end

section
/-! A local incidence test for a once-subdivided trivalent core. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}


/-- A deep position is not a terminal and has no terminal neighbor. -/
def DeepSite (I : P → E → Prop) (L : Finset E) (x : P) :=
  x ∈ points I L ∧ Deep I L x

def BorderSite (I : P → E → Prop) (L : Finset E) (x : P) :=
  x ∈ points I L ∧ x ∉ terminals I L ∧ ¬ Deep I L x

/-- Each ordinary edge goes between a deep position and a border position.
Each border position has precisely one terminal contact. -/
structure Uniform (I : P → E → Prop) (L : Finset E) : Prop where
  center : ∀ ⦃x⦄, DeepSite I L x → ∀ ⦃i y⦄, i ∈ L → Edge I i x y → BorderSite I L y
  border : ∀ ⦃x⦄, BorderSite I L x → ∃ j ∈ L, ∃ t ∈ terminals I L,
    Edge I j x t ∧ ∀ ⦃i y⦄, i ∈ L → i ≠ j → Edge I i x y → DeepSite I L y

abbrev Hub (I : P → E → Prop) (L : Finset E) := {u // DeepSite I L u}
abbrev RimSite (I : P → E → Prop) (L : Finset E) := {u // BorderSite I L u}

def contact (I : P → E → Prop) (L : Finset E) (a : Hub I L) (s : RimSite I L) :=
  ∃ i ∈ L, Edge I i a.val s.val

def thread (I : P → E → Prop) (L : Finset E) (a : Hub I L) (s : RimSite I L) : E :=
  if d : contact I L a s then Classical.choose d else Classical.choose (Harbor.witness a.property.1)

omit [Fintype E] in
lemma thread_spec {a : Hub I L} {s : RimSite I L} (d : contact I L a s) :
    thread I L a s ∈ L ∧ Edge I (thread I L a s) a.val s.val := by
  rw [thread,dif_pos d]
  exact Classical.choose_spec d

lemma Socket.full (s : Socket I C L r) (m : Mesh I)
    (u : x ∈ points I L) (v : x ∉ terminals I L) : degree I L x = 3 := by
  by_cases q : x ∈ points I C
  · have g := degree_mono I s.sub x
    rw [s.ring.two q] at g
    have := cap m L x
    rw [is_terminal] at v
    omega
  exact (s.off _ u q).1

lemma count_contacts {W : Type} {S : Finset W} {loc : W → P}
    (m : Mesh I) (sep : Separate I) (inj : Function.Injective loc)
    (out : ∀ j ∈ A, ∃ w ∈ S, Edge I j x (loc w))
    (back : ∀ w ∈ S, ∃ j ∈ A, Edge I j x (loc w)) :
    A.card = S.card := by
  let f (j : E) (h : j ∈ A) := Classical.choose (out j h)
  have pick (j : E) (h : j ∈ A) : f j h ∈ S ∧ Edge I j x (loc (f j h)) :=
    Classical.choose_spec (out j h)
  apply card_bij f (fun j h => (pick j h).1)
  · intro j h i k eq
    have e := (pick j h).2
    rw [eq] at e
    exact sep e (pick i k).2
  intro w wh
  obtain ⟨j,h,e⟩ := back w wh
  exact ⟨j,h,inj ((e.ends m (pick j h).2.right).resolve_left (pick j h).2.ne.symm)⟩



end
end Gillibert.Harbor
end

section
/-! Reduction from the intrinsic uniform condition to the abstract finite game. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}


namespace Uniform
variable (h : Uniform I L) (sock : Socket I C L r) (m : Mesh I) (girth : AtLeast I 8)
include h sock m girth

lemma mesh : Mesh (contact I L) := by
  have sep := separate_of_girth m (by decide : 3 ≤ 8) girth
  constructor
  · intro s
    obtain ⟨j,jl,t,ht,y,next⟩ := h.border s.property
    have d : degree I (L.erase j) s.val = 2 := by
      have u := sock.full m s.property.1 s.property.2.1
      rw [degree_erase jl,if_pos y.left] at u
      omega
    refine Eq.trans (count_contacts (A:=part I (L.erase j) s.val)
      (x:=s.val) (loc:=fun a : Hub I L => a.val) m sep Subtype.val_injective ?_ ?_).symm d
    · intro i hi
      obtain ⟨l,g⟩ := mem_part.mp hi
      obtain ⟨ij,il⟩ := mem_erase.mp l
      obtain ⟨z,f⟩ := other m g
      exact ⟨⟨z,next il ij f⟩,mem_filter.mpr ⟨mem_univ _,i,il,f.symm⟩,f⟩
    intro a ma
    obtain ⟨i,il,q⟩ := (mem_filter.mp ma).2
    have ne : i ≠ j := by
      intro eq
      subst i
      exact a.property.2.1 (((y.ends m q.left).resolve_left q.ne).symm ▸ ht)
    exact ⟨i,mem_part.mpr ⟨mem_erase.mpr ⟨ne,il⟩,q.right⟩,q.symm⟩
  intro a
  refine Eq.trans (count_contacts (A:=part I L a.val)
    (x:=a.val) (loc:=fun s : RimSite I L => s.val) m sep Subtype.val_injective ?_ ?_).symm
    (sock.full m a.property.1 a.property.2.1)
  · intro i hi
    obtain ⟨il,g⟩ := mem_part.mp hi
    obtain ⟨z,f⟩ := other m g
    exact ⟨⟨z,h.center a.property il f⟩,mem_filter.mpr ⟨mem_univ _,i,il,f⟩,f⟩
  intro s sm
  obtain ⟨i,il,q⟩ := (mem_filter.mp sm).2
  exact ⟨i,mem_part.mpr ⟨il,q.left⟩,q⟩

lemma grid : Grid I L (contact I L) Subtype.val Subtype.val (thread I L) := by
  have loom : Loom I (contact I L) Subtype.val Subtype.val (thread I L) :=
    ⟨m,h.mesh sock m girth,Subtype.val_injective,Subtype.val_injective,
      fun a s eq => s.property.2.2 (eq ▸ a.property.2),fun _ _ d => (thread_spec d).2⟩
  refine ⟨m,loom.mesh,loom.half girth,loom.pin,loom.distinct,loom.apart,
    fun _ _ d => thread_spec d,?_⟩
  intro s
  obtain ⟨i,il,t,ht,y,_⟩ := h.border s.property
  exact ⟨i,il,t,ht,y⟩

theorem escape (game : Bike.Objective) (he : e ∈ C) (cut : Edge I e r x) :
    Escape I L e r := by
  by_contra no
  have b : Impasse I C L e r x := ⟨m,girth,sock,he,cut,no⟩
  have u : BorderSite I L x :=
    ⟨on_support (sock.sub he) cut.right,b.free b.start.1,
     fun d => d.2 (sock.sub he) cut.symm sock.root⟩
  exact no ((h.grid sock m girth).escape game girth sock he (o:=⟨x,u⟩) cut)

theorem answer (game : Bike.Objective) : ∃ A z, Answer I L A r z := by
  obtain ⟨i,ic,q⟩ := Harbor.witness (sock.on_ring sock.root)
  obtain ⟨x,d⟩ := other m q
  obtain ⟨A,z,u,_⟩ := h.escape sock m girth game ic d
  exact ⟨A,z,u⟩

end Uniform




end
end Gillibert.Harbor
end

section
/-! Internal edges after setting aside the double slot. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}

/-- Only links different from x enter the auxiliary graph. -/
def inside (F : D → B → Prop) (x : B) (A : Finset D) :=
    univ.filter fun i => i ≠ x ∧ ∀ p, F p i → p ∈ A

/-- Adjacency in the graph with x deleted. -/
def Near (F : D → B → Prop) (x : B) (u v : D) : Prop :=
  ∃ e, e ≠ x ∧ Edge F e u v

lemma in_iff : i ∈ inside F x A ↔ i ≠ x ∧ ∀ p, F p i → p ∈ A := by simp [inside]

lemma inside_point (h : i ∈ inside F x A) (a : F p i) : p ∈ A := (in_iff.mp h).2 p a

lemma inside_mono (s : U ⊆ A) : inside F x U ⊆ inside F x A := fun _ h =>
  in_iff.mpr ⟨(in_iff.mp h).1,fun _ a => s (inside_point h a)⟩

lemma inside_pair (m : Mesh F) (ne : i ≠ x) (a : Edge F i p q)
    (hp : p ∈ A) (hq : q ∈ A) : i ∈ inside F x A := by
  refine in_iff.mpr ⟨ne,fun z hz => ?_⟩
  rcases a.ends m hz with rfl|rfl <;> assumption

lemma mate (m : Mesh F) (a : F p i) : ∃ q, Edge F i p q := by
  obtain ⟨u,v,n,h⟩ := tips_pair m i
  have b : Edge F i u v := ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),n⟩
  rcases (h _).mp a with rfl|rfl
  · exact ⟨v,b⟩
  exact ⟨u,b.symm⟩

omit [Fintype D] [Fintype B] in
lemma Near.symm (a : Near F x p q) : Near F x q p := by
  obtain ⟨i,ne,b⟩ := a
  exact ⟨i,ne,b.symm⟩

omit [Fintype D] [Fintype B] in
lemma Near.ne (a : Near F x p q) : p ≠ q := by
  obtain ⟨_,_,b⟩ := a
  exact b.ne

lemma same_iff (m : Mesh F) :
    Same F (inside F x A) p q ↔
      ∀ f : D → Bit, (∀ a ∈ A, ∀ b ∈ A, Near F x a b → f a = f b) → f p = f q := by
  constructor
  · intro h f eq
    refine h f fun i hi u v a b => ?_
    by_cases w : u = v
    · rw [w]
    exact eq u (inside_point hi a) v (inside_point hi b) ⟨i,(in_iff.mp hi).1,a,b,w⟩
  intro h f eq
  refine h f fun a ha b hb ⟨i,ne,y⟩ => ?_
  exact eq i (inside_pair m ne y ha hb) _ _ y.left y.right

lemma out_empty (h : p ∉ A) : degree F (inside F x A) p = 0 := by
  by_contra n
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero n)
  exact h (inside_point (mem_part.mp hi).1 (mem_part.mp hi).2)

lemma insert_degrees (F : D → B → Prop) (x : B) (p : D) (A : Finset D) (n : p ∉ A) :
    (inside F x (insert p A)).card =
      (inside F x A).card + degree F (inside F x (insert p A)) p := by
  have sub : inside F x A ⊆ inside F x (insert p A) := inside_mono (subset_insert _ _)
  have cut : inside F x (insert p A) \ inside F x A = part F (inside F x (insert p A)) p := by
    ext i
    rw [mem_sdiff,mem_part]
    constructor
    · rintro ⟨h,no⟩
      refine ⟨h,by_contra fun hp => no (in_iff.mpr ⟨(in_iff.mp h).1,fun q hq => ?_⟩)⟩
      exact (mem_insert.mp (inside_point h hq)).resolve_left fun e => hp (e ▸ hq)
    rintro ⟨h,a⟩
    exact ⟨h,fun y => n (inside_point y a)⟩
  rw [degree,← cut,add_comm]
  exact (card_sdiff_add_card_eq_card sub).symm

lemma erase_degrees (F : D → B → Prop) (x : B) (A : Finset D) (h : p ∈ A) :
    (inside F x A).card =
      (inside F x (A.erase p)).card + degree F (inside F x A) p := by
  simpa only [insert_erase h] using insert_degrees F x p (A.erase p) (notMem_erase p A)

lemma degree_total (m : Mesh F) (x : B) (A : Finset D) :
    ∑ p ∈ A, degree F (inside F x A) p = (inside F x A).card * 2 := by
  rw [← balance F m]
  exact sum_subset (subset_univ A) fun _ _ n => out_empty n


end
end Gillibert.Line.Signal.Bike
end

section
/-! Connected vertex sets including singleton trees. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}

/-- Connected as a set of vertices. -/
def Link (F : D → B → Prop) (x : B) (A : Finset D) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Same F (inside F x A) p q

def Stops (F : D → B → Prop) (x : B) (A T : Finset D) : Prop :=
  ∀ p ∈ T, ∀ q ∈ A, Near F x p q → q ∈ T

structure Region (F : D → B → Prop) (x : B) (A T : Finset D) : Prop where
  sub : T ⊆ A
  link : Link F x T
  stop : Stops F x A T

def piece (F : D → B → Prop) (x : B) (A : Finset D) (p : D) : Finset D :=
  A.filter fun q => Same F (inside F x A) p q

lemma mem_piece : q ∈ piece F x A p ↔ q ∈ A ∧ Same F (inside F x A) p q := mem_filter

lemma piece_here (F : D → B → Prop) (x : B) (hp : p ∈ A) :
    p ∈ piece F x A p := mem_piece.mpr ⟨hp,Same.refl _ _ _⟩

lemma piece_region (m : Mesh F) (x : B) (A : Finset D) (p : D) :
    Region F x A (piece F x A p) := by
  have stop : Stops F x A (piece F x A p) := by
    intro q hq r hr a
    obtain ⟨i,n,g⟩ := a
    obtain ⟨u,v⟩ := mem_piece.mp hq
    exact mem_piece.mpr ⟨hr,v.trans (Same.edge (inside_pair m n g u hr) g.left g.right)⟩
  refine ⟨filter_subset _ _,?_,stop⟩
  intro u hu v hv y hy
  let f : D → Bit := fun q => if q ∈ piece F x A p then y q else 0
  have e := (mem_piece.mp hu).2.symm.trans (mem_piece.mp hv).2
  have eq : f u = f v := by
    apply (same_iff m).mp e
    intro a ha b hb k
    by_cases pa : a ∈ piece F x A p
    · have pb := stop _ pa _ hb k
      obtain ⟨i,n,w⟩ := k
      simpa only [f,if_pos pa,if_pos pb] using
        hy _ (inside_pair m n w pa pb) _ _ w.left w.right
    have pb : b ∉ piece F x A p := fun w => pa (stop _ w _ ha k.symm)
    simp [pa,pb,f]
  simpa only [f,if_pos hu,if_pos hv] using eq

lemma eq_if_stopped (m : Mesh F) (hp : p ∈ T)
    (stop : Stops F x A T) (same : Same F (inside F x A) p q) :
    q ∈ T := by
  let f : D → Bit := fun z => if z ∈ T then 1 else 0
  have e : f p = f q := by
    apply (same_iff m).mp same
    intro u hu v hv a
    have eq : u ∈ T ↔ v ∈ T :=
      ⟨fun h => stop _ h _ hv a,fun h => stop _ h _ hu a.symm⟩
    simp only [f,eq]
  by_contra n
  simp [f,hp,n] at e

lemma Region.reach (m : Mesh F) (g : Region F x A T)
    (hp : p ∈ T) (h : Same F (inside F x A) p q) : q ∈ T :=
  eq_if_stopped m hp g.stop h

lemma Region.include (m : Mesh F) (g : Region F x A T) (link : Link F x U)
    (s : U ⊆ A) (pU : p ∈ U) (pT : p ∈ T) : U ⊆ T := by
  intro q h
  exact g.reach m pT ((link _ pU _ h).mono (inside_mono s))

lemma Region.disjoint (m : Mesh F) (g : Region F x A T) (l : Region F x A U)
    (ne : T ≠ U) : Disjoint T U := by
  apply disjoint_left.mpr
  intro p hT hU
  exact ne (Subset.antisymm (l.include m g.link g.sub hT hU)
    (g.include m l.link l.sub hU hT))

lemma Link.cross (m : Mesh F) (l : Link F x A) (ne : T.Nonempty) (s : T ⊂ A) :
    ∃ p ∈ T, ∃ q ∈ A, q ∉ T ∧ Near F x p q := by
  obtain ⟨p,hp⟩ := ne
  by_contra! h
  have stop : Stops F x A T := by
    intro u hu v hv k
    exact by_contra fun n => h u hu v hv n k
  exact s.2 (fun q hq => eq_if_stopped m hp stop (l _ (s.1 hp) _ hq))


end
end Gillibert.Line.Signal.Bike
end

section
/-! Pointing a slot toward its owner. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- Basic incidence properties shared by boards and by the configuration
after dropping one viable tip. -/
structure Arrows (F : D → B → Prop) (x : B) (A : Finset D) (O : D → B → Prop) : Prop where
  here : ∀ ⦃p i⦄, O p i → F p i
  both : ∀ ⦃p⦄, F p x → O p x
  one : ∀ ⦃i p q⦄, Edge F i p q → i ≠ x → (O p i ↔ ¬O q i)
  on : ∀ ⦃p i⦄, O p i → p ∈ A

/-- Slots pointing away from p. -/
def away (F O : D → B → Prop) (p : D) : Finset B :=
  row F p \ owned O p

omit [Fintype D] in
@[simp] lemma mem_owned : i ∈ owned O p ↔ O p i := by simp [owned]

omit [Fintype D] in
lemma away_iff : i ∈ away F O p ↔ F p i ∧ ¬O p i := by simp [away]

omit [Fintype D] in
lemma Board.arrows (a : Board F x A O t) : Arrows F x A O := by
  refine ⟨a.here,a.both,a.one,?_⟩
  intro p i h
  by_contra n
  have ne : p ≠ t := fun eq => n (eq.symm ▸ a.tip)
  have z : 0 < (owned O p).card := card_pos.mpr ⟨i,mem_owned.mpr h⟩
  rw [a.count,if_neg ne,if_neg n] at z
  exact Nat.lt_irrefl _ z

namespace Arrows

omit [Fintype D] [Fintype B] in
lemma other (a : Arrows F x A O) (g : Edge F i p q) (out : ¬O p i) : O q i :=
  (a.one g.symm (by rintro rfl; exact out (a.both g.left))).mpr out

omit [Fintype D] [Fintype B] in
lemma fresh (a : Arrows F x A O) (iF : F p i) (out : ¬O p i) : i ≠ x :=
  by rintro rfl; exact out (a.both iF)

lemma destination (a : Arrows F x A O) (m : Mesh F) (e : i ∈ away F O p) :
    ∃ q ∈ A, Edge F i p q ∧ O q i ∧ i ≠ x := by
  obtain ⟨inc,no⟩ := away_iff.mp e
  obtain ⟨q,g⟩ := mate m inc
  have oq := a.other g no
  exact ⟨q,a.on oq,g,oq,a.fresh inc no⟩

lemma three (a : Arrows F x A O) (m : Mesh F) (p : D) :
    (away F O p).card + (owned O p).card = 3 := by
  have s : owned O p ⊆ row F p :=
    fun _ hi => (mem_row ..).mpr (a.here (mem_owned.mp hi))
  exact (card_sdiff_add_card_eq_card s).trans (m.three p)

omit [Fintype D] in
lemma disjoint (a : Arrows F x A O) (n : p ≠ q) :
    Disjoint (away F O p) (away F O q) := by
  apply disjoint_left.mpr
  intro i h k
  obtain ⟨fp,np⟩ := away_iff.mp h
  obtain ⟨fq,nq⟩ := away_iff.mp k
  exact nq (a.other ⟨fp,fq,n⟩ np)

omit [Fintype D] in
lemma union_card (a : Arrows F x A O) (W : Finset D) :
    (W.biUnion (away F O)).card = ∑ p ∈ W, (away F O p).card :=
  card_biUnion (fun _ _ _ _ n => a.disjoint n)

lemma included (a : Arrows F x A O) (m : Mesh F) (W : Finset D) :
    inside F x W ⊆ W.biUnion (away F O) := by
  intro i hi
  obtain ⟨p,q,d,val⟩ := tips_pair m i
  have g : Edge F i p q := ⟨(val _).mpr (.inl rfl),(val _).mpr (.inr rfl),d⟩
  by_cases op : O p i
  · exact mem_biUnion.mpr ⟨q,inside_point hi g.right,
      away_iff.mpr ⟨g.right,(a.one g (in_iff.mp hi).1).mp op⟩⟩
  exact mem_biUnion.mpr ⟨p,inside_point hi g.left,away_iff.mpr ⟨g.left,op⟩⟩

lemma count (a : Arrows F x A O) (m : Mesh F) (W : Finset D) :
    (inside F x W).card ≤ ∑ p ∈ W, (away F O p).card :=
  (card_le_card (a.included m W)).trans_eq (a.union_card W)

lemma closed (a : Arrows F x A O) (m : Mesh F) 
    (stop : ∀ u ∈ W, ∀ i v, Edge F i u v → ¬O u i → v ∈ W) :
    (inside F x W).card = ∑ p ∈ W, (away F O p).card := by
  refine Eq.trans (congrArg card (Subset.antisymm (a.included m W) ?_)) (a.union_card W)
  intro i hi
  obtain ⟨u,hu,away⟩ := mem_biUnion.mp hi
  obtain ⟨v,_,g,_,n⟩ := a.destination m away
  exact inside_pair m n g hu (stop u hu i v g (away_iff.mp away).2)

lemma region_count (a : Arrows F x A O) (m : Mesh F) (h : Region F x A W) :
    (inside F x W).card = ∑ p ∈ W, (away F O p).card := by
  apply a.closed m
  intro u hu i v g out
  exact h.stop u hu v (a.on (a.other g out)) ⟨i,a.fresh g.left out,g⟩

end Arrows


end
end Gillibert.Line.Signal.Bike
end

section
/-! Growing and trimming a linked vertex set. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}

/-- Counts of edges between a fresh point and an existing set. -/
def contact (F : D → B → Prop) (x : B) (T : Finset D) (p : D) :=
    degree F (inside F x (insert p T)) p

lemma contact_pos (m : Mesh F) (a : Near F x p q) (hq : q ∈ T) :
    0 < contact F x T p := by
  obtain ⟨i,n,g⟩ := a
  exact card_pos.mpr ⟨i,mem_part.mpr
    ⟨inside_pair m n g (mem_insert_self _ _) (mem_insert_of_mem hq),g.left⟩⟩

lemma contact_mono (F : D → B → Prop) (x : B) (p : D) (s : T ⊆ U) :
    contact F x T p ≤ contact F x U p :=
  Harbor.degree_mono _ (inside_mono (insert_subset_insert _ s)) _

lemma contact_zero (m : Mesh F) (n : ∀ q ∈ T, ¬Near F x p q) : contact F x T p = 0 := by
  by_contra ne
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨a,b⟩ := mem_part.mp hi
  obtain ⟨q,y⟩ := mate m b
  exact n q ((mem_insert.mp (inside_point a y.right)).resolve_left y.ne.symm) ⟨i,(in_iff.mp a).1,y⟩

lemma Link.add_pt (m : Mesh F) (l : Link F x T)
    (a : Near F x p q) (hq : q ∈ T) : Link F x (insert p T) := by
  have join (u : D) (h : u ∈ insert p T) : Same F (inside F x (insert p T)) u q := by
    rcases mem_insert.mp h with h|h
    · subst u
      obtain ⟨i,n,g⟩ := a
      exact Same.edge (inside_pair m n g (mem_insert_self _ _) (mem_insert_of_mem hq)) g.left g.right
    exact (l _ h _ hq).mono (inside_mono (subset_insert _ _))
  exact fun _ a _ b => (join _ a).trans (join _ b).symm

lemma Link.grow (m : Mesh F) (l : Link F x A) (s : T ⊆ A) (n : T.Nonempty) :
    (inside F x T).card + A.card ≤ (inside F x A).card + T.card := by
  suffices h : ∀ k : ℕ, ∀ U : Finset D, U ⊆ A → U.Nonempty → A.card ≤ U.card + k →
      (inside F x U).card + A.card ≤ (inside F x A).card + U.card from
    h A.card T s n (by omega)
  intro k
  induction k with
  | zero =>
    intro U sub _ le
    have := eq_of_subset_of_card_le sub (by omega)
    rw [this]
  | succ k ih =>
    intro U sub hu le
    by_cases q : A ⊆ U
    · rw [Subset.antisymm sub q]
    obtain ⟨p,hp,w,hw,nw,a⟩ := l.cross m hu ⟨sub,q⟩
    have g := ih (insert w U) (insert_subset hw sub) (insert_nonempty _ _)
      (by rw [card_insert_of_notMem nw];omega)
    have pos := contact_pos m a.symm hp
    unfold contact at pos
    rw [card_insert_of_notMem nw,insert_degrees _ _ _ _ nw] at g
    omega

/-- A nonempty connected set with one fewer internal edge than points. -/
structure Tree (F : D → B → Prop) (x : B) (T : Finset D) : Prop where
  link : Link F x T
  size : (inside F x T).card + 1 = T.card

lemma Tree.has (h : Tree F x T) : T.Nonempty :=
  card_pos.mp (by have := h.size;omega)

lemma Tree.thin (h : Tree F x T) (m : Mesh F) (s : W ⊆ T) (n : W.Nonempty) :
    (inside F x W).card < W.card := by
  have a := h.link.grow m s n
  have b := h.size
  omega

lemma Tree.subtree (h : Tree F x T) (m : Mesh F) (s : W ⊆ T)
    (eq : (inside F x W).card + 1 = W.card) :
    Tree F x W := by
  refine ⟨?_,eq⟩
  intro u hu v hv
  let L := piece F x W u
  have r : Region F x W L := piece_region m x W u
  by_contra bad
  have known : u ∈ L := piece_here _ _ hu
  have outside : v ∉ L := fun w => bad (mem_piece.mp w).2
  have a := h.thin m (Subset.trans r.sub s) ⟨u,known⟩
  have b := h.thin m (Subset.trans (sdiff_subset (s:=W) (t:=L)) s)
    ⟨v,mem_sdiff.mpr ⟨hv,outside⟩⟩
  have sub : inside F x W ⊆ inside F x L ∪ inside F x (W \ L) := by
    intro i hi
    obtain ⟨p,q,d,val⟩ := tips_pair m i
    have g : Edge F i p q := ⟨(val _).mpr (.inl rfl),(val _).mpr (.inr rfl),d⟩
    have hp := inside_point hi g.left
    have hq := inside_point hi g.right
    have ne := (in_iff.mp hi).1
    have y : Near F x p q := ⟨i,ne,g⟩
    by_cases pL : p ∈ L
    · exact mem_union_left _ (inside_pair m ne g pL (r.stop _ pL _ hq y))
    have qL : q ∉ L := fun f => pL (r.stop _ f _ hp y.symm)
    exact mem_union_right _ (inside_pair m ne g (mem_sdiff.mpr ⟨hp,pL⟩) (mem_sdiff.mpr ⟨hq,qL⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card r.sub
  omega


end
end Gillibert.Line.Signal.Bike
end

section
/-! Minimal induced sets carrying two independent cycles. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- A witness to the excess of one edge over points. -/
def Dense (F : D → B → Prop) (x : B) (A : Finset D) :=
    (inside F x A).card = A.card + 1

/-- Absence of such excess even after restriction. -/
def Sparse (F : D → B → Prop) (x : B) (A : Finset D) :=
    ∀ W ⊆ A, (inside F x W).card ≤ W.card

structure Heart (F : D → B → Prop) (x : B) (W : Finset D) : Prop where
  dense : Dense F x W
  small : ∀ U ⊂ W, (inside F x U).card ≤ U.card

namespace Board
variable (a : Board F x A O t) (m : Mesh F)
include a m

lemma number (hp : p ∈ A) :
    (away F O p).card = 1 + (if p = t then 1 else 0) := by
  have := a.arrows.three m p
  rw [a.count] at this
  by_cases e : p = t <;> simp [e,hp] at this ⊢ <;> omega

lemma sum_number (s : W ⊆ A) :
    ∑ p ∈ W, (away F O p).card = W.card + (if t ∈ W then 1 else 0) := by
  rw [sum_congr rfl (fun p hp => a.number m (s hp)),sum_add_distrib]
  simp

lemma bound (s : W ⊆ A) : (inside F x W).card ≤ W.card + (if t ∈ W then 1 else 0) :=
  (a.arrows.count m W).trans_eq (a.sum_number m s)

lemma tip_of_dense (s : W ⊆ A) (d : Dense F x W) : t ∈ W := by
  by_contra no
  have := a.bound m s
  rw [if_neg no,d] at this
  omega

lemma dense : Dense F x A := by
  have r := a.arrows.closed m (W:=A)
    (fun _ _ _ _ y n => a.arrows.on (a.arrows.other y n))
  rwa [a.sum_number m Subset.rfl,if_pos a.tip] at r

lemma heart : ∃ W ⊆ A, Heart F x W := by
  let Z := A.powerset.filter (Dense F x)
  have non : Z.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,a.dense m⟩⟩
  obtain ⟨W,hW,least⟩ := exists_min_image Z Finset.card non
  have s := mem_powerset.mp (mem_filter.mp hW).1
  refine ⟨W,s,(mem_filter.mp hW).2,?_⟩
  intro U r
  by_contra! h
  have y := Subset.trans r.1 s
  have b := a.bound m y
  have d : Dense F x U := by unfold Dense; split at b <;> omega
  exact (card_lt_card r).not_ge (least _ (mem_filter.mpr ⟨mem_powerset.mpr y,d⟩))

end Board

namespace Heart
variable (a : Heart F x W) (m : Mesh F)
include a

lemma two (hp : p ∈ W) : 2 ≤ degree F (inside F x W) p := by
  have d := a.dense
  unfold Dense at d
  have lt := a.small _ (erase_ssubset hp)
  have := erase_degrees F x W hp
  have := card_erase_add_one hp
  omega

include m in
lemma branches :
    ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ degree F (inside F x W) p = 3 ∧
      degree F (inside F x W) q = 3 := by
  let b := fun u => degree F (inside F x W) u = 3
  have eq (u) (hu : u ∈ W) : degree F (inside F x W) u = 2 + if b u then 1 else 0 := by
    have := a.two hu
    have := cap m (inside F x W) u
    unfold b
    split <;> omega
  have size := degree_total m x W
  rw [sum_congr rfl eq,sum_add_distrib,← card_filter,sum_const,nsmul_eq_mul,a.dense] at size
  simp only [Nat.cast_id] at size
  rw [Nat.add_mul,one_mul] at size
  have k := Nat.add_left_cancel size
  obtain ⟨p,q,d,y⟩ := card_eq_two.mp k
  have h : p ∈ W.filter b := by rw [y];simp
  have g : q ∈ W.filter b := by rw [y];simp
  exact ⟨p,(mem_filter.mp h).1,q,(mem_filter.mp g).1,d,(mem_filter.mp h).2,(mem_filter.mp g).2⟩

end Heart



end
end Gillibert.Line.Signal.Bike
end

section
/-! Counting the edges at a boundary of a vertex set. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- Internal links of A crossing T. -/
def cut (F : D → B → Prop) (x : B) (A T : Finset D) :=
    inside F x A \ (inside F x T ∪ inside F x (A \ T))

variable {C : Finset B}

lemma cut_iff (m : Mesh F) (s : T ⊆ A) :
    i ∈ cut F x A T ↔ i ≠ x ∧ ∃ p ∈ T, ∃ q ∈ A, q ∉ T ∧ Edge F i p q := by
  constructor
  · intro h
    obtain ⟨hi,out⟩ := mem_sdiff.mp h
    have ne := (in_iff.mp hi).1
    obtain ⟨p,q,d,val⟩ := tips_pair m i
    have g : Edge F i p q := ⟨(val _).mpr (.inl rfl),(val _).mpr (.inr rfl),d⟩
    have hp := inside_point hi g.left
    have hq := inside_point hi g.right
    by_cases pT : p ∈ T
    · exact ⟨ne,p,pT,q,hq,fun a => out (mem_union_left _ (inside_pair m ne g pT a)),g⟩
    have qT : q ∈ T := by
      by_contra n
      exact out (mem_union_right _ (inside_pair m ne g (mem_sdiff.mpr ⟨hp,pT⟩)
        (mem_sdiff.mpr ⟨hq,n⟩)))
    exact ⟨ne,q,qT,p,hp,pT,g.symm⟩
  rintro ⟨ne,p,hp,q,hq,nq,g⟩
  refine mem_sdiff.mpr ⟨inside_pair m ne g (s hp) hq,?_⟩
  intro hi
  rcases mem_union.mp hi with a|a
  · exact nq (inside_point a g.right)
  exact (mem_sdiff.mp (inside_point a g.left)).2 hp

lemma cut_size (m : Mesh F) (s : T ⊆ A) :
    (inside F x A).card =
      (inside F x T).card + (inside F x (A \ T)).card + (cut F x A T).card := by
  have ab : Disjoint (inside F x T) (inside F x (A \ T)) := by
    refine disjoint_left.mpr fun i a b => ?_
    obtain ⟨p,_,_,h⟩ := tips_pair m i
    have k : F p i := (h _).mpr (.inl rfl)
    exact (mem_sdiff.mp (inside_point b k)).2 (inside_point a k)
  have both : inside F x T ∪ inside F x (A \ T) ⊆ inside F x A :=
    union_subset (inside_mono s) (inside_mono sdiff_subset)
  unfold cut
  rw [← card_union_of_disjoint ab,add_comm]
  exact (card_sdiff_add_card_eq_card both).symm

lemma cut_shrink (m : Mesh F) (s : T ⊆ A) (b : W ⊆ A) :
    cut F x W (T ∩ W) ⊆ cut F x A T := by
  intro i hi
  obtain ⟨ne,p,hp,q,hq,nq,g⟩ := (cut_iff m inter_subset_right).mp hi
  exact (cut_iff m s).mpr ⟨ne,p,(mem_inter.mp hp).1,q,b hq,
    fun a => nq (mem_inter.mpr ⟨a,hq⟩),g⟩

lemma cut_degrees (m : Mesh F) (s : T ⊆ A) :
    ∑ p ∈ T, degree F (inside F x A) p =
      (inside F x T).card * 2 + (cut F x A T).card := by
  have diff p := sub_degree (I:=F) (A:=inside F x T) (B:=inside F x A)
    (inside_mono s) p
  let L := inside F x A \ inside F x T
  have eq (p) (_ : p ∈ T) : degree F (inside F x A) p =
      degree F (inside F x T) p + degree F L p := diff p
  rw [sum_congr rfl eq,sum_add_distrib,degree_total m]
  congr 1
  unfold degree part
  simp only [card_filter]
  rw [sum_comm]
  have sub : cut F x A T ⊆ L := by
    intro i hi
    have h := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨h.1,fun a => h.2 (mem_union_left _ a)⟩
  rw [← sum_subset sub]
  · have one (i) (hi : i ∈ cut F x A T) :
        (∑ p ∈ T, if F p i then 1 else 0 : ℕ) = 1 := by
      obtain ⟨_,p,hp,q,_,nq,g⟩ := (cut_iff m s).mp hi
      rw [sum_eq_single_of_mem p hp]
      · simp [g.left]
      intro z hz ne
      have n : ¬F z i := fun a => (g.ends m a).elim ne (fun h => nq (h ▸ hz))
      simp [n]
    rw [sum_congr rfl one]
    simp
  intro i hi n
  apply sum_eq_zero
  intro p hp
  have no : ¬F p i := by
    intro ip
    obtain ⟨q,g⟩ := mate m ip
    have u := mem_sdiff.mp hi
    have ne := (in_iff.mp u.1).1
    have qn : q ∉ T := fun h => u.2 (inside_pair m ne g hp h)
    exact n ((cut_iff m s).mpr ⟨ne,p,hp,q,inside_point u.1 g.right,qn,g⟩)
  simp [no]


end
end Gillibert.Line.Signal.Bike
end

section
/-! Dropping a tip whose incoming contact belongs to another active center. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

omit [Fintype D] in
lemma Board.sole (a : Board F x A O t) (h : O t i) (g : O t j) : i = j := by
  obtain ⟨k,w⟩ := card_eq_one.mp
    (show (owned O t).card = 1 by rw [a.count,if_pos rfl])
  have b : i ∈ owned O t := mem_owned.mpr h
  have c : j ∈ owned O t := mem_owned.mpr g
  rw [w,mem_singleton] at b c
  exact b.trans c.symm

omit [Fintype D] in
lemma Board.incoming (a : Board F x A O t) : ∃ i, O t i := by
  obtain ⟨i,q⟩ := card_pos.mp
    (show 0 < (owned O t).card by rw [a.count,if_pos rfl];decide)
  exact ⟨i,mem_owned.mp q⟩

/-- After a drop, the old incoming neighbor has no outward slot. -/
structure Root (F : D → B → Prop) (x : B) (A : Finset D)
    (O : D → B → Prop) (p : D) : Prop where
  arrows : Arrows F x A O
  root : p ∈ A
  out : ∀ u ∈ A, (away F O u).card = if u = p then 0 else 1

lemma Board.drop (a : Board F x A O t) (m : Mesh F)
    (h : O t i) (n : i ≠ x) (g : Edge F i t p) (hp : p ∈ A) :
    Root F x (A.erase t) (assign O i p) p := by
  have nt : p ≠ t := g.ne.symm
  have cut : Arrows F x (A.erase t) (assign O i p) := by
    constructor
    · intro u e a'
      by_cases eq : e = i
      · have : u = p := by simpa [assign,eq] using a'
        exact eq.symm ▸ this.symm ▸ g.right
      exact a.here (by simpa [assign,eq] using a')
    · intro u b
      simp only [assign,if_neg n.symm]
      exact a.both b
    · intro e u v y ne
      by_cases eq : e = i
      · subst e
        simp only [assign]
        have := g.ends m y.left
        have := g.ends m y.right
        have := y.ne
        grind
      simp only [assign,if_neg eq]
      exact a.one y ne
    intro u e b
    by_cases eq : e = i
    · have : u = p := by simpa [assign,eq] using b
      exact mem_erase.mpr ⟨by rwa [this],this.symm ▸ hp⟩
    have old : O u e := by simpa [assign,eq] using b
    exact mem_erase.mpr ⟨by rintro rfl; exact eq (a.sole old h),a.arrows.on old⟩
  refine ⟨cut,mem_erase.mpr ⟨nt,hp⟩,?_⟩
  intro u hu
  obtain ⟨ne,old⟩ := mem_erase.mp hu
  have card := a.number m old
  rw [if_neg ne] at card
  by_cases eq : u = p
  · subst u
    have np : ¬O p i := (a.one g n).mp h
    have out : i ∈ away F O p := away_iff.mpr ⟨g.right,np⟩
    have plus : away F (assign O i p) p = (away F O p).erase i := by
      ext j
      by_cases z : j = i <;> simp [mem_erase,away_iff,assign,z]
    rw [plus,if_pos rfl]
    have := card_erase_add_one out
    omega
  have fix : away F (assign O i p) u = away F O u := by
    ext j
    by_cases z : j = i
    · subst j
      have no : ¬F u i := fun b => (g.ends m b).elim ne eq
      simp [away_iff,no]
    simp [away_iff,assign,z]
  rw [fix,if_neg eq,card]

namespace Root
variable (h : Root F x A O p) (m : Mesh F)
include h m

lemma tree :
    Tree F x (piece F x A p) := by
  have r := piece_region m x A p
  refine ⟨r.link,?_⟩
  have pA := piece_here F x h.root
  have y := h.arrows.region_count m r
  have eq : ∀ u ∈ piece F x A p, (away F O u).card + (if u = p then 1 else 0) = 1 := by
    intro u hu
    rw [h.out _ (r.sub hu)]
    split <;> decide
  have b := sum_congr rfl eq
  simp only [sum_add_distrib,← y] at b
  simpa [pA] using b

lemma sparse : Sparse F x A := by
  intro T s
  refine (h.arrows.count m T).trans ?_
  calc
    _ ≤ ∑ _u ∈ T, (1:ℕ) := sum_le_sum fun u hu => by rw [h.out _ (s hu)];split <;> decide
    _ = _ := by simp

lemma count : (inside F x A).card + 1 = A.card := by
  have y := h.arrows.closed m (W:=A)
    (fun _ _ _ _ g n => h.arrows.on (h.arrows.other g n))
  have eq (u) (hu : u ∈ A) :
      (away F O u).card + (if u = p then 1 else 0) = 1 := by
    rw [h.out _ hu]
    split <;> decide
  have b := sum_congr rfl eq
  simp only [sum_add_distrib,← y] at b
  simpa [h.root] using b

end Root

end
end Gillibert.Line.Signal.Bike
end

section
/-! The tip game with a possible pinned center and exceptional leaf contacts. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- Basic motions shared by ordinary and restricted games. -/
structure Play (F : D → B → Prop) (x : B) (V : Positions D B) : Prop where
  start : ∃ A O t, V A O t
  board : ∀ ⦃A O t⦄, V A O t → Board F x A O t
  pivot : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → ¬O t e →
    V A (assign O e t) u

/-- A pinned center is always active. A protected center is never dropped
in the chain of exchanges. The indirect exchange only needs to be
available if the incoming slot could have been outgoing. -/
structure Rules (F : D → B → Prop) (x : B) (V : Positions D B)
    (pin protect : D → Prop) : Prop extends Play F x V where
  unique : ∀ ⦃p q⦄, pin p → pin q → p = q
  fixed : ∀ ⦃A O t p⦄, V A O t → pin p → p ∈ A
  direct : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → O t e → u ∉ A → ¬protect t →
    V (exchange A t u) (assign O e u) u
  via : ∀ ⦃A O t e p⦄, V A O t → Edge F e t p → O t e → e ≠ x → p ∈ A →
    ¬pin t → ¬protect p → (∃ P, V A P t ∧ ¬P t e) →
    ∃ c, c ≠ e ∧ O p c ∧ (c = x ∨
      ∃ j, Edge F c p j ∧ j ∉ A ∧ V (exchange A t j) (assign (assign O e p) c j) j)

/-- At most one neighbor of any hub is unavailable for exchanges. -/
def Restricted (F : D → B → Prop) (x : B) (protect : D → Prop) : Prop :=
  ∀ ⦃i j u p q⦄, Edge F i u p → Edge F j u q →
    (F p x ∨ protect p) → (F q x ∨ protect q) → i = j

def SafeSweep (F : D → B → Prop) (x : B) (V : Positions D B) (protect : D → Prop) (A : Finset D)
    (O : D → B → Prop) (t : D) : Prop :=
  ∃ (R : Finset B) (H : Finset D), Ring F R ∧ x ∉ R ∧ t ∈ points F R ∧ t ∉ H ∧
    (∀ i ∈ R, ∀ u v, Edge F i u v → (u ∈ H ↔ v ∉ H)) ∧
    (∀ i ∈ R, ∀ u ∈ H, F u i → O u i) ∧
    (∀ w ∈ points F R, w ∉ H → w ≠ t → w ∉ A) ∧
    (∀ w ∈ points F R, w ∉ H → ¬protect w) ∧
    (∀ i ∈ R, ∃ t p, Edge F i t p ∧ ¬protect p ∧ ∃ A O P, V A O t ∧ p ∈ A ∧ O t i ∧ V A P t ∧ ¬P t i) ∧
    (∀ w ∈ points F R, w ∈ H → ∃ A O t, V A O t ∧ w ∉ A)

def Flexible : Prop :=
  ∀ (D B : Type) [Fintype D] [Fintype B] (F : D → B → Prop) (x : B)
    (V : Positions D B) (pin protect : D → Prop), Mesh F → Separate F →
    Restricted F x protect → Rules F x V pin protect →
    ∃ A O t, V A O t ∧ SafeSweep F x V protect A O t

omit [Fintype D] in
lemma Moves.rules (a : Moves F x V) : Rules F x V (fun _ => False) (fun _ => False) :=
  ⟨⟨a.start,a.board,a.pivot⟩,fun ⦃_ _⦄ h => h.elim,fun ⦃_ _ _ _⦄ _ h => h.elim,
    fun ⦃_ _ _ _ _⦄ b g o n _ => a.direct b g o n,fun ⦃_ _ _ _ _⦄ b g o n k _ _ _ => a.via b g o n k⟩

omit [Fintype B] in
lemma SafeSweep.forget {protect : D → Prop} (h : SafeSweep F x V protect A O t) :
    Sweeps F x A O t := by
  obtain ⟨R,H,a,b,c,d,e,f,g,_⟩ := h
  exact ⟨R,H,a,b,c,d,e,f,g⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! Pivot orbits and their outward closure. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- Only exchanges with both successive tips inside W are admitted here. -/
inductive Journey (F : D → B → Prop) (W : Finset D) (O : D → B → Prop) (t : D) :
    (D → B → Prop) → D → Prop
  | start : t ∈ W → Journey F W O t O t
  | move {P : D → B → Prop} {i : B} {u v : D} : Journey F W O t P u → Edge F i u v → ¬P u i → v ∈ W →
      Journey F W O t (assign P i u) v

def visited (F : D → B → Prop) (W : Finset D) (O : D → B → Prop) (t : D) :=
    W.filter fun u => ∃ P, Journey F W O t P u


lemma visited_sub : visited F W O t ⊆ W := filter_subset _ _


lemma Journey.contains (a : Journey F W O t P u) : u ∈ visited F W O t := by
  refine mem_filter.mpr ⟨?_,P,a⟩
  cases a with
  | start h => exact h
  | move _ _ _ h => exact h

omit [Fintype D] in
lemma Journey.play (m : Play F x V) (b : V A O t)
    (a : Journey F W O t P u) : V A P u := by
  induction a with
  | start => exact b
  | move _ g n _ ih => exact m.pivot ih g n

lemma Journey.fixed (m : Mesh F) (a : Journey F W O t P u)
    (hv : v ∉ visited F W O t) (f : F v e) (p : D) : P p e = O p e := by
  induction a with
  | start => rfl
  | @move Q i y z old g n hz ih =>
    have ne : e ≠ i := by
      intro q
      subst i
      rcases g.ends m f with rfl|rfl
      · exact hv old.contains
      exact hv (old.move g n hz).contains
    simpa only [assign,if_neg ne] using ih

lemma visited_dense (m : Mesh F) (b : Board F x A O t)
    (ht : t ∈ W) (s : W ⊆ A)
    (stop : ∀ ⦃P u i v⦄, Journey F W O t P u → Edge F i u v → ¬P u i → v ∈ W) :
    Dense F x (visited F W O t) := by
  have h := (Journey.start (F:=F) (O:=O) ht).contains
  have out : ∀ y ∈ visited F W O t, ∀ i z, Edge F i y z → ¬O y i →
      z ∈ visited F W O t := by
    intro y hy i z g n
    by_contra v
    obtain ⟨P,a⟩ := (mem_filter.mp hy).2
    have q : ¬P y i := by rw [a.fixed m v g.right y];exact n
    exact v (a.move g q (stop a g q)).contains
  exact (b.arrows.closed m out).trans ((b.sum_number m (Subset.trans visited_sub s)).trans
    (by rw [if_pos h]))

lemma Play.leave (a : Play F x V) (m : Mesh F) (b : V A O t)
    (ht : t ∈ W) (s : W ⊆ A) (thin : Sparse F x W) :
    ∃ P u i v, Journey F W O t P u ∧ Edge F i u v ∧ ¬P u i ∧ v ∉ W := by
  by_contra! h
  have y := visited_dense m (a.board b) ht s (fun ⦃_ _ _ _⦄ => h _ _ _ _)
  have := thin _ (visited_sub (F:=F) (W:=W) (O:=O) (t:=t))
  unfold Dense at y
  omega

lemma Play.roam (a : Play F x V) (m : Mesh F) (b : V A O t)
    (h : Heart F x W) (s : W ⊆ A) (hu : u ∈ W) :
    ∃ P, V A P u := by
  have ht := (a.board b).tip_of_dense m s h.dense
  have stop : ∀ ⦃P y i z⦄, Journey F W O t P y → Edge F i y z → ¬P y i → z ∈ W := by
    intro P y i z p g n
    exact (a.board (a.pivot (p.play a b) g n)).tip_of_dense m s h.dense
  have d := visited_dense m (a.board b) ht s stop
  have hy : u ∈ visited F W O t := by
    by_contra no
    have lt : visited F W O t ⊂ W := ⟨visited_sub,fun w => no (w hu)⟩
    have := h.small _ lt
    unfold Dense at d
    omega
  obtain ⟨P,y⟩ := (mem_filter.mp hy).2
  exact ⟨P,y.play a b⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! The tree left by dropping a tip and the possible replacement tips. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- A configuration just after the tip was dropped. -/
structure Red (F : D → B → Prop) (x : B) (A T : Finset D) : Prop where
  region : Region F x A T
  tree : Tree F x T
  sparse : Sparse F x A
  count : (inside F x A).card + 1 = A.card

/-- A hub from which one can expose a chosen leaf of the red tree. -/
def Good (F : D → B → Prop) (x : B) (V : Positions D B)
    (A T : Finset D) (t : D) : Prop :=
  t ∉ A ∧ ∃ O i p, V (insert t A) O t ∧ i ≠ x ∧ Edge F i t p ∧ p ∈ T ∧ O t i

/-- The dropped site t was a full branch of a minimum dense set. -/
structure Lobe (F : D → B → Prop) (x : B) (V : Positions D B)
    (A W : Finset D) (t : D) (T : Finset D) : Prop where
  red : Red F x (A.erase t) T
  good : Good F x V (A.erase t) T t
  tip : t ∈ W
  full : degree F (inside F x W) t = 3

lemma Play.drop (a : Play F x V) (m : Mesh F) (b : V A O t)
    (h : Heart F x W) (s : W ⊆ A)
    (hu : u ∈ W) (full : degree F (inside F x W) u = 3) :
    ∃ T, Lobe F x V A W u T := by
  obtain ⟨P,vP⟩ := a.roam m b h s hu
  have B := a.board vP
  obtain ⟨i,hi⟩ := B.incoming
  obtain ⟨p,g⟩ := mate m (B.here hi)
  have f := full_edge m full g.left
  have n := (in_iff.mp f).1
  have hp := s (inside_point f g.right)
  have d := B.drop m hi n g hp
  refine ⟨piece F x (A.erase u) p,
    ⟨piece_region m _ _ _,d.tree m,d.sparse m,d.count m⟩,?_,hu,full⟩
  refine ⟨notMem_erase _ _,P,i,p,?_,n,g,piece_here _ _ d.root,hi⟩
  rwa [insert_erase (s hu)]

namespace Good

omit [Fintype D] [Fintype B] in
lemma fresh (a : Good F x V A T t) : t ∉ A := a.1

omit [Fintype D] [Fintype B] in
lemma play (a : Good F x V A T t) : ∃ O, V (insert t A) O t := by
  obtain ⟨_,O,_,_,b,_⟩ := a
  exact ⟨O,b⟩

lemma all (a : Good F x V A T t) (m : Mesh F) (game : Play F x V)
    (s : T ⊆ A) (g : Edge F i t p) : i ≠ x ∧ p ∈ A := by
  obtain ⟨_,O,e,q,b,n,f,hq,keep⟩ := a
  have B := game.board b
  have ne : i ≠ x := by
    intro w
    have := B.sole keep (B.both (w ▸ g.left))
    exact n this
  refine ⟨ne,?_⟩
  by_cases k : O t i
  · have eq := B.sole keep k
    subst i
    exact ((g.ends m f.right).resolve_left f.ne.symm) ▸ s hq
  have pa := B.arrows.on (B.arrows.other g k)
  exact (mem_insert.mp pa).resolve_left g.ne.symm

lemma full (a : Good F x V A T t) (m : Mesh F) (game : Play F x V)
    (s : T ⊆ A) : contact F x A t = 3 := by
  apply degree_of_all m
  intro i h
  obtain ⟨p,g⟩ := mate m h
  obtain ⟨n,hp⟩ := a.all m game s g
  exact inside_pair m n g (mem_insert_self _ _) (mem_insert_of_mem hp)

end Good

end
end Gillibert.Line.Signal.Bike
end

section
/-! Counting the contacts from a bicycle branch to its red tree. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

namespace Heart
variable (h : Heart F x W) (m : Mesh F)
include h m

lemma boundary_lower (s : T ⊆ W) (e : (inside F x T).card < T.card) :
    2 ≤ (cut F x W T).card := by
  have b : T.card * 2 ≤ ∑ p ∈ T, degree F (inside F x W) p := by
    calc
      _ = ∑ _p ∈ T, (2:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun _ hp => h.two (s hp)
  rw [cut_degrees m s] at b
  omega

lemma branch_lower (s : T ⊆ W) (e : (inside F x T).card < T.card) (hp : p ∈ T)
    (b : degree F (inside F x W) p = 3) : 3 ≤ (cut F x W T).card := by
  have z : T.card * 2 < ∑ p ∈ T, degree F (inside F x W) p := by
    calc
      _ = ∑ _p ∈ T, (2:ℕ) := by simp
      _ < _ := sum_lt_sum (fun _ hu => h.two (s hu)) ⟨p,hp,by omega⟩
  rw [cut_degrees m s] at z
  omega

lemma branch_away (s : W ⊆ A) (tree : Tree F x T) (sub : T ⊆ A)
    (c : (cut F x A T).card ≤ 2) (hp : p ∈ W) (b : degree F (inside F x W) p = 3) :
    p ∉ T := by
  intro pt
  have y := mem_inter.mpr ⟨pt,hp⟩
  have z := h.branch_lower m inter_subset_right (tree.thin m inter_subset_left ⟨p,y⟩) y b
  exact (by decide : ¬3 ≤ 2)
    (z.trans ((card_le_card (cut_shrink m sub s)).trans c))

end Heart

namespace Lobe
variable (a : Lobe F x V A W t T)
include a

lemma sub : T ⊆ A := Subset.trans a.red.region.sub (erase_subset _ _)
lemma out : t ∉ T := fun h => notMem_erase _ _ (a.red.region.sub h)

lemma ends (m : Mesh F) (s : W ⊆ A) :
    cut F x A T = part F (inside F x (insert t T)) t := by
  ext i
  rw [cut_iff m a.sub,mem_part]
  constructor
  · rintro ⟨n,p,hp,q,hq,k,g⟩
    have e : q = t := by
      by_contra v
      exact k (a.red.region.stop _ hp _ (mem_erase.mpr ⟨v,hq⟩) ⟨i,n,g⟩)
    subst q
    exact ⟨inside_pair m n g (mem_insert_of_mem hp) (mem_insert_self _ _),g.right⟩
  rintro ⟨h,iF⟩
  obtain ⟨p,g⟩ := mate m iF
  have hp := (mem_insert.mp (inside_point h g.right)).resolve_left g.ne.symm
  exact ⟨(in_iff.mp h).1,p,hp,t,s a.tip,a.out,g.symm⟩

lemma size (m : Mesh F) (s : W ⊆ A) : (cut F x A T).card = contact F x T t := by
  rw [a.ends m s]
  rfl

lemma two (m : Mesh F) (s : W ⊆ A) (h : Heart F x W) : 2 ≤ contact F x T t := by
  obtain ⟨_,_,i,p,_,_,g,hp,_⟩ := a.good
  have y : p ∈ T ∩ W :=
    mem_inter.mpr ⟨hp,inside_point (full_edge m a.full g.left) g.right⟩
  have c := h.boundary_lower m inter_subset_right (a.red.tree.thin m inter_subset_left ⟨p,y⟩)
  rw [← a.size m s]
  exact c.trans (card_le_card (cut_shrink m a.sub s))

lemma together (m : Mesh F) (s : W ⊆ A) (hp : p ∈ T) :
    Same F (inside F x A) p t := by
  obtain ⟨_,_,i,q,_,n,g,hq,_⟩ := a.good
  have y := (a.red.region.link _ hp _ hq).mono (inside_mono a.sub)
  exact y.trans (Same.edge (inside_pair m n g (s a.tip) (a.sub hq)) g.right g.left)

end Lobe

end
end Gillibert.Line.Signal.Bike
end

section
/-! Representatives for the components of an active board. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- Representatives of connected components; duplicate representatives are allowed. -/
structure Covers (F : D → B → Prop) (x : B) (A S : Finset D) : Prop where
  sub : S ⊆ A
  hits : ∀ p ∈ A, ∃ q ∈ S, Same F (inside F x A) p q

def Quota (F : D → B → Prop) (x : B) (V : Positions D B) (n : ℕ) : Prop :=
  ∀ ⦃A O t S⦄, V A O t → Covers F x A S → n ≤ S.card

structure Optimal (F : D → B → Prop) (x : B) (V : Positions D B)
    (n : ℕ) (A W : Finset D) : Prop where
  play : ∃ O t, V A O t
  pay : ∃ S, Covers F x A S ∧ S.card ≤ n
  core : Heart F x W
  sub : W ⊆ A

lemma minimum (m : Mesh F) (a : Play F x V) :
    ∃ n, Quota F x V n ∧ ∃ A W, Optimal F x V n A W := by
  let ok : ℕ → Prop := fun n => ∃ A O t S, V A O t ∧ Covers F x A S ∧ S.card = n
  have yes : ∃ n, ok n := by
    obtain ⟨A,O,t,b⟩ := a.start
    exact ⟨A.card,A,O,t,A,b,⟨Subset.rfl,fun _ hp => ⟨_,hp,Same.refl _ _ _⟩⟩,rfl⟩
  let n := Nat.find yes
  have low : Quota F x V n := by
    intro A O t S hv c
    exact Nat.find_min' yes ⟨A,O,t,S,hv,c,rfl⟩
  obtain ⟨A,O,t,S,hv,c,y⟩ := Nat.find_spec yes
  obtain ⟨W,s,h⟩ := (a.board hv).heart m
  exact ⟨n,low,A,W,⟨O,t,hv⟩,⟨S,c,y.le⟩,h,s⟩

variable {L S : Finset D} {n : ℕ}

lemma Covers.distinct (c : Covers F x A S) (q : Quota F x V n) (b : V A O t)
    (low : S.card ≤ n) (pS : p ∈ S) (uS : u ∈ S)
    (h : Same F (inside F x A) p u) : p = u := by
  by_contra d
  have smaller : Covers F x A (S.erase u) := by
    refine ⟨Subset.trans (erase_subset _ _) c.sub,?_⟩
    intro w hw
    obtain ⟨r,hr,l⟩ := c.hits _ hw
    by_cases v : r = u
    · subst r
      exact ⟨p,mem_erase.mpr ⟨d,pS⟩,l.trans h.symm⟩
    exact ⟨r,mem_erase.mpr ⟨v,hr⟩,l⟩
  have := q b smaller
  have := card_erase_add_one uS
  omega

lemma Covers.restrict (c : Covers F x A S) (s : U ⊆ A)
    (inject : ∀ p ∈ U, ∀ q ∈ U, Same F (inside F x A) p q → Same F (inside F x U) p q) :
    ∃ R, Covers F x U R ∧ R.card ≤ S.card := by
  let Z := S.filter fun r => ∃ p ∈ U, Same F (inside F x A) p r
  have defn : ∀ z : Z, ∃ p ∈ U, Same F (inside F x A) p z.val :=
    fun z => (mem_filter.mp z.property).2
  choose f mf hf using defn
  refine ⟨univ.image f,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact mf _
  · intro u hu
    obtain ⟨r,hr,eq⟩ := c.hits _ (s hu)
    let z : Z := ⟨r,mem_filter.mpr ⟨hr,u,hu,eq⟩⟩
    exact ⟨f z,mem_image_of_mem f (mem_univ z),inject _ hu _ (mf z) (eq.trans (hf z).symm)⟩
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_coe]
  exact card_le_card (filter_subset _ _)

lemma Covers.expand (m : Mesh F) (c : Covers F x U S) (l : Link F x L)
    (insideL : p ∈ L) (outside : q ∈ U) (near : Near F x p q) :
    Covers F x (L ∪ U) S := by
  refine ⟨Subset.trans c.sub subset_union_right,?_⟩
  intro u hu
  rcases mem_union.mp hu with ul|uu
  · obtain ⟨r,hr,w⟩ := c.hits q outside
    obtain ⟨i,ne,a⟩ := near
    have ep := inside_pair m ne a (mem_union_left U insideL) (mem_union_right L outside)
    exact ⟨r,hr,((l _ ul _ insideL).mono (inside_mono subset_union_left)).trans
      ((Same.edge ep a.left a.right).trans (w.mono (inside_mono subset_union_right)))⟩
  obtain ⟨r,hr,w⟩ := c.hits _ uu
  exact ⟨r,hr,w.mono (inside_mono subset_union_right)⟩

lemma Covers.reflect (c : Covers F x U S) (m : Mesh F) (l : Link F x L)
    (insideL : p ∈ L) (outside : q ∈ U) (near : Near F x p q) (quota : Quota F x V n)
    (b : V (L ∪ U) O t) (low : S.card ≤ n) (hp : u ∈ U) (hq : v ∈ U)
    (same : Same F (inside F x (L ∪ U)) u v) : Same F (inside F x U) u v := by
  obtain ⟨s,hs,e⟩ := c.hits _ hp
  obtain ⟨w,hw,f⟩ := c.hits _ hq
  have big := c.expand m l insideL outside near
  have d : inside F x U ⊆ inside F x (L ∪ U) := inside_mono subset_union_right
  have eq := big.distinct quota b low hs hw ((e.symm.mono d).trans (same.trans (f.mono d)))
  subst w
  exact e.trans f.symm


end
end Gillibert.Line.Signal.Bike
end

section
/-! Keeping the outside components separate. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- The part outside a red tree consists of unicyclic components. -/
structure Outside (F : D → B → Prop) (x : B) (U : Finset D) : Prop where
  sparse : Sparse F x U
  size : (inside F x U).card = U.card

lemma Region.off (m : Mesh F) (r : Region F x A T) : cut F x A T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨n,p,hp,q,hq,k,g⟩ := (cut_iff m r.sub).mp hi
  exact k (r.stop _ hp _ hq ⟨i,n,g⟩)

lemma Red.outside (m : Mesh F) (r : Red F x A T) : Outside F x (A \ T) := by
  refine ⟨fun _ h => r.sparse _ (Subset.trans h sdiff_subset),?_⟩
  have b := cut_size (x:=x) m r.region.sub
  rw [r.region.off m,card_empty] at b
  have := r.count
  have := r.tree.size
  have := card_sdiff_add_card_eq_card r.region.sub
  omega

lemma cut_invariant (m : Mesh F) (s : T ⊆ A) (c : (cut F x A T).card ≤ 1)
    (hp : p ∈ A \ T) (hq : q ∈ A \ T)
    (h : Same F (inside F x A) p q) :
    Same F (inside F x (A \ T)) p q := by
  intro f hf
  let color : B → Bit := fun i =>
    if h : ∃ u ∈ A \ T, F u i then f h.choose else 0
  let k := ∑ i ∈ cut F x A T, color i
  have jump {a b} (at' : a ∈ T) (bo : b ∈ A \ T) (g : Near F x a b) :
      k = f b := by
    obtain ⟨i,n,y⟩ := g
    obtain ⟨ab,nb⟩ := mem_sdiff.mp bo
    have hi : i ∈ cut F x A T := (cut_iff m s).mpr ⟨n,a,at',b,ab,nb,y⟩
    have l : cut F x A T = {i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by rwa [card_singleton])).symm
    have ok : ∃ u ∈ A \ T, F u i := ⟨b,bo,y.right⟩
    have eq : ok.choose = b := (y.ends m ok.choose_spec.2).resolve_left
      (fun z => (mem_sdiff.mp ok.choose_spec.1).2 (z.symm ▸ at'))
    simp only [k,l,sum_singleton,color,dif_pos ok,eq]
  let g : D → Bit := fun u => if u ∈ T then k else f u
  have same : g p = g q := by
    apply (same_iff m).mp h
    intro a ha b hb k'
    by_cases at' : a ∈ T
    · by_cases bt : b ∈ T
      · simp [g,at',bt]
      simpa only [g,if_pos at',if_neg bt] using jump at' (mem_sdiff.mpr ⟨hb,bt⟩) k'
    by_cases bt : b ∈ T
    · simpa only [g,if_neg at',if_pos bt] using (jump bt (mem_sdiff.mpr ⟨ha,at'⟩) k'.symm).symm
    obtain ⟨i,n,y⟩ := k'
    have inside' := inside_pair m n y (mem_sdiff.mpr ⟨ha,at'⟩) (mem_sdiff.mpr ⟨hb,bt⟩)
    simpa only [g,if_neg at',if_neg bt] using hf i inside' _ _ y.left y.right
  simpa only [g,if_neg (mem_sdiff.mp hp).2,if_neg (mem_sdiff.mp hq).2] using same

variable {S : Finset D} {n : ℕ}

lemma Covers.strict (c : Covers F x A S) (m : Mesh F) (s : T ⊆ A) (ne : T.Nonempty)
    (k : (cut F x A T).card = 0) : ∃ B, Covers F x (A \ T) B ∧ B.card < S.card := by
  have stop : Stops F x A T := by
    rintro u hu v hv ⟨i,n,g⟩
    by_contra no
    have l : i ∈ cut F x A T := (cut_iff m s).mpr ⟨n,u,hu,v,hv,no,g⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨_,l⟩)) k
  refine ⟨S \ T,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨c.sub a,b⟩
  · intro p hp
    obtain ⟨q,hq,y⟩ := c.hits _ (mem_sdiff.mp hp).1
    have off : q ∉ T := fun a => (mem_sdiff.mp hp).2 (eq_if_stopped m a stop y.symm)
    exact ⟨q,mem_sdiff.mpr ⟨hq,off⟩,cut_invariant m s (by omega) hp
      (mem_sdiff.mpr ⟨c.sub hq,off⟩) y⟩
  obtain ⟨p,hp⟩ := ne
  obtain ⟨q,hq,e⟩ := c.hits _ (s hp)
  exact card_lt_card ⟨sdiff_subset,
    fun w => (mem_sdiff.mp (w hq)).2 (eq_if_stopped m hp stop e)⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! Separating the two cycles obtained from different branches. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {S : Finset D}

lemma Sparse.separate (h : Sparse F x A) (m : Mesh F) (s : T ⊆ A) (r : S ⊆ A)
    (d : Disjoint T S) (l : Link F x T)
    (e : T.card ≤ (inside F x T).card) (f : S.card ≤ (inside F x S).card)
    (ht : t ∈ T) (hu : u ∈ S) (same : Same F (inside F x A) t u) : False := by
  let L := piece F x (A \ S) t
  have g : Region F x (A \ S) L := piece_region m x _ _
  have sub : T ⊆ A \ S :=
    fun p a => mem_sdiff.mpr ⟨s a,disjoint_left.mp d a⟩
  have tl : t ∈ L := piece_here F x (sub ht)
  have st := g.include m l sub ht tl
  have span := g.link.grow m st ⟨t,ht⟩
  have dd : Disjoint L S := disjoint_left.mpr fun _ w => (mem_sdiff.mp (g.sub w)).2
  have big : L ∪ S ⊆ A := union_subset (Subset.trans g.sub sdiff_subset) r
  have w := h _ big
  have n : (cut F x (L ∪ S) L).card = 0 := by
    have q := cut_size (x:=x) m (show L ⊆ L ∪ S from subset_union_left)
    have z : (L ∪ S) \ L = S := by
      ext i
      rw [mem_sdiff,mem_union]
      exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨.inr a,disjoint_right.mp dd a⟩⟩
    rw [z] at q
    rw [card_union_of_disjoint dd] at w
    omega
  have stop : Stops F x A L := by
    rintro p hp q hq y
    by_cases qS : q ∈ S
    · obtain ⟨i,ne,b⟩ := y
      have c : i ∈ cut F x (L ∪ S) L :=
        (cut_iff m subset_union_left).mpr ⟨ne,p,hp,q,mem_union_right _ qS,
          disjoint_right.mp dd qS,b⟩
      exact False.elim ((Nat.ne_of_gt (card_pos.mpr ⟨i,c⟩)) n)
    exact g.stop _ hp _ (mem_sdiff.mpr ⟨hq,qS⟩) y
  exact disjoint_left.mp dd (eq_if_stopped m tl stop same) hu

namespace Lobe
variable (a : Lobe F x V A W t T)
include a

lemma cycle_count (two : 2 ≤ contact F x T t) :
    (insert t T).card ≤ (inside F x (insert t T)).card := by
  rw [card_insert_of_notMem a.out,insert_degrees _ _ _ _ a.out]
  have := a.red.tree.size
  unfold contact at two
  omega

lemma circle_link (m : Mesh F) : Link F x (insert t T) := by
  obtain ⟨_,_,i,p,_,n,g,hp,_⟩ := a.good
  exact a.red.region.link.add_pt m ⟨i,n,g⟩ hp

lemma apart (m : Mesh F) (core : Heart F x W) (s : W ⊆ A)
    (b : Lobe F x V A W u S) (ne : t ≠ u)
    (ct : contact F x T t = 2) (cu : contact F x S u = 2) :
    Disjoint (insert t T) (insert u S) := by
  have ut : u ∉ T := core.branch_away m s a.red.tree a.sub
    ((a.size m s).trans ct).le b.tip b.full
  have tu : t ∉ S := core.branch_away m s b.red.tree b.sub
    ((b.size m s).trans cu).le a.tip a.full
  have l : S ⊆ A.erase t := fun _ h => mem_erase.mpr ⟨by rintro rfl;exact tu h,b.sub h⟩
  apply disjoint_left.mpr
  intro p hp hq
  rcases mem_insert.mp hp with eq|w
  · subst p
    exact (mem_insert.mp hq).elim ne tu
  rcases mem_insert.mp hq with eq|v
  · subst p
    exact ut w
  have st := a.red.region.include m b.red.region.link l v w
  obtain ⟨_,_,i,q,_,n,g,hq,_⟩ := b.good
  exact ut (a.red.region.stop q (st hq) u (mem_erase.mpr ⟨ne.symm,s b.tip⟩)
    ⟨i,n,g.symm⟩)

end Lobe

end
end Gillibert.Line.Signal.Bike
end

section
/-! Marking a minimal cyclic set to preserve a pinned center. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {S Y : Finset D} {n : ℕ} {pin protect : D → Prop}

/-- Minimal nonempty subset with at least as many internal edges as sites. -/
structure Gem (F : D → B → Prop) (x : B) (Y : Finset D) : Prop where
  ne : Y.Nonempty
  large : Y.card ≤ (inside F x Y).card
  small : ∀ Z ⊂ Y, Z.Nonempty → (inside F x Z).card < Z.card

def Tagged (F : D → B → Prop) (x : B) (pin : D → Prop) (A : Finset D) :=
    ∃ Y ⊆ A, Gem F x Y ∧ ∃ p ∈ Y, pin p

lemma pick_gem (h : A.Nonempty) (b : A.card ≤ (inside F x A).card) :
    ∃ Y ⊆ A, Gem F x Y := by
  let L := A.powerset.filter fun Y => Y.Nonempty ∧ Y.card ≤ (inside F x Y).card
  have l : L.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,b⟩⟩
  obtain ⟨Y,y,k⟩ := exists_min_image L Finset.card l
  obtain ⟨s,e,f⟩ := mem_filter.mp y
  refine ⟨_,mem_powerset.mp s,e,f,?_⟩
  intro Z z ne
  by_contra! p
  exact (card_lt_card z).not_ge (k Z (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans z.1 (mem_powerset.mp s)),ne,p⟩))

lemma Gem.solid (g : Gem F x Y) (m : Mesh F) (hp : p ∈ Y) :
    2 ≤ degree F (inside F x Y) p := by
  have d := erase_degrees F x _ hp
  have k := g.large
  have z := card_erase_add_one hp
  by_cases n : (Y.erase p).Nonempty
  · have := g.small _ (erase_ssubset hp) n
    omega
  have eq : Y = {p} := by
    have := insert_erase hp
    rw [not_nonempty_iff_eq_empty.mp n] at this
    exact this.symm
  have no : inside F x Y = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨u,v,ne,y⟩ := tips_pair m i
    have pu := inside_point hi ((y u).mpr (.inl rfl))
    have pv := inside_point hi ((y v).mpr (.inr rfl))
    rw [eq,mem_singleton] at pu pv
    exact ne (pu.trans pv.symm)
  rw [no,eq,card_empty,card_singleton] at k
  omega

lemma Gem.stay (h : Gem F x Y) (m : Mesh F) (s : Y ⊆ A) (q : T ⊆ A)
    (low : (cut F x A T).card ≤ 1) (hp : p ∈ Y) (n : p ∉ T) :
    Y ⊆ A \ T := by
  have a : T ∩ Y ⊂ Y := ⟨inter_subset_right,fun f => n (mem_inter.mp (f hp)).1⟩
  have z := (card_le_card (cut_shrink (x:=x) m q s)).trans low
  have b := cut_size (x:=x) m a.1
  have v := card_sdiff_add_card_eq_card a.1
  have e := h.large
  refine fun w hw => mem_sdiff.mpr ⟨s hw,?_⟩
  intro y
  have k := mem_inter.mpr ⟨y,hw⟩
  have f := h.small _ a ⟨w,k⟩
  have c := h.small (Y \ (T ∩ Y)) ⟨sdiff_subset,
    fun r => (mem_sdiff.mp (r hw)).2 k⟩ ⟨p,mem_sdiff.mpr ⟨hp,fun z => n (mem_inter.mp z).1⟩⟩
  omega

lemma Lobe.gem (g : Lobe F x V A W t T) (m : Mesh F) (d : 2 ≤ contact F x T t) :
    ∃ Y ⊆ insert t T, Gem F x Y ∧ t ∈ Y := by
  obtain ⟨Y,s,b⟩ := pick_gem (insert_nonempty _ _) (g.cycle_count d)
  refine ⟨Y,s,b,?_⟩
  by_contra n
  have k : Y ⊆ T := fun _ h => (mem_insert.mp (s h)).resolve_left (by rintro rfl;exact n h)
  exact (g.red.tree.thin m k b.ne).not_ge b.large

lemma Lobe.mark (g : Lobe F x V A W t T) (m : Mesh F) (d : contact F x T t = 2)
    (hp : p ∈ T) (f : Near F x t p) (b : pin p) : Tagged F x pin (insert t T) := by
  obtain ⟨Y,s,k,y⟩ := g.gem m d.ge
  obtain ⟨i,n,g⟩ := f
  have sub := filter_subset_filter (F t) (inside_mono (F:=F) (x:=x) s)
  have eq : part F (inside F x Y) t = part F (inside F x (insert t T)) t :=
    eq_of_subset_of_card_le sub (d.le.trans (k.solid m y))
  have hi : i ∈ part F (inside F x (insert t T)) t :=
    mem_part.mpr ⟨inside_pair m n g (mem_insert_self _ _) (mem_insert_of_mem hp),g.left⟩
  rw [← eq] at hi
  exact ⟨_,s,k,p,inside_point (mem_part.mp hi).1 g.right,b⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! An optimal board and a maximal red tree, respecting the pin if present. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {pin protect : D → Prop} {n : ℕ} {R S Y : Finset D}

lemma Lobe.rich (h : Lobe F x V A W t T) (m : Mesh F)
    (game : Play F x V) (o : Optimal F x V n A W) :
    (cut F x A (insert t T)).card + contact F x T t = 3 := by
  have at' := o.sub h.tip
  have sub := insert_subset at' h.sub
  have c := cut_size (x:=x) m sub
  have out := h.red.outside m
  have eq : A \ insert t T = A.erase t \ T := by
    ext i
    simp [and_assoc,and_left_comm]
  obtain ⟨P,y,b⟩ := o.play
  have d := (game.board b).dense m
  unfold Dense at d
  rw [eq,out.size,insert_degrees _ _ _ _ h.out] at c
  have g : contact F x T t = degree F (inside F x (insert t T)) t := rfl
  have := card_sdiff_add_card_eq_card h.red.region.sub
  have := card_erase_add_one at'
  have := h.red.tree.size
  omega


/-- Three contacts have priority over every two-contact lobe.
Next keep a marked exterior cycle whenever possible. -/
def score (F : D → B → Prop) (x : B) (pin : D → Prop) (A T : Finset D) (t : D) : ℕ :=
  if contact F x T t = 3 then 2 * (Fintype.card D + 1)
  else if Tagged F x pin (A.erase t \ T) then Fintype.card D + 1 + T.card else T.card

structure Peak (F : D → B → Prop) (x : B) (V : Positions D B) (pin : D → Prop)
    (n : ℕ) (A W : Finset D) (t : D) (T : Finset D) : Prop where
  low : Quota F x V n
  good : Optimal F x V n A W
  lobe : Lobe F x V A W t T
  free : ¬pin t
  peak : ∀ {U R : Finset D} {u : D} {S : Finset D},
    Optimal F x V n U R → Lobe F x V U R u S → ¬pin u →
    score F x pin U S u ≤ score F x pin A T t

theorem peak_exists (m : Mesh F) (a : Rules F x V pin protect) :
    ∃ n A W t T, Peak F x V pin n A W t T := by
  obtain ⟨n,q,A,W,o⟩ := minimum m a.toPlay
  let L := (univ : Finset (D × Finset D × Finset D)).filter fun z =>
    ¬pin z.1 ∧ ∃ R, Optimal F x V n z.2.1 R ∧ Lobe F x V z.2.1 R z.1 z.2.2
  have ne : L.Nonempty := by
    obtain ⟨p,hp,u,hu,d,f,g⟩ := o.core.branches m
    obtain ⟨O,t,b⟩ := o.play
    by_cases ep : pin p
    · obtain ⟨T,k⟩ := a.toPlay.drop m b o.core o.sub hu g
      exact ⟨(u,A,T),mem_filter.mpr ⟨mem_univ _,fun h => d (a.unique ep h),W,o,k⟩⟩
    obtain ⟨T,k⟩ := a.toPlay.drop m b o.core o.sub hp f
    exact ⟨(p,A,T),mem_filter.mpr ⟨mem_univ _,ep,W,o,k⟩⟩
  obtain ⟨⟨t,U,T⟩,h,best⟩ := exists_max_image L (fun z => score F x pin z.2.1 z.2.2 z.1) ne
  obtain ⟨free,R,opt,l⟩ := (mem_filter.mp h).2
  refine ⟨n,U,R,t,T,q,opt,l,free,?_⟩
  intro B H p S b c d
  exact best (p,B,S) (mem_filter.mpr ⟨mem_univ _,d,H,b,c⟩)

namespace Peak
variable (h : Peak F x V pin n A W t T) (m : Mesh F)
include h m

lemma at_least : 2 ≤ contact F x T t := h.lobe.two m h.good.sub h.good.core

lemma maximize (less : contact F x T t ≠ 3)
    (o : Optimal F x V n U R) (l : Lobe F x V U R u S) (d : ¬pin u) :
    contact F x S u = 2 ∧
    (Tagged F x pin (U.erase u \ S) → Tagged F x pin (A.erase t \ T)) ∧
    ((Tagged F x pin (A.erase t \ T) → Tagged F x pin (U.erase u \ S)) → S.card ≤ T.card) := by
  have eq := h.peak o l d
  have g : contact F x S u ≤ 3 := cap m _ _
  have k := l.two m o.sub o.core
  have := card_le_univ T
  rw [score,score,if_neg less] at eq
  by_cases a : Tagged F x pin (U.erase u \ S) <;>
    by_cases b : Tagged F x pin (A.erase t \ T) <;>
    simp only [a,b,if_true,if_false] at eq ⊢ <;> split at eq <;> simp <;> omega

lemma reserve (game : Play F x V) :
    ∃ S, Covers F x (A.erase t \ T) S ∧ S.card ≤ n ∧
      (S.card = n → contact F x T t ≠ 3) := by
  obtain ⟨S,hS,k⟩ := h.good.pay
  have sub : insert t T ⊆ A := insert_subset (h.good.sub h.lobe.tip) h.lobe.sub
  have eq : A \ insert t T = A.erase t \ T := by ext i; simp [and_assoc,and_left_comm]
  rw [← eq]
  have c := h.lobe.rich m game h.good
  by_cases three : contact F x T t = 3
  · obtain ⟨R,g,l⟩ := hS.strict m sub (insert_nonempty _ _) (by omega)
    exact ⟨R,g,by omega,by omega⟩
  have := h.at_least m
  have one : (cut F x A (insert t T)).card ≤ 1 := by omega
  obtain ⟨R,g,l⟩ := hS.restrict sdiff_subset (fun _ hu _ hv y => cut_invariant m sub one hu hv y)
  exact ⟨R,g,l.trans k,fun _ => three⟩

end Peak


end
end Gillibert.Line.Signal.Bike
end

section
/-! The two branches of a minimum dense set have the same contact count. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {S Y R : Finset D} {n : ℕ} {pin protect : D → Prop}

lemma Heart.link (h : Heart F x W) (m : Mesh F) : Link F x W := by
  intro p hp q hq
  by_contra n
  let L := piece F x W p
  have g : Region F x W L := piece_region m x W p
  have lp : p ∈ L := piece_here _ _ hp
  have lq : q ∉ L := fun a => n (mem_piece.mp a).2
  have a := h.small L ⟨g.sub,fun r => lq (r hq)⟩
  have b := h.small (W \ L) ⟨sdiff_subset,fun r => (mem_sdiff.mp (r hp)).2 lp⟩
  have z := cut_size (x:=x) m g.sub
  rw [g.off m,card_empty,h.dense] at z
  have := card_sdiff_add_card_eq_card g.sub
  omega


lemma Lobe.own (g : Lobe F x V A W t T) (s : W ⊆ A) :
    insert t T ⊆ A := insert_subset (s g.tip) g.sub

lemma Lobe.partner (_g : Lobe F x V A W t T) (m : Mesh F) (a : Play F x V)
    (o : Optimal F x V n A W) : ∃ u S, t ≠ u ∧ Lobe F x V A W u S := by
  obtain ⟨p,hp,q,hq,pq,fp,fq⟩ := o.core.branches m
  obtain ⟨O,v,b⟩ := o.play
  by_cases d : t = p
  · obtain ⟨S,h⟩ := a.drop m b o.core o.sub hq fq
    exact ⟨_,_,d.symm ▸ pq,h⟩
  obtain ⟨S,h⟩ := a.drop m b o.core o.sub hp fp
  exact ⟨_,_,d,h⟩

lemma Lobe.paired (g : Lobe F x V A W t T) (m : Mesh F) (a : Play F x V)
    (o : Optimal F x V n A W) (h : Lobe F x V A W u S)
    (n : t ≠ u) (d : contact F x T t = 2) : contact F x S u = 2 := by
  have us : u ∉ T := o.core.branch_away m o.sub g.red.tree g.sub
    ((g.size m o.sub).trans d).le h.tip h.full
  have low := h.two m o.sub o.core
  by_contra e
  have cut : (cut F x A (insert u S)).card = 0 := by
    have := h.rich m a o
    omega
  have stop : Stops F x A (insert u S) := by
    rintro p hp q hq ⟨i,ne,b⟩
    by_contra w
    have hi := (cut_iff m (h.own o.sub)).mpr ⟨ne,p,hp,q,hq,w,b⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨i,hi⟩)) cut
  have z := (o.core.link m u h.tip t g.tip).mono (inside_mono o.sub)
  have kt : t ∈ S := (mem_insert.mp (eq_if_stopped m (mem_insert_self _ _) stop z)).resolve_left n
  have sub : insert t T ⊆ A.erase u := by
    intro p hp
    exact mem_erase.mpr ⟨by rintro rfl;exact (mem_insert.mp hp).elim n.symm us,g.own o.sub hp⟩
  have l := h.red.region.include m (g.circle_link m) sub (mem_insert_self _ _) kt
  exact (h.red.tree.thin m l (insert_nonempty _ _)).not_ge (g.cycle_count d.ge)

lemma Peak.two_branches (h : Peak F x V pin n A W t T) (m : Mesh F)
    (a : Rules F x V pin protect) (less : contact F x T t ≠ 3)
    (o : Optimal F x V n U R) (g : Lobe F x V U R u S)
    (b : Lobe F x V U R v Y) (ne : u ≠ v) :
    contact F x S u = 2 ∧ contact F x Y v = 2 := by
  by_cases p : pin u
  · have nv : ¬pin v := fun q => ne (a.unique p q)
    have d := (h.maximize m less o b nv).1
    exact ⟨b.paired m a.toPlay o g ne.symm d,d⟩
  have d := (h.maximize m less o g p).1
  exact ⟨d,g.paired m a.toPlay o b ne d⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! The marked cycle priority excludes the pinned branch automatically. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {S Y R : Finset D} {n : ℕ} {pin protect : D → Prop}

omit [Fintype D] [Fintype B] in
lemma erase_outside (A T : Finset D) (t : D) : A.erase t \ T = A \ insert t T := by
  ext i
  simp [and_assoc,and_left_comm]

lemma Tagged.at (v : Tagged F x pin U) (a : Rules F x V pin protect) (pinned : pin p) : p ∈ U := by
  obtain ⟨Y,s,_,q,hq,b⟩ := v
  exact a.unique b pinned ▸ s hq

lemma Tagged.mono (v : Tagged F x pin U) (sub : U ⊆ A) : Tagged F x pin A := by
  obtain ⟨Y,s,k,y⟩ := v
  exact ⟨_,s.trans sub,k,y⟩

namespace Peak
variable (h : Peak F x V pin n A W t T) (m : Mesh F) (a : Rules F x V pin protect)
include h m a

lemma across (less : contact F x T t ≠ 3)
    (o : Optimal F x V n U R) (g : Lobe F x V U R u S)
    (marked : Tagged F x pin (insert u S)) : Tagged F x pin (A.erase t \ T) := by
  obtain ⟨v,Y,nv,b⟩ := g.partner m a.toPlay o
  obtain ⟨ct,cu⟩ := h.two_branches m a less o g b nv
  have dj := g.apart m o.core o.sub b nv ct cu
  have notpin : ¬pin v :=
    fun d => disjoint_left.mp dj (marked.at a d) (mem_insert_self _ _)
  apply (h.maximize m less o b notpin).2.1
  apply marked.mono
  rw [erase_outside]
  exact fun _ hp => mem_sdiff.mpr ⟨g.own o.sub hp,disjoint_left.mp dj hp⟩

lemma granted (less : contact F x T t ≠ 3)
    (o : Optimal F x V n U R) (g : Lobe F x V U R u S)
    (kept : Tagged F x pin (A.erase t \ T) → Tagged F x pin (U.erase u \ S)) :
    S.card ≤ T.card := by
  have free : ¬pin u := by
    intro p
    obtain ⟨Y,s,k,y⟩ := g.gem m (g.two m o.sub o.core)
    have tag : Tagged F x pin (insert u S) := ⟨_,s,k,u,y,p⟩
    have q := (kept (h.across m a less o g tag)).at a p
    exact notMem_erase _ _ (mem_sdiff.mp q).1
  exact (h.maximize m less o g free).2.2 kept

lemma excludes (d : contact F x T t = 2) (hp : p ∈ T) (f : Near F x t p) : ¬pin p := by
  intro u
  have mark := h.lobe.mark m d hp f u
  have after := h.across m a (by omega) h.good h.lobe mark
  exact (mem_sdiff.mp (after.at a u)).2 hp

end Peak

end
end Gillibert.Line.Signal.Bike
end

section
/-! A larger attached tree is impossible in an optimal position. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {pin protect : D → Prop} {Z : Finset D}
variable {L Y R : Finset D} {n : ℕ}

lemma crossing_pair (m : Mesh F) (a : Play F x V) (b : V (L ∪ U) O t)
    (out : Outside F x U) (l : Tree F x L) (d : Disjoint L U) :
    (cut F x (L ∪ U) L).card = 2 := by
  have eq : (L ∪ U) \ L = U := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun y => y.1.resolve_left y.2,fun y => ⟨.inr y,disjoint_right.mp d y⟩⟩
  have c := cut_size (x:=x) m (show L ⊆ L ∪ U from subset_union_left)
  rw [(a.board b).dense m,eq,out.size,card_union_of_disjoint d] at c
  have := l.size
  omega


lemma Peak.branch_outside (h : Peak F x V pin n A W t T) (m : Mesh F)
    (a : Rules F x V pin protect) (two : contact F x T t ≠ 3)
    (o : Optimal F x V n (L ∪ U) R) (g : Lobe F x V (L ∪ U) R u Y)
    (b : Lobe F x V (L ∪ U) R v Z) (ne : u ≠ v)
    (l : Tree F x L) (small : (cut F x (L ∪ U) L).card ≤ 2)
    (eq : U = A.erase t \ T) (ext : Outside F x U)
    (same : ∀ i ∈ U, ∀ j ∈ U, Same F (inside F x (L ∪ U)) i j → Same F (inside F x U) i j)
    (large : T.card < L.card) : insert u Y ⊆ U := by
  have out := o.core.branch_away m o.sub l subset_union_left small g.tip g.full
  have sub : L ⊆ (L ∪ U).erase u := by
    intro p hp
    exact mem_erase.mpr ⟨by rintro rfl; exact out hp,mem_union_left _ hp⟩
  rw [insert_subset_iff]
  refine ⟨(mem_union.mp (o.sub g.tip)).resolve_left out,?_⟩
  intro p hp
  refine (mem_union.mp (g.sub hp)).resolve_left ?_
  intro w
  have e := g.red.region.include m l.link sub w hp
  apply large.not_ge
  refine (card_le_card e).trans (h.granted m a two o g ?_)
  intro tag
  rw [← eq] at tag
  obtain ⟨K,s,k,y⟩ := tag
  obtain ⟨cu,cv⟩ := h.two_branches m a two o g b ne
  have dj := g.apart m o.core o.sub b ne cu cv
  have vU : insert v Z ⊆ U := by
    intro i hi
    exact (mem_union.mp (b.own o.sub hi)).resolve_left
      (fun z => disjoint_right.mp dj hi (mem_insert_of_mem (e z)))
  rw [erase_outside]
  refine ⟨K,?_,k,y⟩
  intro i hi
  refine mem_sdiff.mpr ⟨mem_union_right _ (s hi),?_⟩
  intro hit
  have c := b.rich m a.toPlay o
  have stay := k.stay m (s.trans subset_union_right) (b.own o.sub)
    (by omega) hi (disjoint_left.mp dj hit)
  have dk : Disjoint (insert v Z) K := disjoint_right.mpr fun _ q => (mem_sdiff.mp (stay q)).2
  have vv : v ∈ insert v Z := mem_insert_self _ _
  have uu : u ∈ insert u Y := mem_insert_self _ _
  have vu := (o.core.link m v b.tip u g.tip).mono (inside_mono o.sub)
  have ui := (g.circle_link m u uu i hit).mono (inside_mono (g.own o.sub))
  exact ext.sparse.separate m vU s dk (b.circle_link m) (b.cycle_count cv.ge)
    k.large vv hi (same _ (vU vv) _ (s hi) (vu.trans ui))

/-- The lobe bound uses no explicit classification of the two bicyclic shapes.
The two disjoint unicycles from the optimality argument cannot both lie outside. -/
theorem Peak.growth (h : Peak F x V pin n A W t T) (m : Mesh F) (a : Rules F x V pin protect)
    (l : Tree F x L) (eq : U = A.erase t \ T) (d : Disjoint L U)
    (b : V (L ∪ U) O p) : L.card ≤ T.card := by
  by_contra! large
  have outside : Outside F x U := eq.symm ▸ h.lobe.red.outside m
  have two := crossing_pair m a.toPlay b outside l d
  have pos : 0 < (cut F x (L ∪ U) L).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨ne,y,hy,z,hz,nz,g⟩ := (cut_iff m subset_union_left).mp hi
  have zu := (mem_union.mp hz).resolve_left nz
  have yz : Near F x y z := ⟨i,ne,g⟩
  obtain ⟨S,hs,low,limit⟩ := h.reserve m a.toPlay
  rw [← eq] at hs
  have c := hs.expand m l.link hy zu yz
  have less := limit (Nat.le_antisymm low (h.low b c))
  obtain ⟨R,r,w⟩ := (a.board b).heart m
  have opt : Optimal F x V n (L ∪ U) R := ⟨⟨O,p,b⟩,⟨S,c,low⟩,w,r⟩
  obtain ⟨u,hu,v,hv,uv,fu,fv⟩ := w.branches m
  obtain ⟨Y,yb⟩ := a.toPlay.drop m b w r hu fu
  obtain ⟨Z,zb⟩ := a.toPlay.drop m b w r hv fv
  have same_U : ∀ i ∈ U, ∀ j ∈ U, Same F (inside F x (L ∪ U)) i j → Same F (inside F x U) i j :=
    fun _ hi _ hj => hs.reflect m l.link hy zu yz h.low b low hi hj
  have yU := h.branch_outside m a less opt yb zb uv l two.le eq outside same_U large
  have zU := h.branch_outside m a less opt zb yb uv.symm l two.le eq outside same_U large
  obtain ⟨cy,cz⟩ := h.two_branches m a less opt yb zb uv
  have dj := yb.apart m w r zb uv cy cz
  have ey := yb.cycle_count cy.ge
  have ez := zb.cycle_count cz.ge
  have uY : u ∈ insert u Y := mem_insert_self _ _
  have vZ : v ∈ insert v Z := mem_insert_self _ _
  have same := hs.reflect m l.link hy zu yz h.low b low (yU uY) (zU vZ)
    ((w.link m _ hu _ hv).mono (inside_mono r))
  exact outside.sparse.separate m yU zU dj (yb.circle_link m) ey ez uY vZ same


end
end Gillibert.Line.Signal.Bike
end

section
/-! Following a tree until the pivot returns on a different link. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

/-- In a tree the moving tip can be made to depart through an edge
different from any one forbidden edge. -/
lemma Play.depart (a : Play F x V) (m : Mesh F) (b : V A O t)
    (ht : t ∈ W) (s : W ⊆ A) (tree : Tree F x W) (e : B) :
    ∃ P u i v, Journey F W O t P u ∧ Edge F i u v ∧ ¬P u i ∧ v ∉ W ∧ i ≠ e := by
  by_contra! h
  let S := visited F W O t
  have ts : t ∈ S := (Journey.start ht).contains
  have sw : S ⊆ W := visited_sub
  have B := a.board b
  have sub : S.biUnion (away F O) ⊆ insert e (inside F x S) := by
    intro i hi
    obtain ⟨p,hp,f⟩ := mem_biUnion.mp hi
    obtain ⟨q,_,g,_,n⟩ := B.arrows.destination m f
    by_cases qS : q ∈ S
    · exact mem_insert_of_mem (inside_pair m n g hp qS)
    obtain ⟨P,y⟩ := (mem_filter.mp hp).2
    have no : ¬P p i := by rw [y.fixed m qS g.right p];exact (away_iff.mp f).2
    have qW : q ∉ W := fun z => qS (y.move g no z).contains
    exact mem_insert.mpr (.inl (h P p i q y g no qW))
  have c := (card_le_card sub).trans (card_insert_le _ _)
  rw [B.arrows.union_card,B.sum_number m (Subset.trans sw s),if_pos ts] at c
  have d := tree.thin m sw ⟨t,ts⟩
  omega

/-- Assign the chosen contact to the returned tip. -/
lemma Play.return_to (a : Play F x V) (m : Mesh F) (b : V (insert t A) O t)
    (tree : Tree F x T) (sub : T ⊆ A) (stop : Stops F x A T)
    (nt : t ∉ A) (g : Edge F i t p) (hp : p ∈ T) :
    ∃ P, V (insert t A) P t ∧ P t i := by
  by_cases h : O t i
  · exact ⟨O,b,h⟩
  have b' := a.pivot b g h
  obtain ⟨P,u,j,v,y,f,no,vT,n⟩ := a.depart m b' hp
    (Subset.trans sub (subset_insert _ _)) tree i
  have B := (a.board (y.play a b')).arrows
  have vA := B.on (B.other f no)
  have tV : v = t := by
    refine (mem_insert.mp vA).resolve_right (fun k => vT ?_)
    exact stop _ (visited_sub y.contains) _ k ⟨j,B.fresh f.left no,f⟩
  subst v
  refine ⟨_,a.pivot (y.play a b') f no,?_⟩
  have nT : t ∉ visited F T (assign O i t) p := fun w => nt (sub (visited_sub w))
  rw [assign,if_neg n.symm,y.fixed m nT g.left]
  simp [assign]

lemma Good.choose (h : Good F x V A T t) (r : Red F x A T) (a : Play F x V)
    (m : Mesh F) (g : Edge F i t p) (hp : p ∈ T) :
    ∃ P, V (insert t A) P t ∧ P t i := by
  obtain ⟨_,b⟩ := h.play
  exact a.return_to m b r.tree r.region.sub r.region.stop h.fresh g hp


end
end Gillibert.Line.Signal.Bike
end

section
/-! A good hub touches the tree only at leaves. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}

variable {pin protect : D → Prop}

lemma Good.alternative (h : Good F x V A T t) (r : Red F x A T)
    (a : Play F x V) (m : Mesh F) (low : 2 ≤ contact F x T t) (i : B) :
    ∃ P, V (insert t A) P t ∧ ¬P t i := by
  change 2 ≤ (part F (inside F x (insert t T)) t).card at low
  obtain ⟨j,hj,k,hk,n⟩ := one_lt_card.mp low
  have pick : ∃ f ∈ part F (inside F x (insert t T)) t, f ≠ i := by
    by_cases q : j = i
    · exact ⟨k,hk,fun w => n (q.trans w.symm)⟩
    exact ⟨j,hj,q⟩
  obtain ⟨f,y,d⟩ := pick
  obtain ⟨inF,z⟩ := mem_part.mp y
  obtain ⟨p,g⟩ := mate m z
  have hp := (mem_insert.mp (inside_point inF g.right)).resolve_left g.ne.symm
  obtain ⟨P,b,o⟩ := h.choose r a m g hp
  exact ⟨P,b,fun k => d ((a.board b).sole o k)⟩

/-- Every third link not used in the tree leads to another candidate,
apart from the double slot. -/
lemma Good.further (h : Good F x V A T t) (r : Red F x A T)
    (a : Rules F x V pin protect) (m : Mesh F) (hp : p ∈ T) (g : Edge F i t p)
    (pt : ¬pin t) (pp : ¬protect p) (low : 2 ≤ contact F x T t) :
    ∃ c, c ≠ i ∧ F p c ∧ c ∉ inside F x T ∧
      (c = x ∨ ∃ u, u ≠ t ∧ Edge F c p u ∧ Good F x V A T u) := by
  obtain ⟨O,b,o⟩ := h.choose r a.toPlay m g hp
  have n := (h.all m a.toPlay r.region.sub g).1
  obtain ⟨c,ne,k,w⟩ := a.via b g o n (mem_insert_of_mem (r.region.sub hp))
    pt pp (h.alternative r a.toPlay m low i)
  refine ⟨c,ne,(a.board b).here k,?_,?_⟩
  · intro l
    rcases w with rfl|⟨u,y,nu,_⟩
    · exact (in_iff.mp l).1 rfl
    exact nu (mem_insert_of_mem (r.region.sub (inside_point l y.right)))
  rcases w with eq|⟨u,y,nu,hv⟩
  · exact .inl eq
  have cn : c ≠ x := by
    intro eq
    exact nu ((a.board b).arrows.on ((a.board b).both (eq ▸ y.right)))
  simp only [mem_insert,not_or] at nu
  have cut : exchange (insert t A) t u = insert u A := by simp [exchange,h.fresh]
  rw [cut] at hv
  exact .inr ⟨u,nu.1,y,nu.2,_,c,p,hv,cn,y.symm,hp,by simp [assign]⟩

lemma Good.low (h : Good F x V A T t) (r : Red F x A T)
    (a : Rules F x V pin protect) (m : Mesh F) (hp : p ∈ T) (g : Edge F i t p)
    (pt : ¬pin t) (pp : ¬protect p) (low : 2 ≤ contact F x T t) :
    degree F (inside F x T) p ≤ 1 := by
  obtain ⟨c,ne,l,nc,_⟩ := h.further r a m hp g pt pp low
  have ni : i ∉ inside F x T :=
    fun hi => h.fresh (r.region.sub (inside_point hi g.left))
  have b := cap m (insert c (insert i (inside F x T))) p
  have y : c ∉ insert i (inside F x T) := by simp [ne,nc]
  rw [degree_add y,degree_add ni,if_pos l,if_pos g.right] at b
  omega

lemma contact_many (m : Mesh F) (sep : Separate F) (h : 2 ≤ contact F x T t) :
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ Near F x t p ∧ Near F x t q := by
  change 2 ≤ (part F (inside F x (insert t T)) t).card at h
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp h
  obtain ⟨ie,a⟩ := mem_part.mp hi
  obtain ⟨je,b⟩ := mem_part.mp hj
  obtain ⟨p,g⟩ := mate m a
  obtain ⟨q,f⟩ := mate m b
  have hp := (mem_insert.mp (inside_point ie g.right)).resolve_left g.ne.symm
  have hq := (mem_insert.mp (inside_point je f.right)).resolve_left f.ne.symm
  refine ⟨p,hp,q,hq,?_,⟨_,(in_iff.mp ie).1,g⟩,⟨_,(in_iff.mp je).1,f⟩⟩
  rintro rfl
  exact d (sep g f)

lemma Tree.inner_positive (h : Tree F x T) (m : Mesh F) (two : 2 ≤ T.card) (hp : p ∈ T) :
    0 < degree F (inside F x T) p := by
  have sub : ({p} : Finset D) ⊂ T :=
    ⟨singleton_subset_iff.mpr hp,fun w => by
      have := card_le_card w
      rw [card_singleton] at this
      omega⟩
  obtain ⟨u,hu,q,hq,_,i,n,g⟩ := h.link.cross m (singleton_nonempty _) sub
  rw [mem_singleton] at hu
  subst u
  exact card_pos.mpr ⟨i,mem_part.mpr ⟨inside_pair m n g hp hq,g.left⟩⟩

lemma Good.leaf (h : Good F x V A T t) (r : Red F x A T) (a : Rules F x V pin protect)
    (m : Mesh F) (two : 2 ≤ T.card) (hp : p ∈ T) (g : Edge F i t p)
    (pt : ¬pin t) (pp : ¬protect p) (low : 2 ≤ contact F x T t) :
    degree F (inside F x T) p = 1 :=
  Nat.le_antisymm (h.low r a m hp g pt pp low) (r.tree.inner_positive m two hp)


end
end Gillibert.Line.Signal.Bike
end

section
/-! Edges between admissible hubs and leaves of a maximal tree. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

/-- The good hubs and all incident edges to T. -/
def ports (F : D → B → Prop) (x : B) (V : Positions D B) (protect : D → Prop) (A T : Finset D) :=
    univ.filter fun i => ∃ u v, Good F x V A T u ∧ v ∈ T ∧ Edge F i u v ∧ ¬protect v

lemma port_iff : i ∈ ports F x V protect A T ↔
    ∃ u v, Good F x V A T u ∧ v ∈ T ∧ Edge F i u v ∧ ¬protect v := by simp [ports]

lemma port_ends (m : Mesh F) (hi : i ∈ ports F x V protect A T) (g : Edge F i p q) :
    (Good F x V A T p ∧ q ∈ T) ∨ (Good F x V A T q ∧ p ∈ T) := by
  obtain ⟨u,v,k,hv,f,_⟩ := port_iff.mp hi
  rcases f.ends m g.left with rfl|rfl
  · have eq := (g.ends m f.right).resolve_left f.ne.symm
    exact .inl ⟨k,eq ▸ hv⟩
  have eq := (g.ends m f.left).resolve_left f.ne
  exact .inr ⟨eq ▸ k,hv⟩

lemma ports_sub : ports F x V protect A T ⊆ ports F x V (fun _ => False) A T := by
  intro i hi
  obtain ⟨u,v,h,hv,f,_⟩ := port_iff.mp hi
  exact port_iff.mpr ⟨u,v,h,hv,f,id⟩

lemma Tree.add (l : Tree F x T) (m : Mesh F) (n : t ∉ T) (h : contact F x T t = 1) :
    Tree F x (insert t T) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < contact F x T t by omega)
  obtain ⟨u,y⟩ := mem_part.mp hi
  obtain ⟨p,g⟩ := mate m y
  have hp := (mem_insert.mp (inside_point u g.right)).resolve_left g.ne.symm
  refine ⟨l.link.add_pt m ⟨i,(in_iff.mp u).1,g⟩ hp,?_⟩
  unfold contact at h
  rw [card_insert_of_notMem n,insert_degrees _ _ _ _ n,h,l.size]

/-- Every tip available from the red tree is constrained by maximality. -/
structure Crown (F : D → B → Prop) (x : B) (V : Positions D B)
    (pin protect : D → Prop) (A T : Finset D) : Prop where
  mesh : Mesh F
  game : Rules F x V pin protect
  safe : ∀ ⦃p⦄, pin p → p ∈ A
  red : Red F x A T
  two : 2 ≤ T.card
  hub : ∃ t, Good F x V A T t ∧
    (contact F x T t = 2 → ∀ p ∈ T, Near F x t p → ¬pin p)
  bound : ∀ {L : Finset D} {O : D → B → Prop} {p : D},
    Tree F x L → Disjoint L (A \ T) → V (L ∪ (A \ T)) O p → L.card ≤ T.card

theorem crown_exists (m : Mesh F) (sep : Separate F) (a : Rules F x V pin protect) :
    ∃ A T, Crown F x V pin protect A T := by
  obtain ⟨n,A,W,t,T,h⟩ := peak_exists m a
  obtain ⟨p,hp,q,hq,pq,_⟩ := contact_many m sep (h.at_least m)
  refine ⟨_,_,m,a,?_,h.lobe.red,one_lt_card.mpr ⟨p,hp,q,hq,pq⟩,
    ⟨t,h.lobe.good,fun d _ y => h.excludes m a d y⟩,fun l => h.growth m a l rfl⟩
  intro u hu
  obtain ⟨O,w,b⟩ := h.good.play
  exact mem_erase.mpr ⟨fun y => h.free (y ▸ hu),a.fixed b hu⟩

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

lemma out (g : Good F x V A T u) : u ∉ T := fun h => g.fresh (c.red.region.sub h)

lemma free (g : Good F x V A T u) : ¬pin u := fun h => g.fresh (c.safe h)

lemma lower (h : Good F x V A T u) : 2 ≤ contact F x T u := by
  obtain ⟨_,i,p,_,n,g,hp,_⟩ := h.2
  have z := contact_pos c.mesh (show Near F x u p from ⟨_,n,g⟩) hp
  by_contra! less
  have l := c.red.tree.add c.mesh (c.out h) (by omega)
  have d : Disjoint (insert u T) (A \ T) := by
    refine disjoint_left.mpr fun p hp k => ?_
    obtain ⟨pa,pt⟩ := mem_sdiff.mp k
    exact h.fresh (((mem_insert.mp hp).resolve_right pt) ▸ pa)
  obtain ⟨P,b⟩ := h.play
  have e : insert u T ∪ (A \ T) = insert u A := by
    rw [insert_union,union_sdiff_of_subset c.red.region.sub]
  rw [← e] at b
  have q := c.bound l d b
  rw [card_insert_of_notMem (c.out h)] at q
  omega

lemma degree_hub (h : Good F x V A T u) :
    degree F (ports F x V (fun _ => False) A T) u = contact F x T u := by
  unfold contact degree
  congr 1
  ext i
  rw [mem_part,mem_part]
  constructor
  · rintro ⟨hi,y⟩
    obtain ⟨p,g⟩ := mate c.mesh y
    have hp := ((port_ends c.mesh hi g).resolve_right (fun k => c.out h k.2)).2
    exact ⟨inside_pair c.mesh (h.all c.mesh c.game.toPlay c.red.region.sub g).1 g
      (mem_insert_self _ _) (mem_insert_of_mem hp),y⟩
  rintro ⟨hi,y⟩
  obtain ⟨p,g⟩ := mate c.mesh y
  have hp := (mem_insert.mp (inside_point hi g.right)).resolve_left g.ne.symm
  exact ⟨port_iff.mpr ⟨u,p,h,hp,g,id⟩,y⟩

lemma cross {rest : D → Prop} (hi : i ∈ ports F x V rest A T) (g : Edge F i u v) (n : u ∉ T) :
    Good F x V A T u ∧ v ∈ T :=
  (port_ends c.mesh hi g).resolve_right (fun k => n k.2)

lemma back (hi : i ∈ ports F x V protect A T) (g : Edge F i u v) (h : u ∈ T) :
    Good F x V A T v :=
  ((port_ends c.mesh hi g).resolve_left (fun k => c.out k.1 h)).1

lemma visible {C : Finset B} (s : C ⊆ ports F x V protect A T) (h : u ∈ points F C) (n : u ∉ T) :
    Good F x V A T u := by
  obtain ⟨i,hi,y⟩ := Harbor.witness h
  obtain ⟨v,g⟩ := mate c.mesh y
  exact (c.cross (s hi) g n).1

lemma blocked (hi : i ∈ ports F x V protect A T) : i ≠ x := by
  obtain ⟨u,v,h,_,g,_⟩ := port_iff.mp hi
  exact (h.all c.mesh c.game.toPlay c.red.region.sub g).1

lemma exposed (hi : i ∈ ports F x V protect A T) (y : F p i) (hp : p ∈ T) :
    ¬protect p := by
  obtain ⟨u,v,h,_,g,q⟩ := port_iff.mp hi
  have eq := (g.ends c.mesh y).resolve_left (fun w => c.out h (w ▸ hp))
  exact eq.symm ▸ q

lemma only_leaf {C : Finset B} (s : C ⊆ ports F x V protect A T)
    (h : u ∈ points F C) (q : u ∈ T) : degree F (inside F x T) u = 1 := by
  obtain ⟨i,hi,y⟩ := Harbor.witness h
  obtain ⟨v,g⟩ := mate c.mesh y
  have v := c.back (s hi) g q
  exact v.leaf c.red c.game c.mesh c.two q g.symm (c.free v) (c.exposed (s hi) y q) (c.lower v)

end Crown


end
end Gillibert.Line.Signal.Bike
end

section
/-! Pruning leaves and inserting new ones while preserving a tree. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {H L S : Finset D} {C : Finset B}

lemma Tree.prune (g : Tree F x T) (m : Mesh F) (ne : (T \ S).Nonempty)
    (b : ∀ p ∈ S, p ∈ T → degree F (inside F x T) p ≤ 1) :
    Tree F x (T \ S) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert p S _ ih =>
    have eq : T \ insert p S = (T \ S).erase p := by
      ext q
      simp [and_left_comm]
    rw [eq] at ne ⊢
    have d := ih (ne.mono (erase_subset _ _)) (fun q h => b q (mem_insert_of_mem h))
    by_cases h : p ∈ T \ S
    · have f := (degree_mono F (inside_mono (x:=x) (sdiff_subset (t:=S))) p).trans
        (b _ (mem_insert_self _ _) (mem_sdiff.mp h).1)
      have e := erase_degrees F x _ h
      have z := d.thin m (erase_subset _ _) ne
      have := d.size
      have := card_erase_add_one h
      exact d.subtree m (erase_subset _ _) (by omega)
    rw [erase_eq_of_notMem h]
    exact d

lemma Tree.attach (g : Tree F x T) (m : Mesh F) (d : Disjoint T H)
    (b : ∀ u ∈ H, ∀ S ⊆ H, contact F x (T ∪ S) u = 1) :
    Tree F x (T ∪ H) := by
  induction H using Finset.induction_on with
  | empty => simpa
  | @insert u H n ih =>
    have s := subset_insert u H
    have z := ih (d.mono_right s) (fun v h S hs => b v (s h) S (hs.trans s))
    have no : u ∉ T ∪ H := by
      exact fun q => (mem_union.mp q).elim
        (disjoint_right.mp d (mem_insert_self _ _)) n
    rw [union_insert]
    exact z.add m no (b u (mem_insert_self _ _) _ s)

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

lemma clear : Disjoint (inside F x T) (ports F x V protect A T) := by
  refine disjoint_left.mpr fun i hi k => ?_
  obtain ⟨u,v,h,_,g,_⟩ := port_iff.mp k
  exact c.out h (inside_point hi g.left)

lemma force (s : C ⊆ ports F x V protect A T) (h : p ∈ T) (d : degree F C p = 2)
    (e : i ∈ ports F x V protect A T) (a : F p i) : i ∈ C := by
  have two : degree F (inside F x T ∪ C) p = 3 := by
    have y := c.only_leaf s (positive.mpr (by omega : 0 < degree F C p)) h
    rw [add_degree (c.clear.mono_right s),y,d]
  exact (mem_union.mp (full_edge c.mesh two a)).resolve_left (disjoint_right.mp c.clear e)

lemma retain (s : C ⊆ ports F x V protect A T) (h : Good F x V A T u)
    (a : ∀ p ∈ points F C, p ∈ T → degree F C p = 2) :
    contact F x T u = degree F C u + contact F x (T \ points F C) u := by
  let L := inside F x (insert u T)
  let N := inside F x (insert u (T \ points F C))
  have sub : part F N u ⊆ part F L u :=
    filter_subset_filter _ (inside_mono (insert_subset_insert _ sdiff_subset))
  have eq : part F L u \ part F N u = part F C u := by
    ext i
    rw [mem_sdiff,mem_part,mem_part,mem_part]
    constructor
    · rintro ⟨⟨k,y⟩,n⟩
      obtain ⟨p,g⟩ := mate c.mesh y
      have hp := (mem_insert.mp (inside_point k g.right)).resolve_left g.ne.symm
      have inC : p ∈ points F C := by
        by_contra v
        exact n ⟨inside_pair c.mesh (in_iff.mp k).1 g (mem_insert_self _ _)
          (mem_insert_of_mem (mem_sdiff.mpr ⟨hp,v⟩)),y⟩
      obtain ⟨j,hj,z⟩ := Harbor.witness inC
      exact ⟨c.force s hp (a _ inC hp)
        (port_iff.mpr ⟨u,p,h,hp,g,c.exposed (s hj) z hp⟩) g.right,y⟩
    rintro ⟨k,y⟩
    obtain ⟨p,g⟩ := mate c.mesh y
    have hp := (c.cross (s k) g (c.out h)).2
    refine ⟨⟨inside_pair c.mesh (c.blocked (s k)) g
      (mem_insert_self _ _) (mem_insert_of_mem hp),y⟩,?_⟩
    rintro ⟨l,_⟩
    have pr := (mem_insert.mp (inside_point l g.right)).resolve_left g.ne.symm
    exact (mem_sdiff.mp pr).2 (on_support k g.right)
  have := card_sdiff_add_card_eq_card sub
  rw [eq] at this
  exact this.symm

lemma independent (h : Good F x V A T u) (all : ∀ v ∈ H, Good F x V A T v) :
    contact F x (L ∪ H) u = contact F x L u := by
  unfold contact degree
  congr 1
  apply Subset.antisymm _ (filter_subset_filter _ (inside_mono (insert_subset_insert _ subset_union_left)))
  intro i hi
  obtain ⟨k,y⟩ := mem_part.mp hi
  obtain ⟨v,g⟩ := mate c.mesh y
  have hv := (mem_insert.mp (inside_point k g.right)).resolve_left g.ne.symm
  have nv : v ∉ H := fun q => (all v q).fresh (h.all c.mesh c.game.toPlay c.red.region.sub g).2
  exact mem_part.mpr ⟨inside_pair c.mesh (in_iff.mp k).1 g (mem_insert_self _ _)
    (mem_insert_of_mem ((mem_union.mp hv).resolve_right nv)),y⟩

end Crown

end
end Gillibert.Line.Signal.Bike
end

section
/-! A path can be peeled in pairs, exchanging each visited leaf for the next hub. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {C : Finset B}

def Segment (F : D → B → Prop) (C : Finset B) (t u : D) : Prop :=
  Stroke F C t u ∨ (C = ∅ ∧ t = u)

def sites (F : D → B → Prop) (C : Finset B) (t : D) := insert t (points F C)

def switched (A S : Finset D) := A \ S ∪ (S \ A)

omit [Fintype B] in
lemma on_stroke (h : Stroke F C t u) : sites F C t = points F C :=
  insert_eq_of_mem h.left

lemma peel (m : Mesh F) (h : Stroke F C t u) (hi : i ∈ C) (g : Edge F i u p) :
    Segment F (C.erase i) t p ∧ sites F (C.erase i) t = (points F C).erase u := by
  by_cases n : t = p
  · subst p
    have eq := (one_stroke m g.symm).1.unique m h (singleton_subset_iff.mpr hi)
    subst C
    have no : points F (∅ : Finset B) = ∅ := by
      ext z
      simp only [positive,degree_empty,notMem_empty,Nat.lt_irrefl]
    rw [erase_singleton,sites,no,(one_stroke m g.symm).2]
    exact ⟨.inr ⟨rfl,rfl⟩,by rw [erase_insert_of_ne g.ne.symm,erase_singleton]⟩
  obtain ⟨a,b⟩ := trim m h hi g n
  exact ⟨.inl a,(on_stroke a).trans b⟩

omit [Fintype D] in
lemma switched_single (n : u ∉ A) : switched A {u} = insert u A := by
  ext z
  by_cases eq : z = u
  · subst z
    simp [switched,n]
  simp [switched,eq]

omit [Fintype D] in
lemma switched_add {S : Finset D} (n : u ∉ A) (h : p ∈ A) :
    switched A (insert u (insert p S)) = exchange (switched A S) p u := by
  ext z
  have ne : p ≠ u := fun e => n (e ▸ h)
  by_cases zu : z = u
  · subst z
    simp [switched,exchange,n]
  by_cases zp : z = p
  · subst z
    simp [switched,exchange,ne,h]
  simp [switched,exchange,zp,zu]

omit [Fintype D] in
lemma exchange_card (h : p ∈ A) (n : u ∉ A) : (exchange A p u).card = A.card := by
  have no : u ∉ A.erase p := fun w => n (mem_erase.mp w).2
  rw [exchange,card_insert_of_notMem no,card_erase_add_one h]

omit [Fintype D] in
lemma Rules.pair (a : Rules F x V pin protect) (b : V A O w) (g : Edge F i w p) (f : Edge F j p u)
    (out : ¬O w i) (n : u ∉ A) (np : ¬protect p) :
    V (exchange A p u) (assign (assign O i w) j u) u ∧
      (exchange A p u).card = A.card := by
  have b' := a.pivot b g out
  have m := a.board b'
  have k := m.arrows.other f.symm (fun h => n (m.arrows.on h))
  exact ⟨a.direct b' f k n np,exchange_card m.tip n⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! Along a chain, take turns pivoting to a leaf and dropping it for the next hub. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {C : Finset B}

/-- The opening owner of t is kept throughout. All other leaves on the
path are exchanged for their successors, with no change in activity count. -/
theorem Crown.chain (c : Crown F x V pin protect A T) (ht : Good F x V A T t)
    (b : V (insert t A) O t) (keep : O t e)
    (s : C ⊆ ports F x V protect A T) (g : Segment F C t u) (n : u ∉ T) (ne : e ∉ C) :
    ∃ P, V (switched A (sites F C t)) P u ∧
      (switched A (sites F C t)).card = A.card + 1 ∧
      P t e ∧ ∃ i ∈ insert e C, P u i := by
  induction C using Finset.strongInductionOn generalizing u with
  | _ C ih =>
    rcases g with h|⟨rfl,rfl⟩
    case inr =>
      have no : points F (∅ : Finset B) = ∅ := by
        ext z
        simp only [positive,degree_empty,notMem_empty,Nat.lt_irrefl]
      rw [sites,no,insert_empty_eq,switched_single ht.fresh,card_insert_of_notMem ht.fresh]
      exact ⟨O,b,rfl,keep,e,mem_insert_self _ _,keep⟩
    obtain ⟨j,hj,y⟩ := Harbor.witness h.right
    obtain ⟨p,f⟩ := mate c.mesh y
    obtain ⟨hu,hp⟩ := c.cross (s hj) f n
    obtain ⟨a,r⟩ := trim c.mesh h hj f (fun w => c.out ht (w ▸ hp))
    obtain ⟨i,hi,z⟩ := Harbor.witness a.right
    obtain ⟨w,d⟩ := mate c.mesh z
    have si := (mem_erase.mp hi).2
    have hw := c.back (s si) d hp
    obtain ⟨path,sites'⟩ := peel c.mesh a hi d
    let L := (C.erase j).erase i
    have sub : L ⊂ C := ⟨Subset.trans (erase_subset _ _) (erase_subset _ _),
      fun r => notMem_erase _ _ (mem_erase.mp (r hj)).2⟩
    have nu : u ∉ sites F L t := by rw [sites',r];simp
    have pu' := on_support hi d.left
    have eq : sites F C t = insert u (insert p (sites F L t)) := by
      rw [on_stroke h,sites',insert_erase pu',r,insert_erase h.right]
    obtain ⟨P,vP,sz,hold,k,hk,l⟩ := ih L sub (Subset.trans sub.1 s) path (c.out hw)
      (fun he => ne (sub.1 he))
    have no : u ∉ switched A (sites F L t) := by simp [switched,hu.fresh,nu]
    have out : ¬P w i := by
      intro ow
      rw [(c.game.board vP).sole l ow] at hk
      rcases mem_insert.mp hk with h|h
      · exact ne (h ▸ si)
      exact notMem_erase _ _ h
    obtain ⟨vQ,sz'⟩ := c.game.pair vP d.symm f.symm out no (c.exposed (s si) z hp)
    rw [eq,switched_add hu.fresh (c.red.region.sub hp)]
    exact ⟨_,vQ,sz'.trans sz,by
      rwa [assign,if_neg (show e ≠ j from fun h => ne (h ▸ hj)),assign,
        if_neg (show e ≠ i from fun h => ne (h ▸ si))],j,mem_insert_of_mem hj,by simp [assign]⟩


end
end Gillibert.Line.Signal.Bike
end

section
/-! A chain cannot join two hubs of contact two. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {C : Finset B}

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

lemma open_at (s : C ⊆ ports F x V protect A T) (h : Stroke F C t u) (n : t ∉ T) :
    ∃ O e, V (insert t A) O t ∧ O t e ∧ e ∉ C := by
  have g := c.visible s h.left n
  have d := c.lower g
  rw [← c.degree_hub g] at d
  have no : ¬part F (ports F x V (fun _ => False) A T) t ⊆ part F C t := by
    intro w
    have := (card_le_card w).trans (le_of_eq h.first)
    exact (by decide : ¬2 ≤ 1) (d.trans this)
  obtain ⟨i,hi,neg⟩ := not_subset.mp no
  obtain ⟨k,y⟩ := mem_part.mp hi
  obtain ⟨p,f⟩ := mate c.mesh y
  obtain ⟨P,b,o⟩ := g.choose c.red c.game.toPlay c.mesh f (c.cross k f n).2
  exact ⟨P,i,b,o,fun z => neg (mem_part.mpr ⟨z,y⟩)⟩

lemma push (s : C ⊆ ports F x V protect A T) (h : Stroke F C t u) (n : t ∉ T) (r : u ∉ T) :
    ∃ P, V (switched A (points F C)) P u ∧
      (switched A (points F C)).card = A.card + 1 := by
  obtain ⟨O,e,b,k,d⟩ := c.open_at s h n
  obtain ⟨P,y,z,_⟩ := c.chain (c.visible s h.left n) b k s (.inl h) r d
  rw [on_stroke h] at y z
  exact ⟨P,y,z⟩

lemma penalty (s : C ⊆ ports F x V protect A T)
    (b : V (switched A (points F C)) O u)
    (l : Tree F x (switched T (points F C))) :
    (switched A (points F C)).card ≤ A.card := by
  have v (p : D) (hp : p ∈ points F C) (np : p ∉ T) : p ∉ A :=
    (c.visible s hp np).fresh
  have eq : switched A (points F C) = switched T (points F C) ∪ (A \ T) := by
    ext p
    have k : p ∈ T → p ∈ A := fun y => c.red.region.sub y
    have y := v p
    simp only [switched,mem_union,mem_sdiff]
    tauto
  have d : Disjoint (switched T (points F C)) (A \ T) := by
    refine disjoint_left.mpr fun p hp h => ?_
    obtain ⟨u,n⟩ := mem_sdiff.mp h
    rcases mem_union.mp hp with g|g
    · exact n (mem_sdiff.mp g).1
    exact v _ (mem_sdiff.mp g).1 n u
  rw [eq] at b ⊢
  rw [card_union_of_disjoint d]
  have z := c.bound l d b
  have := card_sdiff_add_card_eq_card c.red.region.sub
  omega

lemma jam (s : C ⊆ ports F x V protect A T) (h : Stroke F C t u) (n : t ∉ T) (r : u ∉ T)
    (a : ∀ p ∈ points F C, p ∉ T → contact F x T p = degree F C p + 1) : False := by
  let H := points F C \ T
  have hubs (p : D) (hp : p ∈ H) : Good F x V A T p :=
    c.visible s (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have leaves (p : D) (hp : p ∈ points F C) (ht : p ∈ T) : degree F C p = 2 :=
    h.two hp (by rintro rfl;exact n ht) (by rintro rfl;exact r ht)
  have spare (p : D) (hp : p ∈ H) : contact F x (T \ points F C) p = 1 := by
    have := c.retain s (hubs p hp) leaves
    have := a _ (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    omega
  have ne : (T \ points F C).Nonempty := by
    by_contra v
    have := contact_zero (F:=F) (x:=x) (p:=t) (T:=T \ points F C) c.mesh
      (fun p hp => (v ⟨p,hp⟩).elim)
    have := spare _ (mem_sdiff.mpr ⟨h.left,n⟩)
    omega
  have L := c.red.tree.prune c.mesh ne (fun p hp ht => (c.only_leaf s hp ht).le)
  have d : Disjoint (T \ points F C) H :=
    disjoint_left.mpr fun _ l q => (mem_sdiff.mp l).2 (mem_sdiff.mp q).1
  have goal : Tree F x (switched T (points F C)) := by
    apply L.attach c.mesh d
    intro p hp S sub
    rw [c.independent (hubs _ hp) (fun v hv => hubs v (sub hv)),spare p hp]
  obtain ⟨P,vP,sz⟩ := c.push s h n r
  have := c.penalty s vP goal
  omega

theorem oppose (s : C ⊆ ports F x V protect A T) (h : Stroke F C t u) (n : t ∉ T) (r : u ∉ T)
    (a : contact F x T t = 2) (b : contact F x T u = 2) : False := by
  let L := univ.filter fun p => p ≠ t ∧ p ∉ T ∧ contact F x T p = 2
  have v : u ∈ L := mem_filter.mpr ⟨mem_univ _,h.ne.symm,r,b⟩
  obtain ⟨R,j,w,k,f,d⟩ := first_site c.mesh h L (by simp [L]) ⟨u,v,h.right⟩
  obtain ⟨_,_,nw,y⟩ := mem_filter.mp k
  apply c.jam (j.trans s) f n nw
  intro p hp np
  by_cases pt : p = t
  · rw [pt,a,f.first]
  by_cases pw : p = w
  · rw [pw,y,f.last]
  have l : contact F x T p ≠ 2 :=
    fun m => pw (d p (mem_filter.mpr ⟨mem_univ _,pt,np,m⟩) hp)
  have q := c.lower (c.visible (j.trans s) hp np)
  have z : contact F x T p ≤ 3 := cap c.mesh _ _
  rw [f.two hp pt pw]
  omega

end Crown

end
end Gillibert.Line.Signal.Bike
end

section
/-! Localizing a prescribed opening to one component of the ordinary sites. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U : Finset P} {N : Finset E}

/-- A union of components of the graph after deleting its terminals. -/
structure Piece (I : P → E → Prop) (L : Finset E) (U : Finset P) : Prop where
  ordinary : ∀ ⦃p⦄, p ∈ U → p ∉ terminals I L
  closed : ∀ ⦃p q i⦄, p ∈ U → i ∈ L → Edge I i p q → q ∉ terminals I L → q ∈ U

/-- Keep the ring and the extra edges internal to U. -/
def localize (I : P → E → Prop) (C L : Finset E) (U : Finset P) :=
  C ∪ L.filter (fun i => ∀ p : P, I p i → p ∈ U)

lemma Socket.extra (s : Socket I C L r) (u : i ∈ L) (n : i ∉ C)
    (q : I p i) : p ∉ terminals I L :=
  fun hp => n (at_two s.sub (s.ring.two (s.on_ring hp)) (is_terminal.mp hp) u q)

namespace Piece
variable (h : Piece I L U) (s : Socket I C L r)

lemma ring_sub (I : P → E → Prop) (C L : Finset E) (U : Finset P) :
    C ⊆ localize I C L U := subset_union_left

include s in
lemma sub (U : Finset P) : localize I C L U ⊆ L :=
  union_subset s.sub (filter_subset _ _)

include h s in
lemma inside (a : p ∈ U) (hi : i ∈ L) (q : I p i) :
    i ∈ localize I C L U := by
  by_cases ic : i ∈ C
  · exact mem_union_left _ ic
  refine mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)
  intro w l
  by_cases pw : p = w
  · exact pw ▸ a
  exact h.closed a hi ⟨q,l,pw⟩ (s.extra hi ic l)

include h s in
lemma in_degree (a : p ∈ U) :
    degree I (localize I C L U) p = degree I L p := by
  unfold degree
  congr 1
  apply Subset.antisymm
  · exact filter_subset_filter _ (sub s U)
  intro i hi
  obtain ⟨u,l⟩ := mem_part.mp hi
  exact mem_part.mpr ⟨h.inside s a u l,l⟩

lemma outside (a : p ∉ U) :
    degree I (localize I C L U) p = degree I C p := by
  unfold degree
  congr 1
  apply Subset.antisymm
  · intro i hi
    obtain ⟨u,l⟩ := mem_part.mp hi
    refine mem_part.mpr ⟨(mem_union.mp u).resolve_right (fun k => ?_),l⟩
    exact a ((mem_filter.mp k).2 _ l)
  exact filter_subset_filter _ subset_union_left

include h s in
lemma inherited : terminals I L ⊆ terminals I (localize I C L U) := by
  intro p hp
  have n : p ∉ U := fun a => h.ordinary a hp
  exact is_terminal.mpr ((outside n).trans (s.ring.two (s.on_ring hp)))

include h s in
lemma extra_terminal (a : p ∈ terminals I (localize I C L U)) : p ∉ U := by
  intro u
  exact h.ordinary u (is_terminal.mpr ((h.in_degree s u).symm.trans (is_terminal.mp a)))

include h s in
lemma socket : Socket I C (localize I C L U) r := by
  obtain ⟨t,ht,ne⟩ := s.another
  refine ⟨s.ring,subset_union_left,?_,h.inherited s s.root,t,h.inherited s ht,ne⟩
  intro p hp pc
  have u : p ∈ U := by
    by_contra n
    exact pc (positive.mpr ((outside n : degree I (localize I C L U) p = _)
      ▸ positive.mp hp))
  rw [h.in_degree s u]
  exact s.off p (points_mono I (sub s U) hp) pc

end Piece



end
end Gillibert.Harbor
end

section
/-! Terminals introduced on the discarded pieces can never be the exposed end. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U : Finset P} {N : Finset E}

lemma Answer.locked (a : Answer I L A r z) (ne : e ∉ A) (d : I r e)
    (w : e ∈ L) (u : i ∈ L) (q : I t i)
    (ht : t ∈ terminals I L) (n : i ≠ e) (tz : t ≠ z) : i ∈ A := by
  by_cases tr : t = r
  · subst t
    have two : degree I (insert e A) r = 2 := by
      rw [degree_add ne,if_pos d,a.path.first]
    exact (mem_insert.mp (at_two (insert_subset w a.sub) two
      (is_terminal.mp ht) u q)).resolve_left n
  exact at_two a.sub (a.path.two (a.keep ht) tr tz) (is_terminal.mp ht) u q

lemma Piece.restore (h : Piece I L U) (s : Socket I C L r) (m : Mesh I)
    (he : e ∈ C) (d : Edge I e r x) (xu : x ∈ U)
    (a : Answer I (localize I C L U) A r z) (gap : e ∉ A) :
    Answer I L A r z := by
  have zo := h.extra_terminal s a.finish
  have zc := (h.socket s).on_ring a.finish
  refine ⟨a.path,a.sub.trans (sub s U),?_,(h.inherited s).trans a.keep,?_⟩
  · by_contra nt
    have le : degree I C z ≤ degree I A z := by
      apply card_le_card
      intro i hi
      obtain ⟨ic,iz⟩ := mem_part.mp hi
      obtain ⟨t,q⟩ := other m iz
      have n : i ≠ e := fun eq => (d.ends m (eq ▸ iz)).elim a.path.ne.symm
        (fun eq => zo (eq ▸ xu))
      have tu : t ∉ U := fun u => zo (h.closed u (s.sub ic) q.symm nt)
      have ht : t ∈ terminals I (localize I C L U) := is_terminal.mpr
        ((outside tu).trans (s.ring.two (on_support ic q.right)))
      exact mem_part.mpr ⟨a.locked gap d.left (mem_union_left _ he)
        (mem_union_left _ ic) q.right ht n q.ne.symm,iz⟩
    rw [s.ring.two zc,a.path.last] at le
    omega
  intro i hi
  by_cases old : i ∈ localize I C L U
  · exact a.hits old
  obtain ⟨y,yc,q⟩ := seen.mp (ring_hits m s hi)
  have no : y ∉ U := fun u => old (h.inside s u hi q)
  have yt : y ∈ terminals I (localize I C L U) := is_terminal.mpr
    ((outside no).trans (s.ring.two yc))
  exact seen.mpr ⟨y,a.keep yt,q⟩

lemma Piece.lift (h : Piece I L U) (s : Socket I C L r) (m : Mesh I)
    (he : e ∈ C) (d : Edge I e r x) (xu : x ∈ U)
    (a : Escape I (localize I C L U) e r) : Escape I L e r := by
  obtain ⟨A,z,b,k⟩ := a
  exact ⟨A,z,h.restore s m he d xu b k,k⟩

lemma escape_short (m : Mesh I) (sep : Separate I) (s : Socket I C L r)
    (short : Short I C L) (he : e ∈ C) (d : Edge I e r x) : Escape I L e r := by
  by_cases xt : x ∈ terminals I L
  · have a := start_rooted m s he d
    exact ⟨_,_,a.answer m s xt,a.open_end⟩
  obtain ⟨A,z,a,nz,safe⟩ := ready m sep s he d xt
  by_cases zt : z ∈ terminals I L
  · exact ⟨_,_,a.answer m s zt,a.open_end⟩
  obtain ⟨i,u,t,ht,q⟩ := short z a.end_ring zt
  have rt : r ≠ t := by
    intro eq
    subst t
    have n : i ≠ e := fun eq => (d.ends m (eq ▸ q.left)).elim q.ne nz
    have two : degree I (insert e A) r = 2 := by
      rw [degree_add a.open_end,if_pos d.left,a.path.first]
    have use : i ∈ A := (mem_insert.mp (at_two (insert_subset (s.sub he) a.sub) two
      (is_terminal.mp ht) (s.sub u) q.right)).resolve_left n
    exact no_end_edge a.path (a.active (on_support he d.right)) d.ne.symm nz.symm
      use q.symm (fun _ h => q.symm.ends m h)
  have two := a.path.two (safe (s.sub u) q) rt.symm q.ne.symm
  have use := at_two a.sub two (is_terminal.mp ht) (s.sub u) q.right
  exact ⟨_,_,a.end_at_predecessor m s safe zt use q ht rt,
    fun k => a.open_end (mem_of_mem_erase k)⟩




end
end Gillibert.Harbor
end

section
/-! The terminal portion of a path lying on a prescribed set of edges. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U : Finset P} {N : Finset E}

variable {G F K : Finset E} {l n : ℕ}

/-- Every cycle avoiding all terminals lies inside G. -/
def Guards (I : P → E → Prop) (L G : Finset E) :=
  ∀ K ⊆ L, Ring I K → (∀ p ∈ points I K, p ∉ terminals I L) → K ⊆ G

/-- Edges reachable from z while staying within D and G. -/
def fringe (I : P → E → Prop) (D G : Finset E) (z : P) :=
  (D ∩ G).filter (fun i => ∃ p, I p i ∧ Same I (D ∩ G) z p)

omit [Fintype E] in
lemma at_fringe (hd : i ∈ D) (hg : i ∈ G) (l : I p i) (a : Same I (D ∩ G) z p) :
    i ∈ fringe I D G z := mem_filter.mpr ⟨mem_inter.mpr ⟨hd,hg⟩,p,l,a⟩

omit [Fintype E] in
lemma fringe_start (a : Stroke I D r z) (u : e ∈ D) (n : e ∉ G) (q : I z e) :
    fringe I D G z = ∅ := by
  let f : P → Bit := fun p => if p = z then 1 else 0
  have off (i : E) (h : i ∈ D ∩ G) (p : P) (l : I p i) : p ≠ z := by
    intro eq
    subst p
    have := at_leaf a.last u q (mem_inter.mp h).1 l
    exact n (this ▸ (mem_inter.mp h).2)
  have fixed : ConstantOn I (D ∩ G) f := fun i h p w hp hw =>
    (if_neg (off i h p hp)).trans (if_neg (off i h w hw)).symm
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨h,p,l,c⟩ := mem_filter.mp hi
  have := c f fixed
  simp [f,off i h p l] at this

lemma fringe_grow (m : Mesh I) (fresh : y ∉ points I D) (d : Edge I e z y) :
    fringe I (insert e D) G y ⊆ insert e (fringe I D G z) := by
  intro i hi
  obtain ⟨h,p,l,c⟩ := mem_filter.mp hi
  obtain ⟨u,v⟩ := mem_inter.mp h
  rcases mem_insert.mp u with eq|u
  · exact mem_insert.mpr (.inl eq)
  refine mem_insert_of_mem (at_fringe u v l ?_)
  intro f hf
  let a : P → Bit := fun t => if t = y then f z else f t
  have on (t : P) (ht : t ∈ points I D) : a t = f t :=
    if_neg (fun eq : t = y => fresh (eq ▸ ht))
  have ok : ConstantOn I (insert e D ∩ G) a := by
    intro j hj p w hp hw
    obtain ⟨ja,jg⟩ := mem_inter.mp hj
    rcases mem_insert.mp ja with eq|ja
    · subst j
      rcases d.ends m hp with rfl|rfl <;> rcases d.ends m hw with rfl|rfl <;> simp [a]
    rw [on _ (on_support ja hp),on _ (on_support ja hw)]
    exact hf _ (mem_inter.mpr ⟨ja,jg⟩) p w hp hw
  have eq := c a ok
  rw [on _ (on_support u l)] at eq
  exact (show a y = f z from if_pos rfl).symm.trans eq

lemma fringe_contains (m : Mesh I) (s : Stroke I A z y) (d : A ⊆ D) (g : A ⊆ G) :
    A ⊆ fringe I D G z := by
  intro i hi
  obtain ⟨u,_,_,all⟩ := tips_pair m i
  have l := (all u).mpr (.inl rfl)
  exact at_fringe (d hi) (g hi) l
    ((same_of_conn s.link s.left (on_support hi l)).mono (subset_inter d g))

lemma Stroke.closed (a : Stroke I A x y) (m : Mesh I) (d : Edge I e x y) (n : e ∉ A) :
    Ring I (insert e A) := by
  refine ⟨a.link.grow a.left d.left,?_⟩
  intro p
  rw [degree_add n]
  by_cases h : I p e
  · rw [if_pos h]
    rcases d.ends m h with rfl|rfl
    · right
      rw [a.first]
    right
    rw [a.last]
  rw [if_neg h,add_zero]
  exact a.mid p (fun px => h (px ▸ d.left)) (fun py => h (py ▸ d.right))




end
end Gillibert.Harbor
end

section
/-! At most one neighbor of a hub can be blocked by the double slot. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {C : Finset B}

/-- Neither a double edge nor a triangle can make a pair of blocked
contacts at the same hub. -/
def Narrow (F : D → B → Prop) (x : B) : Prop :=
  ∀ ⦃i j u p q⦄, Edge F i u p → Edge F j u q → F p x → F q x → i = j

lemma ring_four (girth : AtLeast F 4) (ne : C.Nonempty) (h : Ring F C) :
    4 ≤ C.card := by
  let v : Vectors B := fun i => if i ∈ C then 1 else 0
  have off : ∀ i ∉ C, v i = 0 := fun _ n => if_neg n
  have on : ∀ i ∈ C, v i = 1 := fun _ n => if_pos n
  have zero : checks F v = 0 := by
    funext p
    have eq : ∑ i ∈ part F C p, v i = ∑ _ ∈ part F C p, (1 : Bit) :=
      sum_congr rfl fun _ y => on _ (mem_part.mp y).1
    rw [local_checks F C off,eq,sum_const]
    change degree F C p • (1 : Bit) = 0
    rcases h.flat p with y|y
    · rw [y,zero_smul]
    rw [y,two_smul,twice]
  have nonzero : v ≠ 0 := by
    obtain ⟨i,hi⟩ := ne
    intro eq
    exact one_ne_zero ((on _ hi).symm.trans (congrFun eq i))
  refine (girth v zero nonzero).trans (card_le_card ?_)
  intro i hi
  by_contra n
  exact one_ne_zero ((mem_filter.mp hi).2.symm.trans (off _ n))

lemma narrow_of_girth (m : Mesh F) (girth : AtLeast F 4) (x : B) : Narrow F x := by
  intro i j u p q g f hp hq
  by_cases pq : p = q
  · subst q
    exact separate_of_girth m (by decide : 3 ≤ 4) girth g f
  obtain ⟨a,y⟩ := one_stroke m g.symm
  have n : q ∉ points F {i} := by simp [y,Ne.symm pq,f.ne.symm]
  obtain ⟨w,_⟩ := append_tip m a f n
  have away : ¬F u x := fun k => (Edge.ends (show Edge F x p q from ⟨hp,hq,pq⟩) m k).elim
    g.ne f.ne
  have nx : x ∉ insert j ({i} : Finset B) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun y => away (y ▸ f.left),fun y => away (y ▸ g.left)⟩
  have z := ring_four girth (insert_nonempty _ _) (w.closed m ⟨hp,hq,pq⟩ nx)
  have := card_insert_le x (insert j ({i} : Finset B))
  have := card_insert_le j ({i} : Finset B)
  rw [card_singleton] at this
  omega


/-- The extra double-slot case allows a triangle through the pinned end. -/
def Allowed (F : D → B → Prop) (x : B) (pin protect : D → Prop) :=
  Restricted F x protect ∨ ((∃ d, F d x ∧ pin d) ∧ ∀ p, ¬protect p)

/-- The contacts not used by a particular chain. -/
def spare (F : D → B → Prop) (x : B) (V : Positions D B)
    (A T : Finset D) (C : Finset B) (u : D) :=
  part F (ports F x V (fun _ => False) A T \ C) u

/-- All remaining neighbors are exceptions to the exchange rule. -/
def Sealed (F : D → B → Prop) (x : B) (V : Positions D B) (protect : D → Prop)
    (A T : Finset D) (C : Finset B) (u : D) :=
  ∀ i ∈ spare F x V A T C u, ∀ p, Edge F i u p → F p x ∨ protect p

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

lemma quantity (h : Good F x V A T u) (s : C ⊆ ports F x V protect A T) :
    contact F x T u = degree F C u + (spare F x V A T C u).card := by
  rw [← c.degree_hub h]
  exact sub_degree (Subset.trans s ports_sub) _

/-- A contact touching x has only one edge outside the tree and x. -/
lemma unique_hub (h : Good F x V A T u) (k : Good F x V A T v)
    (hp : p ∈ T) (y : F p x) (g : Edge F i u p) (f : Edge F j v p) : u = v := by
  by_cases eq : i = j
  · subst j
    exact (f.ends c.mesh g.left).resolve_right g.ne
  have xi : i ≠ x := (h.all c.mesh c.game.toPlay c.red.region.sub g).1
  have xj : j ≠ x := (k.all c.mesh c.game.toPlay c.red.region.sub f).1
  have no : x ∉ inside F x T := fun a => (in_iff.mp a).1 rfl
  have ni : i ∉ insert x (inside F x T) := fun z =>
    c.out h (inside_point ((mem_insert.mp z).resolve_left xi) g.left)
  have nj : j ∉ insert i (insert x (inside F x T)) := fun z =>
    c.out k (inside_point ((mem_insert.mp ((mem_insert.mp z).resolve_left
      (Ne.symm eq))).resolve_left xj) f.left)
  have b := cap c.mesh (insert j (insert i (insert x (inside F x T)))) p
  rw [degree_add nj,degree_add ni,degree_add no,if_pos y,if_pos g.right,if_pos f.right] at b
  have := c.red.tree.inner_positive c.mesh c.two hp
  omega

lemma many_spares (sep : Separate F) (alt : Allowed F x pin protect)
    (h : Good F x V A T u) (a : Sealed F x V protect A T C u)
    (z : 2 ≤ (spare F x V A T C u).card) :
    (spare F x V A T C u).card ≤ 2 ∧
    (∃ p ∈ T, pin p ∧ Near F x u p) ∧
    (∀ v, Good F x V A T v → u ≠ v → Sealed F x V protect A T C v →
      (spare F x V A T C v).card = 0) := by
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp z
  obtain ⟨k,y⟩ := mem_part.mp hi
  obtain ⟨l,w⟩ := mem_part.mp hj
  obtain ⟨p,g⟩ := mate c.mesh y
  obtain ⟨q,f⟩ := mate c.mesh w
  have hp := (c.cross (mem_sdiff.mp k).1 g (c.out h)).2
  have hq := (c.cross (mem_sdiff.mp l).1 f (c.out h)).2
  rcases alt with e|⟨⟨d,hd,pinD⟩,free⟩
  · exact (n (e g f (a i hi p g) (a j hj q f))).elim
  have px := (a i hi p g).resolve_right (free p)
  have qx := (a j hj q f).resolve_right (free q)
  have edge : Edge F x p q := ⟨px,qx,by rintro rfl; exact n (sep g f)⟩
  refine ⟨?_,?_,?_⟩
  · have sub : spare F x V A T C u ⊆ {i,j} := by
      intro b hb
      obtain ⟨r,o⟩ := mate c.mesh (mem_part.mp hb).2
      have rx := (a b hb r o).resolve_right (free r)
      rw [mem_insert,mem_singleton]
      rcases edge.ends c.mesh rx with rfl|rfl
      · exact .inl (sep o g)
      exact .inr (sep o f)
    exact (card_le_card sub).trans (card_pair n).le
  · rcases edge.ends c.mesh hd with rfl|rfl
    · exact ⟨_,hp,pinD,i,(h.all c.mesh c.game.toPlay c.red.region.sub g).1,g⟩
    exact ⟨_,hq,pinD,j,(h.all c.mesh c.game.toPlay c.red.region.sub f).1,f⟩
  intro v hv ne av
  by_contra v0
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero v0)
  obtain ⟨r,o⟩ := mate c.mesh (mem_part.mp hb).2
  have rx := (av b hb r o).resolve_right (free r)
  rcases edge.ends c.mesh rx with rfl|rfl
  · exact ne (c.unique_hub h hv hp px g o)
  exact ne (c.unique_hub h hv hq qx f o)

end Crown


end
end Gillibert.Line.Signal.Bike
end

section
/-! A longest chain must close, since both ends cannot have contact two. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

variable {C Z : Finset B}

def Looped (F : D → B → Prop) (Z : Finset B) := ∃ R ⊆ Z, R.Nonempty ∧ Ring F R

lemma extend_segment (m : Mesh F) (ac : ¬Looped F Z) (s : C ⊆ Z)
    (a : Segment F C t u) (g : Edge F i u p) (e : i ∈ Z) (n : i ∉ C) :
    Stroke F (insert i C) t p := by
  rcases a with h|⟨rfl,rfl⟩
  · have np : p ∉ points F C := by
      intro hp
      obtain ⟨L,sub,r⟩ := stroke_of_same m (same_of_conn h.link h.right hp) g.ne
      exact ac ⟨_,insert_subset e (sub.trans s),insert_nonempty i L,
        r.closed m g (fun z => n (sub z))⟩
    exact (append_tip m h g np).1
  simpa only [insert_empty_eq] using (one_stroke m g).1

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

lemma longest_end (ac : ¬Looped F (ports F x V protect A T))
    (ht : Good F x V A T t) (hu : Good F x V A T u) (s : C ⊆ ports F x V protect A T)
    (a : Segment F C t u)
    (best : ∀ R ⊆ ports F x V protect A T, ∀ v w, Good F x V A T v → Good F x V A T w →
      Segment F R v w → R.card ≤ C.card) :
    Sealed F x V protect A T C u := by
  intro i f p g
  by_contra! h
  obtain ⟨z,w⟩ := mem_part.mp f
  obtain ⟨l,ni⟩ := mem_sdiff.mp z
  have hp := (c.cross l g (c.out hu)).2
  have hi : i ∈ ports F x V protect A T := port_iff.mpr ⟨_,_,hu,hp,g,h.2⟩
  have b := extend_segment c.mesh ac s a g hi ni
  obtain ⟨j,n,y,_,d⟩ := hu.further c.red c.game c.mesh hp g
    (c.free hu) h.2 (c.lower hu)
  obtain ⟨v,_,f,hv⟩ := d.resolve_left (fun q => h.1 (q ▸ y))
  have hj : j ∈ ports F x V protect A T := port_iff.mpr ⟨_,_,hv,hp,f.symm,h.2⟩
  have nj : j ∉ insert i C :=
    fun z => n (at_leaf b.last (mem_insert_self _ _) g.right z y)
  have w := extend_segment c.mesh ac (insert_subset hi s) (.inl b) f hj nj
  have lim := best _ (insert_subset hj (insert_subset hi s)) _ _ ht hv (.inl w)
  rw [card_insert_of_notMem nj,card_insert_of_notMem ni] at lim
  omega

theorem circuit (sep : Separate F) (alt : Allowed F x pin protect) : Looped F (ports F x V protect A T) := by
  by_contra h
  let Z := ports F x V protect A T
  let S := Z.powerset.filter fun R =>
    ∃ v w, Good F x V A T v ∧ Good F x V A T w ∧ Segment F R v w
  have ne : S.Nonempty := by
    obtain ⟨u,g,_⟩ := c.hub
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),u,u,g,g,.inr ⟨rfl,rfl⟩⟩⟩
  obtain ⟨C,y,maxC⟩ := exists_max_image S Finset.card ne
  obtain ⟨q,t,u,ht,hu,p⟩ := mem_filter.mp y
  have s := mem_powerset.mp q
  have best : ∀ R ⊆ Z, ∀ v w, Good F x V A T v → Good F x V A T w →
      Segment F R v w → R.card ≤ C.card :=
    fun R r v w a b g => maxC R (mem_filter.mpr ⟨mem_powerset.mpr r,v,w,a,b,g⟩)
  rcases p with a|⟨rfl,_⟩
  · have l := c.longest_end h ht hu s (.inl a) best
    have r := c.longest_end h hu ht s (.inl a.reversed) best
    have lu := c.lower hu
    have lt := c.lower ht
    have qu := c.quantity hu s
    have qt := c.quantity ht s
    rw [a.last] at qu
    rw [a.first] at qt
    by_cases v : 2 ≤ (spare F x V A T C u).card
    · have := (c.many_spares sep alt hu l v).2.2 t ht a.ne.symm r
      omega
    by_cases v' : 2 ≤ (spare F x V A T C t).card
    · have := (c.many_spares sep alt ht r v').2.2 u hu a.ne l
      omega
    exact c.oppose s a (c.out ht) (c.out hu) (by omega) (by omega)
  obtain ⟨v,hv,avoid⟩ := c.hub
  have l := c.longest_end h hv hv s (.inr ⟨rfl,rfl⟩) best
  have z := c.quantity hv s
  rw [degree_empty] at z
  have y := c.lower hv
  obtain ⟨b,⟨p,hp,pinned,near⟩,_⟩ := c.many_spares sep alt hv l (by omega)
  exact avoid (by omega) _ hp near pinned

end Crown

end
end Gillibert.Line.Signal.Bike
end

section
/-! Opening the ring at a red leaf exposes the two opposing terminal sweeps. -/
namespace Gillibert.Line.Signal.Bike
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B}
variable {pin protect : D → Prop}

namespace Crown
variable (c : Crown F x V pin protect A T)
include c

theorem finish (sep : Separate F) (h : Looped F (ports F x V protect A T)) :
    ∃ B P p, V B P p ∧ SafeSweep F x V protect B P p := by
  obtain ⟨R,s,⟨e,he⟩,ring⟩ := h
  obtain ⟨t,p,ht,hp,g,_⟩ := port_iff.mp (s he)
  obtain ⟨path,all⟩ := cut_ring c.mesh ring he g
  obtain ⟨j,hj,y⟩ := Harbor.witness path.right
  obtain ⟨u,f⟩ := mate c.mesh y
  have je := (mem_erase.mp hj).1
  have jr := (mem_erase.mp hj).2
  have hu := c.back (s jr) f hp
  obtain ⟨seg,z⟩ := peel c.mesh path hj f
  rw [all] at z
  have sub : (R.erase e).erase j ⊆ ports F x V protect A T :=
    fun _ hi => s (mem_erase.mp (mem_erase.mp hi).2).2
  obtain ⟨O,b,o⟩ := ht.choose c.red c.game.toPlay c.mesh g hp
  obtain ⟨P,vP,_,hold,i,hi,first⟩ := c.chain ht b o sub seg (c.out hu)
    (fun h => notMem_erase _ _ (mem_erase.mp h).2)
  rw [z] at vP
  have out : ¬P u j := by
    intro w
    rw [(c.game.board vP).sole first w] at hi
    exact (mem_insert.mp hi).elim je (notMem_erase _ _)
  have last := c.game.pivot vP f.symm out
  have brd := c.game.board last
  let L := switched A ((points F R).erase p)
  let H := univ.filter fun q => q ∉ T
  have hH (q : D) : q ∈ H ↔ q ∉ T := by simp [H]
  have drop (q : D) (hq : q ∈ points F R) (n : q ∉ H) (ne : q ≠ p) : q ∉ L := by
    have qa := c.red.region.sub (by simpa only [hH,not_not] using n : q ∈ T)
    simp [L,switched,hq,ne,qa]
  have side (i : B) (hi : i ∈ R) (u v : D) (g : Edge F i u v) : u ∈ H ↔ v ∉ H := by
    rw [hH,hH,not_not]
    rcases port_ends c.mesh (s hi) g with ⟨h,n⟩|⟨h,n⟩
    · exact iff_of_true (c.out h) n
    exact iff_of_false (not_not.mpr n) (c.out h)
  have safe (w : D) (hw : w ∈ points F R) (n : w ∉ H) : ¬protect w := by
    obtain ⟨i,hi,z⟩ := Harbor.witness hw
    exact c.exposed (s hi) z (by simpa only [hH,not_not] using n)
  have both (k : B) (hk : k ∈ R) :
      ∃ t p, Edge F k t p ∧ ¬protect p ∧
        ∃ A O P, V A O t ∧ p ∈ A ∧ O t k ∧ V A P t ∧ ¬P t k := by
    obtain ⟨a,b,ha,hb,d,n⟩ := port_iff.mp (s hk)
    obtain ⟨O,l,r⟩ := ha.choose c.red c.game.toPlay c.mesh d hb
    obtain ⟨P,l',r'⟩ := ha.alternative c.red c.game.toPlay c.mesh (c.lower ha) k
    exact ⟨_,_,d,n,_,_,_,l,mem_insert_of_mem (c.red.region.sub hb),r,l',r'⟩
  have missing (w : D) (hw : w ∈ points F R) (n : w ∈ H) : ∃ A O t, V A O t ∧ w ∉ A := by
    obtain ⟨i,hi,z⟩ := Harbor.witness hw
    obtain ⟨q,d⟩ := mate c.mesh z
    obtain ⟨gw,hq⟩ := c.cross (s hi) d ((hH w).mp n)
    obtain ⟨k,hk,y,f,_⟩ := remaining c.mesh ring hi d.right
    have gy := c.back (s (mem_erase.mp hk).2) f hq
    have ne : w ≠ y := by
      rintro rfl
      exact (mem_erase.mp hk).1 (sep f d.symm)
    obtain ⟨P,b⟩ := gy.play
    exact ⟨_,_,_,b,fun h => (mem_insert.mp h).elim ne gw.fresh⟩
  refine ⟨L,_,p,last,R,H,ring,fun y => c.blocked (s y) rfl,on_support he g.right,
    fun h => (hH _).mp h hp,side,?_,drop,safe,both,missing⟩
  intro k hk w hw a
  obtain ⟨q,d⟩ := mate c.mesh a
  apply brd.arrows.other d.symm
  intro o
  have eq : q = p := by
    by_contra n
    exact drop q (on_support hk d.right) ((side k hk w q d).mp hw) n (brd.arrows.on o)
  subst q
  by_cases ke : k = e
  · subst k
    exact ((brd.one g (c.blocked (s he))).mp (by rwa [assign,if_neg je.symm])) o
  have kj := at_leaf path.last hj y (mem_erase.mpr ⟨ke,hk⟩) d.right
  subst k
  exact ((brd.one f.symm (c.blocked (s jr))).mp (by simp [assign])) o

end Crown

theorem flexible_of_allowed (m : Mesh F) (sep : Separate F) (n : Allowed F x pin protect)
    (a : Rules F x V pin protect) : ∃ A O t, V A O t ∧ SafeSweep F x V protect A O t := by
  obtain ⟨A,T,c⟩ := crown_exists m sep a
  exact c.finish sep (c.circuit sep n)

theorem flexible : Flexible := by
  intro D B d b F x V pin protect m sep n a
  exact flexible_of_allowed m sep (.inl n) a

theorem flexible_at_pin (m : Mesh F) (sep : Separate F) (hx : F u x) (q : pin u)
    (a : Rules F x V pin (fun _ => False)) :
    ∃ A O t, V A O t ∧ SafeSweep F x V (fun _ => False) A O t :=
  flexible_of_allowed m sep (.inr ⟨⟨_,hx,q⟩,fun _ => id⟩) a

theorem objective_of_narrow (m : Mesh F) (sep : Separate F) (n : Narrow F x)
    (a : Moves F x V) : ∃ A O t, V A O t ∧ Sweeps F x A O t := by
  have y : Restricted F x (fun _ => False) := by
    intro i j u p q g f hp hq
    exact n g f (hp.resolve_right id) (hq.resolve_right id)
  obtain ⟨A,O,t,b,k⟩ := flexible_of_allowed m sep (.inl y) a.rules
  exact ⟨A,O,t,b,k.forget⟩

theorem objective : Objective := by
  intro D B d b F x V m g a
  exact objective_of_narrow m (separate_of_girth m (by decide : 3 ≤ 4) g)
    (narrow_of_girth m g x) a




end
end Gillibert.Line.Signal.Bike
end

section
/-! A terminal exit when the ordinary graph is a once-subdivided trivalent graph. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r : P}

/-- Every prescribed root edge can be omitted by a dominating path from the root
to some other terminal, retaining all terminals. -/
theorem escape_subdivided (m : Mesh I) (girth : AtLeast I 8) (s : Socket I C L r)
    (u : Uniform I L) (he : e ∈ C) (cut : Edge I e r x) :
    Escape I L e r :=
  u.escape s m girth Bike.objective he cut

theorem answer_subdivided (m : Mesh I) (girth : AtLeast I 8) (s : Socket I C L r)
    (u : Uniform I L) : ∃ A z, Answer I L A r z :=
  u.answer s m girth Bike.objective




end
end Gillibert.Harbor
end

section
/-! Following a chain when the graph may also have one-ended slots. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}


omit [Fintype V] in
lemma pair_at (two : (tips J s).card = 2) :
    ∃ a c, a ≠ c ∧ ∀ d, J d s ↔ d = a ∨ d = c := by
  obtain ⟨a,c,n,h⟩ := card_eq_two.mp two
  exact ⟨a,c,n,fun d => by rw [← mem_tips J d s,h,mem_insert,mem_singleton]⟩

omit [Fintype V] in
lemma another_at (two : (tips J s).card = 2) (u : J a s) : ∃ c, Edge J s a c := by
  obtain ⟨b,c,n,h⟩ := pair_at two
  rcases (h _).mp u with rfl|rfl
  · exact ⟨c,u,(h _).mpr (.inr rfl),n⟩
  exact ⟨b,u,(h _).mpr (.inl rfl),n.symm⟩

omit [Fintype V] in
lemma same_erase (ring : Ring J R) (two : ∀ i ∈ R, (tips J i).card = 2)
    (sr : s ∈ R) (qr : q ∈ points J R) (ar : a ∈ points J R) :
    Same J (R.erase s) q a := by
  intro f hf
  have bal : ∑ i ∈ R, ∑ u, (if J u i then f u else 0) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    rw [← sum_filter,sum_const]
    change degree J R u • f u = 0
    rcases ring.flat u with h|h
    · rw [h,zero_smul]
    rw [h,two_smul,bit_add]
  have at_slot (i : V) (ir : i ∈ R) (n : i ≠ s) :
      ∑ u, (if J u i then f u else 0) = 0 := by
    obtain ⟨b,c,k,h⟩ := pair_at (two _ ir)
    rw [two_sum _ b c k.symm h f,hf i (mem_erase.mpr ⟨n,ir⟩) _ _
      ((h _).mpr (.inl rfl)) ((h _).mpr (.inr rfl)),bit_add]
  rw [sum_eq_single_of_mem s sr at_slot] at bal
  have all : ConstantOn J R f := by
    intro i ir u v iu iv
    by_cases h : i = s
    · subst i
      obtain ⟨b,c,k,h⟩ := pair_at (two _ sr)
      rw [two_sum _ b c k.symm h f] at bal
      have eq := add_right_cancel (bal.trans (bit_add (f c)).symm)
      rcases (h _).mp iu with rfl|rfl <;> rcases (h _).mp iv with rfl|rfl <;>
        first | rfl | exact eq | exact eq.symm
    exact hf _ (mem_erase.mpr ⟨h,ir⟩) _ _ iu iv
  exact ring.link f all _ qr _ ar

inductive Strand (J : U → V → Prop) (q : U) : U → Finset V → Prop where
  | start : Strand J q q ∅
  | step {a c : U} {s : V} {K : Finset V} :
      Strand J q c K → Edge J s a c → a ≠ q → a ∉ points J K → Strand J q a (insert s K)

namespace Strand
omit [Fintype V]

lemma back (k : Strand J q a K) (n : a ≠ q) :
    ∃ c s D, Strand J q c D ∧ Edge J s a c ∧ a ∉ points J D ∧ K = insert s D := by
  cases k with
  | start => exact (n rfl).elim
  | step h g _ u => exact ⟨_,_,_,h,g,u,rfl⟩

lemma last (k : Strand J q a K) : a = q ∨ a ∈ points J K := by
  cases k with
  | start => exact .inl rfl
  | step _ g => exact .inr (on_support (mem_insert_self _ _) g.left)

lemma initial (k : Strand J q a K) (two : ∀ i ∈ K, (tips J i).card = 2) (p : c ∈ points J K) :
    ∃ L ⊆ K, Strand J q c L := by
  induction k with
  | start =>
    have h := positive.mp p
    rw [degree_empty] at h
    omega
  | @step a u s K h g n v ih =>
    by_cases ca : c = a
    · exact ⟨_,Subset.rfl,ca.symm ▸ h.step g n v⟩
    by_cases cu : c = u
    · exact ⟨_,subset_insert _ _,cu.symm ▸ h⟩
    obtain ⟨j,hj,b⟩ := Harbor.witness p
    by_cases eq : j = s
    · subst j
      have eq : tips J s = {a,u} := by
        symm
        exact eq_of_subset_of_card_le (insert_subset ((mem_tips ..).mpr g.left)
          (singleton_subset_iff.mpr ((mem_tips ..).mpr g.right)))
          (by rw [two _ (mem_insert_self _ _),card_pair g.ne])
      have z := (mem_tips ..).mpr b
      rw [eq,mem_insert,mem_singleton] at z
      exact False.elim (z.elim ca cu)
    obtain ⟨D,sb,d⟩ := ih (fun _ x => two _ (mem_insert_of_mem x)) (on_support ((mem_insert.mp hj).resolve_left eq) b)
    exact ⟨_,sb.trans (subset_insert _ _),d⟩

lemma of_same (two : ∀ i ∈ R, (tips J i).card = 2) (m : Same J R q a) :
    ∃ K ⊆ R, Strand J q a K := by
  let Reach (u : U) := ∃ K ⊆ R, Strand J q u K
  have self : Reach q := ⟨_,empty_subset _,.start⟩
  have along (i : V) (ir : i ∈ R) (u v : U) (ui : J u i) (vi : J v i) (hu : Reach u) :
      Reach v := by
    by_cases vu : v = u
    · exact vu.symm ▸ hu
    by_cases vq : v = q
    · exact vq.symm ▸ self
    obtain ⟨K,s,k⟩ := hu
    by_cases p : v ∈ points J K
    · obtain ⟨L,sl,d⟩ := k.initial (fun _ z => two _ (s z)) p
      exact ⟨L,sl.trans s,d⟩
    exact ⟨_,insert_subset ir s,k.step ⟨vi,ui,vu⟩ vq p⟩
  let f : U → Bit := fun u => if Reach u then 1 else 0
  have h : ConstantOn J R f := by
    intro i ir u v ui vi
    have e : Reach u ↔ Reach v := ⟨along i ir u v ui vi,along i ir v u vi ui⟩
    simp [f,e]
  by_contra n
  exact one_ne_zero ((if_pos self).symm.trans ((m f h).trans (if_neg n)))

end Strand



end
end Gillibert.Harbor
end

section
/-! Rotations along an alternating circuit of exposed contacts. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}


/-- The two sites of a slot belong to distinct cores. -/
structure MovesOn (I : P → E → Prop) (r : P) (J : U → V → Prop)
    (R : Finset V) (H : Finset U) (core : U → P) (wire : U → V → E)
    (live : Finset E → U → Prop) : Prop where
  ambient : Mesh I
  pair : ∀ i ∈ R, (tips J i).card = 2
  inject : Function.Injective core
  sep : ∀ a, r ≠ core a
  meet : ∀ ⦃a s⦄, J a s → I (core a) (wire a s)
  unique : ∀ ⦃a s c l⦄, J a s → J c l → wire a s = wire c l → s = l
  path : ∀ ⦃A a⦄, live A a → Stroke I A r (core a)
  spin : ∀ ⦃A a c s⦄, live A a → s ∈ R → Edge J s a c → wire c s ∈ A →
    ∃ B, live B c ∧ A.erase (wire c s) ⊆ B ∧ points I B = points I A
  trade : ∀ ⦃A a c s⦄, live A a → a ∈ H → s ∈ R → Edge J s a c → wire a s ∈ A →
    core c ∉ points I A →
    ∃ B, live B c ∧ A.erase (wire a s) ⊆ B ∧ points I B ⊆ insert (core c) (points I A)

/-- A route along the circuit toward the first occupied core on a rooted path.
The prefix D is kept unchanged throughout. -/
structure Onward (I : P → E → Prop) (J : U → V → Prop) (R : Finset V) (H : Finset U)
    (core : U → P) (wire : U → V → E)
    (D A : Finset E) (K : Finset V) (a q : U) : Prop where
  keep : D ⊆ A
  way : Strand J q a K
  inside : K ⊆ R
  bare : a ∉ H
  chosen : q ∈ H
  split : ∀ ⦃s u v⦄, s ∈ K → Edge J s u v → (u ∈ H ↔ v ∉ H)
  free : ∀ ⦃s u⦄, s ∈ K → u ∈ H → J u s → wire u s ∈ A ∧ wire u s ∉ D
  out : ∀ ⦃u⦄, u ∈ points J K → u ∉ H → u ≠ a → core u ∉ points I A

namespace MovesOn
variable (m : MovesOn I r J R H core wire live)
include m

omit [Fintype V] in
lemma approach {A : Finset E} {a : U} {K : Finset V} (p : live A a) (pr : Stroke I D r (core q))
    (h : Onward I J R H core wire D A K a q) : False := by
  obtain ⟨c,s,L,step,sc,na,eq₁⟩ := h.way.back (by rintro rfl; exact h.bare h.chosen)
  subst K
  have sk := mem_insert_self s L
  have hc : c ∈ H := (h.split sk sc.symm).mpr h.bare
  obtain ⟨ca,cd⟩ := h.free sk hc sc.right
  obtain ⟨B,pb,ab,pts⟩ := m.spin p (h.inside sk) sc ca
  have db : D ⊆ B := fun i di => ab (mem_erase.mpr
    ⟨fun eq => cd (eq ▸ di),h.keep di⟩)
  by_cases cq : c = q
  · subst c
    have eq := Stroke.unique m.ambient pr (m.path pb) db
    have anew : core a ∈ points I D := eq.symm ▸ pts.symm ▸ (m.path p).right
    have a1 := degree_mono I h.keep (core a)
    rw [pr.two anew (m.sep a).symm (m.inject.ne sc.ne),(m.path p).last] at a1
    omega
  obtain ⟨d,l,M,w2,fd,nc,eq⟩ := step.back cq
  subst L
  have ld := fd
  have lk := mem_insert_self l M
  have lk0 : l ∈ insert s (insert l M) := mem_insert_of_mem lk
  have ns : s ∉ insert l M := fun y => na (on_support y sc.left)
  have nl : l ∉ M := fun y => nc (on_support y ld.left)
  have ls : l ≠ s := fun e => ns (e ▸ lk)
  have hd : d ∉ H := (h.split lk0 ld).mp hc
  have nd : d ≠ a := fun e => na (e ▸ on_support lk ld.right)
  have outd := h.out (on_support lk0 ld.right) hd nd
  obtain ⟨cl,dl⟩ := h.free lk0 hc ld.left
  have clb := ab (mem_erase.mpr ⟨fun e => ls (m.unique ld.left sc.right e),cl⟩)
  obtain ⟨C,pc,bc,ptc⟩ := m.trade pb hc (h.inside lk0) ld clb (pts ▸ outd)
  have ss : M ⊆ insert s (insert l M) := (subset_insert _ _).trans (subset_insert _ _)
  have h2 : Onward I J R H core wire D C M d q := by
    refine ⟨fun i di => bc (mem_erase.mpr ⟨fun eq => dl (eq ▸ di),db di⟩),
      w2,ss.trans h.inside,hd,h.chosen,fun _ _ _ it => h.split (ss it),?_,?_⟩
    · intro i u it um ui
      obtain ⟨ia,id⟩ := h.free (ss it) um ui
      have il : i ≠ l := fun e => nl (e ▸ it)
      have is : i ≠ s := fun e => ns (e ▸ mem_insert_of_mem it)
      refine ⟨bc (mem_erase.mpr ⟨fun e => il (m.unique ui ld.left e),
        ab (mem_erase.mpr ⟨fun e => is (m.unique ui sc.right e),ia⟩)⟩),id⟩
    intro u ut um ud ua
    have ub := (mem_insert.mp (ptc ua)).resolve_left (m.inject.ne ud)
    have ua : u ≠ a := fun e => na (e ▸ points_mono J (subset_insert _ _) ut)
    exact h.out (points_mono J ss ut) um ua (pts ▸ ub)
  exact approach pc pr h2
termination_by K.card
decreasing_by rw [eq₁,eq,card_insert_of_notMem ns,card_insert_of_notMem nl]; omega

end MovesOn



end
end Gillibert.Harbor
end

section
/-! No alternating circuit can be present at the tip of an admissible route. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}


omit [Fintype V] in
theorem MovesOn.no_sweep (m : MovesOn I r J R H core wire live)
    (p : live A a) (ring : Ring J R) (ta : a ∈ points J R) (tn : a ∉ H)
    (split : ∀ i ∈ R, ∀ u v, Edge J i u v → (u ∈ H ↔ v ∉ H))
    (use : ∀ i ∈ R, ∀ u ∈ H, J u i → wire u i ∈ A)
    (free : ∀ w ∈ points J R, w ∉ H → w ≠ a → core w ∉ points I A) : False := by
  let W := (H ∩ points J R).image core
  have nr : r ∉ W := by
    intro hr
    obtain ⟨u,_,eq⟩ := mem_image.mp hr
    exact m.sep u eq.symm
  have touch : ∃ t ∈ W, t ∈ points I A := by
    obtain ⟨i,ir,ia⟩ := Harbor.witness ta
    obtain ⟨u,ed⟩ := another_at (m.pair _ ir) ia
    have hu := (split i ir u a ed.symm).mpr tn
    exact ⟨core u,mem_image.mpr ⟨u,mem_inter.mpr ⟨hu,on_support ir ed.right⟩,rfl⟩,
      on_support (use i ir u hu ed.right) (m.meet ed.right)⟩
  obtain ⟨D,s,z,zw,d,first⟩ := first_site m.ambient (m.path p) W nr touch
  obtain ⟨q,qw,rfl⟩ := mem_image.mp zw
  obtain ⟨qh,qr⟩ := mem_inter.mp qw
  obtain ⟨i,ir,iq,only⟩ :
      ∃ i ∈ R, J q i ∧ ∀ l ∈ R, J q l → wire q l ∈ D → l = i := by
    by_cases hit : ∃ i ∈ R, J q i ∧ wire q i ∈ D
    · obtain ⟨i,ir,iq,id⟩ := hit
      exact ⟨i,ir,iq,fun _ _ lq ld =>
        m.unique lq iq (at_leaf d.last id (m.meet iq) ld (m.meet lq))⟩
    obtain ⟨i,ir,iq⟩ := Harbor.witness qr
    exact ⟨i,ir,iq,fun _ lr lq ld => (hit ⟨_,lr,lq,ld⟩).elim⟩
  obtain ⟨K,sub,way⟩ := Strand.of_same (fun _ x => m.pair _ (mem_of_mem_erase x))
    (same_erase ring m.pair ir qr ta)
  have ss := sub.trans (erase_subset _ _)
  apply m.approach p d (H:=H) (K:=K)
  refine ⟨s,way,ss,tn,qh,fun _ _ _ l => split _ (ss l) _ _,?_,
    fun _ c => free _ (points_mono J ss c)⟩
  intro l u lk uh ul
  have lr := ss lk
  refine ⟨use l lr u uh ul,?_⟩
  intro ld
  have uw : core u ∈ W :=
    mem_image.mpr ⟨u,mem_inter.mpr ⟨uh,on_support lr ul⟩,rfl⟩
  have uq := m.inject (first _ uw (on_support ld (m.meet ul)))
  subst u
  exact (mem_erase.mp (sub lk)).1 (only l lr ul ld)



end
end Gillibert.Harbor
end

section
/-! An ordinary center with a frozen contact is represented by a one-ended slot. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

/-- Every slot touches one or two centers. -/
structure Net (F : D → B → Prop) : Prop where
  three : ∀ u, (row F u).card = 3
  tips : ∀ i, (Girth.tips F i).card = 1 ∨ (Girth.tips F i).card = 2
  sep : Separate F

structure Board (F : D → B → Prop) (dbl : B → Prop) (A : Finset D)
    (O : D → B → Prop) (t : D) : Prop where
  tip : t ∈ A
  here : ∀ ⦃p i⦄, O p i → F p i
  both : ∀ ⦃p i⦄, F p i → dbl i → O p i
  one : ∀ ⦃i p q⦄, Edge F i p q → ¬dbl i → (O p i ↔ ¬O q i)
  count : ∀ p, (owned O p).card = if p = t then 1 else if p ∈ A then 2 else 0

structure Play (F : D → B → Prop) (dbl : B → Prop) (V : Positions D B) : Prop where
  start : ∃ A O t, V A O t
  board : ∀ ⦃A O t⦄, V A O t → Board F dbl A O t
  pivot : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → ¬O t e →
    V A (assign O e t) u

structure Rules (F : D → B → Prop) (dbl : B → Prop) (V : Positions D B)
    (pin protect : D → Prop) : Prop extends Play F dbl V where
  unique : ∀ ⦃p q⦄, pin p → pin q → p = q
  fixed : ∀ ⦃A O t p⦄, V A O t → pin p → p ∈ A
  direct : ∀ ⦃A O t e u⦄, V A O t → Edge F e t u → O t e → u ∉ A → ¬protect t →
    V (exchange A t u) (assign O e u) u
  via : ∀ ⦃A O t e p⦄, V A O t → Edge F e t p → O t e → ¬dbl e → p ∈ A →
    ¬pin t → ¬protect p → (∃ P, V A P t ∧ ¬P t e) →
    ∃ c, c ≠ e ∧ O p c ∧ (dbl c ∨
      ∃ j, Edge F c p j ∧ j ∉ A ∧ V (exchange A t j) (assign (assign O e p) c j) j)
  uniqueDouble : ∀ ⦃i j⦄, dbl i → dbl j → i = j
  pair : ∀ ⦃i⦄, dbl i → (tips F i).card = 2
  frozen : ∀ ⦃A O t C P u p i⦄, V A O t → V C P u → (tips F i).card = 1 → (O p i ↔ P p i)
  sealedSlot : ∀ ⦃A O t i⦄, V A O t → F t i → (tips F i).card = 1 → O t i

def Restricted (F : D → B → Prop) (dbl : B → Prop) (protect : D → Prop) : Prop :=
  ∀ ⦃i j u p q⦄, Edge F i u p → Edge F j u q →
    ((∃ x, F p x ∧ dbl x) ∨ protect p) → ((∃ x, F q x ∧ dbl x) ∨ protect q) → i = j

def SafeSweep (F : D → B → Prop) (dbl : B → Prop) (V : Positions D B)
    (protect : D → Prop) (A : Finset D) (O : D → B → Prop) (t : D) : Prop :=
  ∃ (R : Finset B) (H : Finset D), Ring F R ∧
    (∀ i ∈ R, (tips F i).card = 2) ∧ (∀ i ∈ R, ¬dbl i) ∧
    t ∈ points F R ∧ t ∉ H ∧
    (∀ i ∈ R, ∀ u v, Edge F i u v → (u ∈ H ↔ v ∉ H)) ∧
    (∀ i ∈ R, ∀ u ∈ H, F u i → O u i) ∧
    (∀ w ∈ points F R, w ∉ H → w ≠ t → w ∉ A) ∧
    (∀ w ∈ points F R, w ∉ H → ¬protect w) ∧
    (∀ i ∈ R, ∃ t p, Edge F i t p ∧ ¬protect p ∧
      ∃ A O P, V A O t ∧ p ∈ A ∧ O t i ∧ V A P t ∧ ¬P t i) ∧
    (∀ w ∈ points F R, w ∈ H → ∃ A O t, V A O t ∧ w ∉ A)

def Flexible : Prop :=
  ∀ (D B : Type) [Fintype D] [Fintype B] (F : D → B → Prop) (dbl : B → Prop)
    (V : Positions D B) (pin protect : D → Prop), Net F →
    Restricted F dbl protect → Rules F dbl V pin protect →
    ∃ A O t, V A O t ∧ SafeSweep F dbl V protect A O t

def FlexibleAtPin : Prop :=
  ∀ (D B : Type) [Fintype D] [Fintype B] (F : D → B → Prop) (dbl : B → Prop)
    (V : Positions D B) (pin : D → Prop) (x : B) (u : D), Net F →
    F u x → dbl x → pin u → Rules F dbl V pin (fun _ => False) →
    ∃ A O t, V A O t ∧ SafeSweep F dbl V (fun _ => False) A O t

end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Reading real slot incidences at deep positions. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}

/-- A core only meets border sites. Each incident edge is labeled by a slot.
All arms reaching the same border site have the same label. -/
structure Pier (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P)
    (J : U → V → Prop) (core : U → P) (port : U → V → P) (wire : U → V → E) : Prop where
  fail : Impasse I C L e r x
  net : Bike.Stub.Net J
  inject : Function.Injective core
  deep : ∀ a, DeepSite I L (core a)
  all : ∀ ⦃p⦄, DeepSite I L p → ∃ a, core a = p
  border : ∀ ⦃a s⦄, J a s → BorderSite I L (port a s)
  link : ∀ ⦃a s⦄, J a s → wire a s ∈ L ∧ Edge I (wire a s) (core a) (port a s)
  label : ∀ ⦃a s c l⦄, J a s → J c l → port a s = port c l → s = l

/-- Two arms meeting at a site with a compulsory terminal contact. -/
def Opposite (J : U → V → Prop) (port : U → V → P) (x : P) (s : V) (a c : U) :=
  Edge J s a c ∧ port a s = port c s ∧ port a s ≠ x

omit [Fintype P] [Fintype U] [Fintype V] in
lemma Opposite.flip (d : Opposite J port x s a c) : Opposite J port x s c a :=
  ⟨d.1.symm,d.2.1.symm,d.2.1 ▸ d.2.2⟩

namespace Pier
variable (n : Pier I C L e r x J core port wire)
include n

lemma sep (u : J a s) (b : U) : core b ≠ port a s :=
  fun eq => (n.border u).2.2 (eq ▸ (n.deep b).2)

lemma root_ne (a : U) : r ≠ core a :=
  fun h => (n.deep a).2.1 (h ▸ n.fail.sock.root)

lemma x_ne (a : U) : core a ≠ x := by
  intro eq
  have z := (n.deep a).2
  rw [eq] at z
  exact z.2 (n.fail.sock.sub n.fail.he) n.fail.cut.symm n.fail.sock.root

lemma away (u : J a s) : wire a s ≠ e := by
  intro eq
  have d := (n.link u).2
  rw [eq] at d
  exact (n.fail.cut.ends n.fail.mesh d.left).elim (n.root_ne _).symm (n.x_ne _)

lemma wires (u : J a s) (v : J c l) (eq : wire a s = wire c l) : a = c ∧ s = l := by
  have b := (n.link u).2
  rw [eq] at b
  rcases other_endpoint n.fail.mesh (n.link v).2 b with ⟨h,k⟩|⟨h,_⟩
  · exact ⟨n.inject h,n.label u v k⟩
  exact (n.sep v _ h).elim

lemma only (v : I (core a) i) : ∃ s, J a s ∧ wire a s = i := by
  have sub : (row J a).image (wire a) ⊆ row I (core a) := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (mem_row ..).mpr (n.link ((mem_row ..).mp hs)).2.left
  have eq : ((row J a).image (wire a)).card = 3 :=
    (card_image_of_injOn (fun _ x _ y eq =>
      (n.wires ((mem_row ..).mp x) ((mem_row ..).mp y) eq).2)).trans (n.net.three a)
  have f := eq_of_subset_of_card_le sub (le_of_eq ((n.fail.mesh.three _).trans eq.symm))
  have b := (mem_row I _ _).mpr v
  rw [← f] at b
  obtain ⟨s,u,h⟩ := mem_image.mp b
  exact ⟨s,(mem_row ..).mp u,h⟩

lemma counts (A : Finset E) (a : U) :
    (Bike.owned (owners J wire A) a).card = degree I A (core a) := by
  have eq : (Bike.owned (owners J wire A) a).image (wire a) = part I A (core a) := by
    ext i
    rw [mem_image,mem_part]
    constructor
    · rintro ⟨s,h,rfl⟩
      obtain ⟨u,v⟩ := (mem_filter.mp h).2
      exact ⟨v,(n.link u).2.left⟩
    rintro ⟨h,i⟩
    obtain ⟨s,u,rfl⟩ := n.only i
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,u,h⟩,rfl⟩
  rw [degree,← eq]
  exact (card_image_of_injOn (fun _ u _ v f =>
    (n.wires (mem_filter.mp u).2.1 (mem_filter.mp v).2.1 f).2)).symm

lemma pair (d : Edge J s a c) : tips J s = {a,c} := by
  have sub : {a,c} ⊆ tips J s := insert_subset ((mem_tips ..).mpr d.left)
    (singleton_subset_iff.mpr ((mem_tips ..).mpr d.right))
  have := n.net.tips s
  exact (eq_of_subset_of_card_le sub (by rw [card_pair d.ne]; omega)).symm

lemma ends (d : Edge J s a c) (u : J q s) : q = a ∨ q = c := by
  have h := (mem_tips ..).mpr u
  rwa [n.pair d,mem_insert,mem_singleton] at h

end Pier



end
end Gillibert.Harbor
end

section
/-! Forced moves across a border with two ordinary neighbors. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

structure Gate (I : P → E → Prop) (L : Finset E) (x y b z : P) (i j : E) : Prop where
  border : BorderSite I L b
  free : b ≠ x
  left : Edge I i y b
  right : Edge I j z b
  il : i ∈ L
  jl : j ∈ L
  ord : y ∉ terminals I L
  ord' : z ∉ terminals I L
  ne : y ≠ z

omit [Fintype E] in
lemma Gate.flip (d : Gate I L x y b z i j) : Gate I L x z b y j i :=
  ⟨d.border,d.free,d.right,d.left,d.jl,d.il,d.ord',d.ord,d.ne.symm⟩

lemma Gate.diff (d : Gate I L x y b z i j) (m : Mesh I) : i ≠ j := by
  intro eq
  subst j
  exact d.ne ((d.right.ends m d.left.left).resolve_right d.left.ne)

omit [Fintype E] in
lemma BorderSite.spoke (h : BorderSite I L b) : ∃ i ∈ L, ∃ t ∈ terminals I L, Edge I i b t :=
  by_contradiction fun no => h.2.2 ⟨h.2.1,fun i t il f ht => no ⟨i,il,t,ht,f⟩⟩

namespace Impasse
variable (n : Impasse I C L e r x)
include n

lemma is_border : BorderSite I L x :=
  ⟨on_support (n.sock.sub n.he) n.cut.right,n.free n.start.1,
    fun d => d.2 (n.sock.sub n.he) n.cut.symm n.sock.root⟩

lemma compulsory (p : Route I L A e r w) (h : BorderSite I L b) (ne : b ≠ x) :
    ∃ i ∈ A, ∃ t ∈ terminals I L, Edge I i b t := by
  obtain ⟨i,il,t,ht,d⟩ := h.spoke
  have ie : i ≠ e := by
    intro eq
    subst i
    exact (n.cut.ends n.mesh d.left).elim (fun br => h.2.1 (br.symm ▸ n.sock.root)) ne
  exact ⟨i,n.forced p il d.right ht ie,t,ht,d⟩

lemma present (p : Route I L A e r w) (h : BorderSite I L b) (ne : b ≠ x) :
    b ∈ points I A := by
  obtain ⟨_,ia,_,_,d⟩ := n.compulsory p h ne
  exact on_support ia d.left

lemma missing (p : Route I L A e r w) (h : y ∈ points I L) (abs : y ∉ points I A) :
    y = x ∨ DeepSite I L y := by
  by_cases yx : y = x
  · exact .inl yx
  have nt : y ∉ terminals I L := fun ht => abs (p.keep ht)
  exact .inr ⟨h,by_contradiction fun q => abs (n.present p ⟨h,nt,q⟩ yx)⟩

lemma blocked (p : Route I L A e r b) (h : BorderSite I L b) (ne : b ≠ x) :
    ∃ i ∈ L, ∃ y, Edge I i b y ∧ y ∉ points I A := by
  by_contra no
  exact h.2.2 (n.deep p (fun i y il d => by_contradiction fun a => no ⟨i,il,y,d,a⟩) ne)

lemma gate_split (p : Route I L A e r w) (d : Gate I L x y b z i j)
    (bw : b ≠ w) : i ∈ A ↔ j ∉ A := by
  obtain ⟨k,ka,t,ht,f⟩ := n.compulsory p d.border d.free
  have ik : i ≠ k := by
    intro eq
    subst k
    exact d.ord (((f.ends n.mesh d.left.left).resolve_left d.left.ne).symm ▸ ht)
  have jk : j ≠ k := by
    intro eq
    subst k
    exact d.ord' (((f.ends n.mesh d.right.left).resolve_left d.right.ne).symm ▸ ht)
  have two := p.path.two (on_support ka f.left)
    (fun br => d.border.2.1 (br.symm ▸ n.sock.root)) bw
  constructor
  · intro ia ja
    have one : degree I (A.erase k) b = 1 := by
      rw [degree_erase ka,if_pos f.left] at two
      omega
    exact d.diff n.mesh (at_leaf one (mem_erase.mpr ⟨jk,ja⟩) d.right.right
      (mem_erase.mpr ⟨ik,ia⟩) d.left.right)
  intro jn
  exact (gap_unique n.mesh two jn d.right.right d.left.right).resolve_left (d.diff n.mesh)

lemma gate_spin (p : Route I L A e r y) (d : Gate I L x y b z i j) (miss : i ∉ A) :
    Route I L ((insert i A).erase j) e r z ∧ points I ((insert i A).erase j) = points I A := by
  obtain ⟨k,ka,t,ht,f⟩ := n.compulsory p d.border d.free
  have ie : i ≠ e := by
    intro eq
    subst i
    exact (n.cut.ends n.mesh d.left.right).elim
      (fun br => d.border.2.1 (br.symm ▸ n.sock.root)) d.free
  obtain ⟨l,la,v,g,p',pts⟩ := n.spin p d.il miss d.left (on_support ka f.left) ie
  have neq : l ≠ k := by
    intro eq
    subst l
    exact n.free p' (((f.ends n.mesh g.right).resolve_left g.ne.symm).symm ▸ ht)
  have ja : j ∈ A := by_contradiction fun jn =>
    miss ((n.gate_split p d d.left.ne.symm).mpr jn)
  have jk : j ≠ k := by
    intro eq
    subst k
    exact d.ord' (((f.ends n.mesh d.right.left).resolve_left d.right.ne).symm ▸ ht)
  have one : degree I (A.erase k) b = 1 := by
    have h := p.path.two (on_support ka f.left)
      (fun br => d.border.2.1 (br.symm ▸ n.sock.root)) d.left.ne.symm
    rw [degree_erase ka,if_pos f.left] at h
    omega
  have eq := at_leaf one (mem_erase.mpr ⟨jk,ja⟩) d.right.right (mem_erase.mpr ⟨neq,la⟩) g.left
  subst l
  have vz := (d.right.ends n.mesh g.right).resolve_right g.ne.symm
  subst v
  exact ⟨p',pts⟩

end Impasse



end
end Gillibert.Harbor
end

section
/-! Regular contacts and the two elementary slot transfers. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}

namespace Pier
variable (n : Pier I C L e r x J core port wire)
include n

lemma update (d : Edge J s a c) (A : Finset E) :
    owners J wire (retie wire A s a c) = Bike.assign (owners J wire A) s a := by
  funext u l
  apply propext
  simp only [owners,Bike.assign,retie,mem_insert,mem_erase]
  by_cases ls : l = s
  · subst l
    rw [if_pos rfl]
    constructor
    · rintro ⟨us,h|h⟩
      · exact (n.wires us d.left h).1
      exact (n.ends d us).resolve_right (fun eq => h.1 (eq ▸ rfl))
    rintro rfl
    exact ⟨d.left,.inl rfl⟩
  rw [if_neg ls]
  constructor
  · rintro ⟨ul,h|h⟩
    · exact (ls (n.wires ul d.left h).2).elim
    exact ⟨ul,h.2⟩
  rintro ⟨ul,h⟩
  exact ⟨ul,.inr ⟨fun eq => ls (n.wires ul d.right eq).2,h⟩⟩

lemma revise (d : Edge J s a c) (A : Finset E) :
    (insert (wire a s) A).erase (wire c s) = retie wire A s a c := by
  have ne : wire c s ≠ wire a s :=
    fun eq => d.ne.symm (n.wires d.right d.left eq).1
  exact erase_insert_of_ne ne.symm



lemma gate (d : Opposite J port x s a c) :
    Gate I L x (core a) (port a s) (core c) (wire a s) (wire c s) :=
  ⟨n.border d.1.left,d.2.2,(n.link d.1.left).2,d.2.1.symm ▸ (n.link d.1.right).2,
   (n.link d.1.left).1,(n.link d.1.right).1,(n.deep a).2.1,(n.deep c).2.1,n.inject.ne d.1.ne⟩

lemma twin (u : J a s) (d : Edge I i (port a s) (core c)) :
    wire c s = i ∧ port a s = port c s ∧ J c s := by
  obtain ⟨l,v,rfl⟩ := n.only d.right
  have eq := ((n.link v).2.ends n.fail.mesh d.left).resolve_left d.ne
  have ls := n.label u v eq
  subst l
  exact ⟨rfl,eq,v⟩

lemma split (p : Route I L A e r (core h)) (d : Opposite J port x s a c) :
    owners J wire A a s ↔ ¬owners J wire A c s := by
  simpa only [owners,d.1.left,d.1.right,true_and] using
    n.fail.gate_split p (n.gate d) (n.sep d.1.left _).symm

lemma safe (p : Route I L A e r (core a))
    (ok : ∀ s, J a s → port a s = x → x ∈ points I A) :
    can_trim I L A (core a) := by
  intro i t _ d
  obtain ⟨s,u,rfl⟩ := n.only d.left
  have tp := ((n.link u).2.ends n.fail.mesh d.right).resolve_left d.ne.symm
  subst t
  by_cases eq : port a s = x
  · exact eq.symm ▸ ok s u eq
  exact n.fail.present p (n.border u) eq

lemma spin (p : Route I L A e r (core a)) (d : Opposite J port x s a c)
    (miss : wire a s ∉ A) :
    Route I L (retie wire A s a c) e r (core c) ∧
    points I (retie wire A s a c) = points I A := by
  rw [← n.revise d.1]
  exact n.fail.gate_spin p (n.gate d) miss

lemma trade (p : Route I L A e r (core a)) (d : Opposite J port x s a c)
    (turn : wire a s ∈ A) (safe : can_trim I L A (core a)) (out : core c ∉ points I A) :
    Route I L (retie wire A s c a) e r (core c) ∧
    points I (retie wire A s c a) = insert (core c) ((points I A).erase (core a)) := by
  obtain ⟨b,pts⟩ := n.fail.shrink p safe turn (n.link d.1.left).2
  rw [d.2.1] at b
  obtain ⟨u,v⟩ := n.link d.1.right
  obtain ⟨h,hs⟩ := n.fail.attach b u v.symm (fun x => out (points_mono I (erase_subset _ _) x))
  rw [pts] at hs
  exact ⟨h,hs⟩

end Pier



end
end Gillibert.Harbor
end

section
/-! Rotating after dropping the free endpoint with irregular slots present. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}

/-- A border where the missing x could prevent a deletion. -/
def Beside (I : P → E → Prop) (L : Finset E) (x b : P) :=
    b = x ∨ ∃ i ∈ L, Edge I i b x

namespace Pier
variable (n : Pier I C L e r x J core port wire)
include n

lemma regain (p : Route I L A e r (port a s)) (as : J a s)
    (act : core a ∈ points I A) (no : ¬Beside I L x (port a s)) :
    ∃ c, Opposite J port x s a c ∧ core c ∉ points I A := by
  have bx : port a s ≠ x := fun h => no (.inl h)
  obtain ⟨i,il,y,q,out⟩ := n.fail.blocked p (n.border as) bx
  have d := (n.fail.missing p (on_support il q.right) out).resolve_left
    (by rintro rfl; exact no (.inr ⟨i,il,q⟩))
  obtain ⟨c,rfl⟩ := n.all d
  obtain ⟨_,eq,u⟩ := n.twin as q
  exact ⟨c,⟨⟨as,u,by rintro rfl; exact out act⟩,eq,bx⟩,out⟩

lemma through (p : Route I L A e r (port a s)) (as : J a s)
    (miss : wire a s ∉ A) (act : core a ∈ points I A)
    (near : ∀ l, J a l → Beside I L x (port a l) → dbl l) :
    ∃ l, l ≠ s ∧ owners J wire A a l ∧
      (dbl l ∨ ∃ d, Opposite J port x l a d ∧ core d ∉ points I A ∧
        Route I L (retie wire (insert (wire a s) A) l d a) e r (core d) ∧
        points I (retie wire (insert (wire a s) A) l d a) = insert (core d) (points I A)) := by
  obtain ⟨u,v⟩ := n.link as
  obtain ⟨i,ia,w,b,pb,pts⟩ := n.fail.spin p u miss v.symm act (n.away as)
  obtain ⟨l,al,rfl⟩ := n.only b.left
  have ls : l ≠ s := by rintro rfl;exact miss ia
  have eq := ((n.link al).2.ends n.fail.mesh b.right).resolve_left b.ne.symm
  subst w
  refine ⟨l,ls,⟨al,ia⟩,?_⟩
  by_cases lo : dbl l
  · exact .inl lo
  right
  obtain ⟨d,f,out⟩ := n.regain pb al (pts ▸ act) (fun h => lo (near l al h))
  rw [f.2.1] at pb
  obtain ⟨jl,j⟩ := n.link f.1.right
  obtain ⟨h,hs⟩ := n.fail.attach pb jl j.symm out
  rw [pts] at out hs
  exact ⟨d,f,out,h,hs⟩

lemma via (p : Route I L A e r (core a)) (ed : Opposite J port x s a c)
    (turn : owners J wire A a s) (act : c ∈ active I core A) (safe : can_trim I L A (core a))
    (near : ∀ l, J c l → Beside I L x (port c l) → dbl l) :
    ∃ l, l ≠ s ∧ owners J wire A c l ∧
      (dbl l ∨ ∃ d, Opposite J port x l c d ∧ d ∉ active I core A ∧
        Route I L (retie wire (retie wire A s c a) l d c) e r (core d) ∧
        points I (retie wire (retie wire A s c a) l d c) =
          insert (core d) ((points I A).erase (core a))) := by
  obtain ⟨b,pts⟩ := n.fail.shrink p safe turn.2 (n.link ed.1.left).2
  rw [ed.2.1] at b
  have miss : wire c s ∉ A.erase (wire a s) := fun h =>
    (n.split p ed).mp turn ⟨ed.1.right,mem_of_mem_erase h⟩
  have ca : core c ∈ points I (A.erase (wire a s)) := by
    rw [pts]
    exact mem_erase.mpr ⟨n.inject.ne ed.1.ne.symm,at_active.mp act⟩
  obtain ⟨l,ls,cl,alt⟩ := n.through b ed.1.right miss ca near
  refine ⟨l,ls,⟨cl.1,mem_of_mem_erase cl.2⟩,?_⟩
  rcases alt with lo|⟨d,f,no,h,hs⟩
  · exact .inl lo
  have da : d ≠ a := by
    rintro rfl
    exact ls (n.net.sep f.1 ed.1.symm)
  rw [pts] at no hs
  exact .inr ⟨d,f,fun u => no (mem_erase.mpr ⟨n.inject.ne da,at_active.mp u⟩),h,hs⟩

end Pier



end
end Gillibert.Harbor
end

section
/-! Choosing a largest permitted core support and fixing all solitary slots. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}
variable {acceptTip : Prop → Prop}

def Admitted (I : P → E → Prop) (L : Finset E) (e : E) (r x : P)
    (core : U → P) (acceptTip : Prop → Prop) (A : Finset E) (a : U) :=
  Route I L A e r (core a) ∧ acceptTip (x ∈ points I A)

def Largest (I : P → E → Prop) (L : Finset E) (e : E) (r x : P)
    (core : U → P) (acceptTip : Prop → Prop) (A : Finset E) (a : U) :=
  Admitted I L e r x core acceptTip A a ∧
  ∀ ⦃B b⦄, Admitted I L e r x core acceptTip B b →
    (active I core B).card ≤ (active I core A).card

def Stable (J : U → V → Prop) (wire : U → V → E) (A B : Finset E) :=
  ∀ ⦃a s⦄, (tips J s).card = 1 → (owners J wire A a s ↔ owners J wire B a s)

def Launch (I : P → E → Prop) (L : Finset E) (e : E) (r x : P) (J : U → V → Prop)
    (core : U → P) (wire : U → V → E) (acceptTip : Prop → Prop) (D A : Finset E) (a : U) :=
  Largest I L e r x core acceptTip A a ∧ Stable J wire A D

def From (I : P → E → Prop) (L : Finset E) (e : E) (r x : P) (J : U → V → Prop)
    (core : U → P) (wire : U → V → E) (acceptTip : Prop → Prop) (D : Finset E) :
    Bike.Positions U V := fun S O a =>
    ∃ A, Launch I L e r x J core wire acceptTip D A a ∧ S = active I core A ∧ O = owners J wire A

omit [Fintype P] [Fintype E] [Fintype V] in
lemma Stable.trans (h : Stable J wire A B) (k : Stable J wire B D) : Stable J wire A D :=
  fun _ _ i => (h i).trans (k i)

omit [Fintype V] in
lemma Launch.move (p : Launch I L e r x J core wire acceptTip D A a)
    (h : Admitted I L e r x core acceptTip B c)
    (k : (active I core A).card ≤ (active I core B).card) (f : Stable J wire B A) :
    Launch I L e r x J core wire acceptTip D B c :=
  ⟨⟨h,fun _ _ g => (p.1.2 g).trans k⟩,f.trans p.2⟩

omit [Fintype V] in
lemma Launch.route (p : Launch I L e r x J core wire acceptTip D A a) :
    Route I L A e r (core a) := p.1.1.1

omit [Fintype P] [Fintype E] [Fintype V] [Fintype U] in
lemma active_exchange (h : a ∈ S) (n : d ∉ S) : (Bike.exchange S a d).card = S.card := by
  rw [Bike.exchange,card_insert_of_notMem (fun y => n (mem_of_mem_erase y)),card_erase_add_one h]

omit [Fintype V] in
lemma choose_launch (J : U → V → Prop) (wire : U → V → E)
    (h : ∃ A a, Admitted I L e r x core acceptTip A a) :
    ∃ D q, Launch I L e r x J core wire acceptTip D D q := by
  let W := (univ : Finset (Finset E)).filter fun A => ∃ a, Admitted I L e r x core acceptTip A a
  obtain ⟨A,a,p⟩ := h
  obtain ⟨D,s,best⟩ := exists_max_image W (fun B => (active I core B).card)
    ⟨A,mem_filter.mpr ⟨mem_univ _,a,p⟩⟩
  obtain ⟨q,v⟩ := (mem_filter.mp s).2
  exact ⟨D,q,⟨v,fun _ c u => best _ (mem_filter.mpr ⟨mem_univ _,c,u⟩)⟩,fun _ _ _ => Iff.rfl⟩

namespace Pier
variable (n : Pier I C L e r x J core port wire)
include n

lemma stable (d : Edge J s a c) (A : Finset E) :
    Stable J wire (retie wire A s a c) A := by
  intro b i st
  have ne : i ≠ s := by
    rintro rfl
    rw [n.pair d,card_pair d.ne] at st
    omega
  rw [n.update d,Bike.assign,if_neg ne]

lemma swap (p : Launch I L e r x J core wire acceptTip D A a)
    (h : Route I L B e r (core d))
    (eq : points I B = insert (core d) ((points I A).erase (core a)))
    (out : d ∉ active I core A) (f : Stable J wire B A) :
    Launch I L e r x J core wire acceptTip D B d := by
  apply p.move _ _ f
  · have xeq : x ∈ points I B ↔ x ∈ points I A := by
      rw [eq,mem_insert,mem_erase]
      simp [(n.x_ne d).symm,(n.x_ne a).symm]
    exact ⟨h,(propext xeq.symm) ▸ p.1.1.2⟩
  rw [exchange_active n.inject eq,active_exchange (at_active.mpr p.route.path.right) out]

end Pier



end
end Gillibert.Harbor
end

section
/-! Local conditions for projection to the board with frozen slots. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}
variable {acceptTip : Prop → Prop}

structure Shift (I : P → E → Prop) (L : Finset E) (e : E) (r x : P) (J : U → V → Prop)
    (core : U → P) (wire : U → V → E) (acceptTip : Prop → Prop) (protect : U → Prop)
    (s : V) (a c : U) : Prop where
  split : ∀ ⦃A h⦄, Admitted I L e r x core acceptTip A h →
    (wire a s ∈ A ↔ wire c s ∉ A)
  stop : ∀ ⦃A⦄, Admitted I L e r x core acceptTip A a → wire a s ∈ A →
    core c ∈ points I A → protect c
  pivot : ∀ ⦃A⦄, Admitted I L e r x core acceptTip A a → wire a s ∉ A →
    ∃ B, Admitted I L e r x core acceptTip B c ∧ active I core B = active I core A ∧
      owners J wire B = Bike.assign (owners J wire A) s a
  direct : ∀ ⦃A⦄, Admitted I L e r x core acceptTip A a → wire a s ∈ A →
    core c ∉ points I A → ¬protect a →
    ∃ B, Admitted I L e r x core acceptTip B c ∧
      active I core B = Bike.exchange (active I core A) a c ∧
      owners J wire B = Bike.assign (owners J wire A) s c

structure Passage (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P)
    (J : U → V → Prop) (core : U → P) (port : U → V → P) (wire : U → V → E)
    (acceptTip : Prop → Prop) (dbl : V → Prop) (pin protect : U → Prop) : Prop where
  pier : Pier I C L e r x J core port wire
  start : ∃ A a, Admitted I L e r x core acceptTip A a
  pinned : ∀ ⦃a c⦄, pin a → pin c → a = c
  fixed : ∀ ⦃A a c⦄, Admitted I L e r x core acceptTip A a → pin c → core c ∈ points I A
  safe : ∀ ⦃A a⦄, Admitted I L e r x core acceptTip A a → (¬pin a ∨ ¬protect a) →
    can_trim I L A (core a)
  nearby : ∀ ⦃a⦄, ¬protect a → ∀ l, J a l → Beside I L x (port a l) → dbl l
  special : ∀ ⦃s l⦄, dbl s → dbl l → s = l
  pair : ∀ ⦃s⦄, dbl s → (tips J s).card = 2
  double : ∀ ⦃A a c s⦄, Admitted I L e r x core acceptTip A a → J c s → dbl s → wire c s ∈ A
  solitary : ∀ ⦃A a s⦄, Largest I L e r x core acceptTip A a → J a s → (tips J s).card = 1 →
    wire a s ∈ A
  shift : ∀ ⦃a c s⦄, Edge J s a c → ¬dbl s → ¬Opposite J port x s a c →
    Shift I L e r x J core wire acceptTip protect s a c

namespace Passage
variable (n : Passage I C L e r x J core port wire acceptTip dbl pin protect)
include n

lemma board (p : Admitted I L e r x core acceptTip A a) :
    Bike.Stub.Board J dbl (active I core A) (owners J wire A) a := by
  refine ⟨at_active.mpr p.1.path.right,fun _ _ h => h.1,
    fun _ _ u h => ⟨u,n.double p u h⟩,?_,?_⟩
  · intro i q v d ne
    by_cases op : Opposite J port x i q v
    · exact n.pier.split p.1 op
    simpa only [owners,d.left,d.right,true_and] using (n.shift d ne op).split p
  intro u
  rw [n.pier.counts]
  by_cases ua : u = a
  · subst u
    rw [if_pos rfl,p.1.path.last]
  rw [if_neg ua]
  by_cases h : u ∈ active I core A
  · rw [if_pos h]
    exact p.1.path.two (at_active.mp h) (n.pier.root_ne u).symm (n.pier.inject.ne ua)
  rw [if_neg h]
  exact absent (fun m => h (at_active.mpr m))

lemma visible (p : Admitted I L e r x core acceptTip A a)
    (d : Edge J s a c) (own : wire a s ∈ A) (act : core c ∈ points I A)
    (no : ¬dbl s) (h : ¬protect c) : Opposite J port x s a c :=
  by_contradiction fun u => h ((n.shift d no u).stop p own act)

end Passage



end
end Gillibert.Harbor
end

section
/-! All board rules follow from the local contact conditions. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}
variable {acceptTip : Prop → Prop}

namespace Passage
variable (n : Passage I C L e r x J core port wire acceptTip dbl pin protect)
include n

lemma stable_of_assign (d : Edge J s a c) {b : U}
    (h : owners J wire B = Bike.assign (owners J wire A) s b) : Stable J wire B A := by
  intro u i si
  have ne : i ≠ s := by
    rintro rfl
    rw [n.pier.pair d,card_pair d.ne] at si
    omega
  rw [h,Bike.assign,if_neg ne]

lemma spin (p : Launch I L e r x J core wire acceptTip D A a)
    (d : Opposite J port x s a c) (miss : wire a s ∉ A) :
    Launch I L e r x J core wire acceptTip D (retie wire A s a c) c ∧
    points I (retie wire A s a c) = points I A := by
  obtain ⟨q,pts⟩ := n.pier.spin p.route d miss
  refine ⟨p.move ⟨q,by rw [pts];exact p.1.1.2⟩ ?_ (n.pier.stable d.1 A),pts⟩
  unfold active
  rw [pts]

lemma trade (p : Launch I L e r x J core wire acceptTip D A a)
    (d : Opposite J port x s a c) (own : wire a s ∈ A)
    (out : core c ∉ points I A) (safe : ¬pin a ∨ ¬protect a) :
    Launch I L e r x J core wire acceptTip D (retie wire A s c a) c ∧
    points I (retie wire A s c a) = insert (core c) ((points I A).erase (core a)) := by
  obtain ⟨q,pts⟩ := n.pier.trade p.route d own (n.safe p.1.1 safe) out
  exact ⟨n.pier.swap p q pts (fun h => out (at_active.mp h)) (n.pier.stable d.1.symm A),pts⟩

lemma play (f : Launch I L e r x J core wire acceptTip D D q) :
    Bike.Stub.Play J dbl (From I L e r x J core wire acceptTip D) := by
  constructor
  · exact ⟨_,_,q,D,f,rfl,rfl⟩
  · rintro _ _ _ ⟨_,p,rfl,rfl⟩
    exact n.board p.1.1
  rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d miss
  have no : wire a s ∉ A := fun u => miss ⟨d.left,u⟩
  by_cases op : Opposite J port x s a c
  · obtain ⟨u,pts⟩ := n.spin p op no
    exact ⟨_,u,by unfold active;rw [pts],(n.pier.update d A).symm⟩
  have sd : ¬dbl s := fun t => no (n.double p.1.1 d.left t)
  obtain ⟨B,h,act,upd⟩ := (n.shift d sd op).pivot p.1.1 no
  exact ⟨B,p.move h (congrArg Finset.card act).ge (n.stable_of_assign d upd),act.symm,upd.symm⟩

lemma rules (f : Launch I L e r x J core wire acceptTip D D q) :
    Bike.Stub.Rules J dbl (From I L e r x J core wire acceptTip D) pin protect := by
  refine ⟨n.play f,n.pinned,?_,?_,?_,n.special,n.pair,?_,?_⟩
  · rintro _ _ _ _ ⟨_,p,rfl,rfl⟩ h
    exact at_active.mpr (n.fixed p.1.1 h)
  · rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d own out ok
    have gap : core c ∉ points I A := fun u => out (at_active.mpr u)
    by_cases op : Opposite J port x s a c
    · obtain ⟨u,pts⟩ := n.trade p op own.2 gap (.inr ok)
      exact ⟨_,u,(exchange_active n.pier.inject pts).symm,(n.pier.update d.symm A).symm⟩
    have sd : ¬dbl s := fun t => gap (on_support (n.double p.1.1 d.right t)
      (n.pier.link d.right).2.left)
    obtain ⟨B,h,act,upd⟩ := (n.shift d sd op).direct p.1.1 own.2 gap ok
    have eq := active_exchange (at_active.mpr p.route.path.right) out
    exact ⟨B,p.move h ((congrArg Finset.card act).trans eq).ge (n.stable_of_assign d upd),act.symm,upd.symm⟩
  · rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d own nd act safe ok _
    have op := n.visible p.1.1 d own.2 (at_active.mp act) nd ok
    obtain ⟨l,ls,cl,alt⟩ := n.pier.via p.route op own act (n.safe p.1.1 (.inl safe)) (n.nearby ok)
    refine ⟨l,ls,cl,?_⟩
    rcases alt with lo|⟨u,ed,out,b,pts⟩
    · exact .inl lo
    have k := n.pier.swap p b pts out
      ((n.pier.stable ed.1.symm _).trans (n.pier.stable d.symm _))
    exact .inr ⟨u,ed.1,out,_,k,(exchange_active n.pier.inject pts).symm,
      ((n.pier.update ed.1.symm _).trans (congrArg (fun M => Bike.assign M l u)
        (n.pier.update d.symm A))).symm⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_,p,rfl,rfl⟩ ⟨_,u,rfl,rfl⟩ h
    exact (p.2 h).trans (u.2 h).symm
  rintro _ _ _ _ ⟨_,p,rfl,rfl⟩ d h
  exact ⟨d,n.solitary p.1 d h⟩

end Passage



end
end Gillibert.Harbor
end

section
/-! No sweep can be realized by a projected route. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

variable {U V : Type} [Fintype U] [Fintype V]
variable {J : U → V → Prop} {R K : Finset V} {H : Finset U}
variable {core : U → P} {wire : U → V → E} {live : Finset E → U → Prop}
variable {a c d h q : U} {s l : V}

variable {S : Finset U} {O : U → V → Prop}
variable {port : U → V → P} {dbl : V → Prop} {pin protect : U → Prop}
variable {acceptTip : Prop → Prop}

namespace Passage
variable (n : Passage I C L e r x J core port wire acceptTip dbl pin protect)
include n

lemma other_direction (t : Opposite J port x s d h) (g : Edge J s a c) :
    Opposite J port x s a c := by
  rcases n.pier.ends t.1 g.left with rfl|rfl
  · have eq := (n.pier.ends t.1 g.right).resolve_left g.ne.symm
    exact eq.symm ▸ t
  have eq := (n.pier.ends t.1 g.right).resolve_right g.ne.symm
  exact eq.symm ▸ t.flip

lemma no_sweep (p : Launch I L e r x J core wire acceptTip D A a)
    (sw : Bike.Stub.SafeSweep J dbl (From I L e r x J core wire acceptTip D)
      protect (active I core A) (owners J wire A) a) : False := by
  obtain ⟨R,H,ring,pair,no,tip,nH,split,use,free,_,showed,vacant⟩ := sw
  have opp (s : V) (sr : s ∈ R) {u v} (d : Edge J s u v) : Opposite J port x s u v := by
    obtain ⟨t,c,g,safe,_,_,_,⟨B,h,rfl,rfl⟩,act,own,_⟩ := showed s sr
    exact n.other_direction (n.visible h.1.1 g own.2 (at_active.mp act) (no s sr) safe) d
  have m : MovesOn I r J R H core wire (Launch I L e r x J core wire acceptTip D) := by
    refine ⟨n.pier.fail.mesh,pair,n.pier.inject,n.pier.root_ne,
      fun _ _ h => (n.pier.link h).2.left,fun _ _ _ _ u v h => (n.pier.wires u v h).2,
      fun _ _ p => p.route.path,?_,?_⟩
    · intro B b c s q sr d own
      have op := opp s sr d
      have miss : wire b s ∉ B := fun h =>
        (n.pier.split q.route op).mp ⟨d.left,h⟩ ⟨d.right,own⟩
      obtain ⟨b,pts⟩ := n.spin q op miss
      exact ⟨_,b,subset_insert _ _,pts⟩
    intro B b c s q bh sr d own out
    obtain ⟨_,_,_,⟨_,v,rfl,rfl⟩,off⟩ := vacant b (on_support sr d.left) bh
    have pin : ¬pin b := fun u => off (at_active.mpr (n.fixed v.1.1 u))
    obtain ⟨b,pts⟩ := n.trade q (opp s sr d) own out (.inl pin)
    exact ⟨_,b,subset_insert _ _,pts.le.trans (insert_subset_insert _ (erase_subset _ _))⟩
  exact m.no_sweep p ring tip nH split (fun _ s _ u g => (use _ s _ u g).2)
    (fun _ c u t w => free _ c u t (at_active.mpr w))

theorem stop (game : Bike.Stub.Flexible)
    (k : Bike.Stub.Restricted J dbl protect) : False := by
  obtain ⟨D,a,h⟩ := choose_launch J wire n.start
  obtain ⟨_,_,_,⟨_,p,rfl,rfl⟩,w⟩ := game U V J dbl _ pin protect n.pier.net k (n.rules h)
  exact n.no_sweep p w

omit n in
theorem stop_at_pin (game : Bike.Stub.FlexibleAtPin)
    (m : Passage I C L e r x J core port wire acceptTip dbl pin (fun _ => False))
    (u : J a s) (h : dbl s) (f : pin a) : False := by
  obtain ⟨D,b,q⟩ := choose_launch J wire m.start
  obtain ⟨_,_,_,⟨_,p,rfl,rfl⟩,w⟩ := game U V J dbl _ pin s a m.pier.net u h f (m.rules q)
  exact m.no_sweep p w

end Passage




end
end Gillibert.Harbor
end

section
/-! Three finite fragments used to close a one-ended slot or add a double slot. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

/-- The used and unused shapes refer to the end of the edge in the
original graph. The isolated fragment contributes only a double slot. -/
inductive Shape where
  | used | unused | isolated
  deriving DecidableEq

namespace Shape

abbrev size : Shape → ℕ
  | used => 7
  | unused => 9
  | isolated => 6

abbrev slots : Shape → ℕ
  | used => 10
  | unused => 13
  | isolated => 9

abbrev Node (k : Shape) := Fin k.size
abbrev Slot (k : Shape) := Fin k.slots

/-- Each ordered pair lists the owner first. -/
def ends : (k : Shape) → k.Slot → k.Node × k.Node
  | used => ![(0,1),(0,4),(1,5),(1,6),(4,2),(4,3),(5,2),(5,3),(6,2),(6,3)]
  | unused => ![(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),
      (1,7),(2,8),(3,7),(4,8),(5,7),(6,8)]
  | isolated => ![(0,3),(0,4),(5,0),(1,3),(4,1),(1,5),(3,2),(4,2),(5,2)]

def alive (k : Shape) (u : k.Node) : Bool :=
  match k with
  | used => u.val != 2 && u.val != 3
  | unused => u.val ≤ 6
  | isolated => u.val != 2

def attached (k : Shape) (a : k.Node) :=
  univ.filter fun i => a = (k.ends i).1 ∨ a = (k.ends i).2

def selected (k : Shape) (a : k.Node) :=
  univ.filter fun i => a = (k.ends i).1 ∨
    (k = isolated ∧ i.val = 0 ∧ a = (k.ends i).2)

def root (k : Shape) : k.Node := ⟨0,by cases k <;> decide⟩

lemma root_live (k : Shape) : k.alive k.root = true := by cases k <;> decide

lemma ne (k : Shape) : ∀ i, (k.ends i).1 ≠ (k.ends i).2 := by cases k <;> decide

set_option maxHeartbeats 600000 in
lemma unique (k : Shape) : ∀ i j,
    ((k.ends i).1 = (k.ends j).1 ∧ (k.ends i).2 = (k.ends j).2) ∨
    ((k.ends i).1 = (k.ends j).2 ∧ (k.ends i).2 = (k.ends j).1) → i = j := by
  cases k <;> decide

lemma degree (k : Shape) : ∀ a, (k.attached a).card +
    (if k ≠ isolated ∧ a.val = 0 then 1 else 0) = 3 := by
  cases k <;> decide

lemma count (k : Shape) : ∀ a, (k.selected a).card +
    (if k = unused ∧ a.val = 0 then 1 else 0) = if k.alive a then 2 else 0 := by
  cases k <;> decide

lemma split : ∀ i : isolated.Slot,
    ((isolated.ends i).1.val < 3 ↔ ¬ (isolated.ends i).2.val < 3) := by decide

end Shape



end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Extending the board by one fixed fragment at every frozen slot. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

/-- The selected initial position fixes the orientation of every stub. -/
structure Scheme (D B : Type) [Fintype D] [Fintype B] where
  F : D → B → Prop
  dbl : B → Prop
  V : Positions D B
  pin : D → Prop
  avoid : D → Prop
  net : Net F
  rules : Rules F dbl V pin avoid
  seed : D → B → Prop
  live : ∃ A t, V A seed t

namespace Scheme
variable (c : Scheme D B)

def used (i : B) : Prop := ∃ p, c.seed p i

def valid : Option B → Prop
  | none => ¬∃ i, c.dbl i
  | some i => (tips c.F i).card = 1

abbrev Key := {o : Option B // c.valid o}

def kind (a : c.Key) : Shape :=
  match a.val with
  | none => .isolated
  | some i => if c.used i then .used else .unused

abbrev Pt := D ⊕ Σ a : c.Key, (c.kind a).Node
abbrev Arc := B ⊕ Σ a : c.Key, (c.kind a).Slot
abbrev old (u : D) : c.Pt := Sum.inl u
abbrev edge (i : B) : c.Arc := Sum.inl i
abbrev node (a : c.Key) (v : (c.kind a).Node) : c.Pt := Sum.inr ⟨a,v⟩
abbrev link (a : c.Key) (j : (c.kind a).Slot) : c.Arc := Sum.inr ⟨a,j⟩
abbrev head (a : c.Key) (j : (c.kind a).Slot) := c.node a ((c.kind a).ends j).1
abbrev tail (a : c.Key) (j : (c.kind a).Slot) := c.node a ((c.kind a).ends j).2

def J (p : c.Pt) : c.Arc → Prop
  | .inl i => match p with
    | .inl u => c.F u i
    | .inr ⟨a,v⟩ => a.val = some i ∧ v.val = 0
  | .inr ⟨a,j⟩ => p = c.head a j ∨ p = c.tail a j

def mark : c.Arc → Prop
  | .inl i => c.dbl i
  | .inr ⟨a,j⟩ => c.kind a = .isolated ∧ j.val = 0

def owners (O : D → B → Prop) (p : c.Pt) : c.Arc → Prop
  | .inl i => match p with
    | .inl u => O u i
    | .inr ⟨a,v⟩ => a.val = some i ∧ v.val = 0 ∧ c.kind a = .unused
  | .inr ⟨a,j⟩ => p = c.head a j ∨
    (c.kind a = .isolated ∧ j.val = 0 ∧ p = c.tail a j)

def active (A : Finset D) : Finset c.Pt :=
  univ.filter fun p => match p with
    | .inl u => u ∈ A
    | .inr ⟨a,v⟩ => (c.kind a).alive v = true

def locked : c.Pt → Prop := Sum.elim c.pin (fun _ => False)
def shield : c.Pt → Prop := Sum.elim c.avoid (fun _ => False)

def legal : Positions c.Pt c.Arc := fun R Y p =>
  ∃ A O t, c.V A O t ∧ R = c.active A ∧ Y = c.owners O ∧ p = c.old t

variable {c} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}

lemma key {o : Option B} (h : a.val = o) : c.valid o := h ▸ a.property

lemma single (h : a.val = some i) : (tips c.F i).card = 1 := key h

lemma isolated : c.kind a = .isolated ↔ a.val = none := by
  cases h : a.val with
  | none => simp [kind,h]
  | some i => simp [kind,h];split <;> simp

lemma unused (h : a.val = some i) : c.kind a = .unused ↔ ¬c.used i := by
  simp [kind,h]

lemma node_inj (a : c.Key) : Function.Injective (c.node a) := by
  intro u v h
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

lemma link_inj (a : c.Key) : Function.Injective (c.link a) := by
  intro i j h
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

lemma key_node {r : (c.kind b).Node} (h : c.node a v = c.node b r) : a = b :=
  (Sigma.mk.inj (Sum.inr.inj h)).1

lemma key_link {r : (c.kind b).Slot} (h : c.link a l = c.link b r) : a = b :=
  (Sigma.mk.inj (Sum.inr.inj h)).1

lemma mark_old : c.mark (c.edge i) ↔ c.dbl i := Iff.rfl

lemma at_old : c.old u ∈ c.active A ↔ u ∈ A := by simp [active,old]

lemma at_node : c.node a v ∈ c.active A ↔ (c.kind a).alive v = true := by simp [active,node]

lemma live_root (z : v.val = 0) : c.node a v ∈ c.active A := by
  have eq : v = (c.kind a).root := Fin.ext z
  rw [at_node,eq,Shape.root_live]

end Scheme

end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Real edges, one-ended contacts and the unique double slot. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

omit [Fintype B] in
lemma singleton_eq (h : (tips F i).card = 1) (u : F p i) (v : F q i) : p = q := by
  obtain ⟨r,y⟩ := card_eq_one.mp h
  have a := (mem_tips F _ _).mpr u
  have b := (mem_tips F _ _).mpr v
  rw [y,mem_singleton] at a b
  exact a.trans b.symm

lemma Net.two (m : Net F) (e : Edge F i p q) : (Girth.tips F i).card = 2 :=
  (m.tips i).resolve_left (fun h => e.ne (singleton_eq h e.left e.right))

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma one_mark (c : Scheme D B) : ∃ X, ∀ i, c.mark i ↔ i = X := by
  by_cases z : ∃ i, c.dbl i
  · obtain ⟨i,d⟩ := z
    refine ⟨c.edge i,?_⟩
    rintro (j|⟨a,y⟩)
    · exact ⟨fun h => congrArg c.edge (c.rules.uniqueDouble h d),fun h => (Sum.inl.inj h).symm ▸ d⟩
    exact iff_of_false (fun h => key (isolated.mp h.1) ⟨i,d⟩) (by simp [edge])
  let a : c.Key := ⟨none,z⟩
  let l : (c.kind a).Slot := ⟨0,by change 0 < 9;decide⟩
  refine ⟨c.link a l,?_⟩
  rintro (j|⟨b,y⟩)
  · exact iff_of_false (fun h => z ⟨j,h⟩) (by simp [link])
  constructor
  · intro h
    have eq : b = a := Subtype.ext (isolated.mp h.1)
    subst b
    exact congrArg (c.link a) (Fin.ext h.2)
  intro h
  have eq : b = a := key_link h
  subst b
  exact ⟨rfl,congrArg Fin.val (link_inj a h)⟩

lemma used_iff (h : c.V A O t) (k : (tips c.F i).card = 1) (l : c.F p i) :
    c.used i ↔ O p i := by
  obtain ⟨L,u,b⟩ := c.live
  rw [← c.rules.frozen b h k]
  constructor
  · rintro ⟨q,y⟩
    exact singleton_eq k ((c.rules.board b).here y) l ▸ y
  exact fun v => ⟨p,v⟩

lemma real_slot (h : c.J (c.old u) X) : ∃ i, X = c.edge i ∧ c.F u i := by
  rcases X with i|⟨a,y⟩
  · exact ⟨i,rfl,h⟩
  simp [J,old,head,tail,node] at h

lemma real_end (h : (tips c.F i).card = 2) (k : c.J r (c.edge i)) :
    ∃ p, r = c.old p ∧ c.F p i := by
  rcases r with p|⟨a,y⟩
  · exact ⟨p,rfl,k⟩
  have := single (c:=c) (a:=a) (i:=i) k.1
  omega

lemma lift_edge (c : Scheme D B) (e : Edge c.F i u p) :
    Edge c.J (c.edge i) (c.old u) (c.old p) := ⟨e.left,e.right,Sum.inl_injective.ne e.ne⟩

lemma project (h : (tips c.F i).card = 2) (k : Edge c.J (c.edge i) (c.old t) r) :
    ∃ p, r = c.old p ∧ Edge c.F i t p := by
  obtain ⟨p,v,y⟩ := real_end h k.right
  subst r
  exact ⟨p,rfl,k.left,y,fun eq => k.ne (congrArg c.old eq)⟩

lemma key_real (h : c.J (c.node a v) (c.edge i)) : a.val = some i ∧ v.val = 0 := h

lemma internal {j' : (c.kind b).Slot} (h : c.J (c.node a v) (c.link b j')) : a = b := by
  rcases h with y|y
  · exact key_node y
  exact key_node y

lemma inside {i : (c.kind a).Slot} :
    c.J (c.node a v) (c.link a i) ↔
      v = ((c.kind a).ends i).1 ∨ v = ((c.kind a).ends i).2 :=
  or_congr (node_inj a).eq_iff (node_inj a).eq_iff

lemma inside_owner {i : (c.kind a).Slot} :
    c.owners O (c.node a v) (c.link a i) ↔
      v = ((c.kind a).ends i).1 ∨
      (c.kind a = .isolated ∧ i.val = 0 ∧ v = ((c.kind a).ends i).2) :=
  or_congr (node_inj a).eq_iff (and_congr_right fun _ =>
    and_congr_right fun _ => (node_inj a).eq_iff)

lemma within (c : Scheme D B) (O : D → B → Prop) {r : c.Pt} {f : c.Arc}
    (h : c.owners O r f) (valid : ∀ ⦃u i⦄, O u i → c.F u i) :
    c.J r f := by
  rcases f with i|⟨a,j⟩
  · rcases r with u|⟨b,z⟩
    · exact valid h
    exact ⟨h.1,h.2.1⟩
  exact h.imp id (fun e => e.2.2)


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Valency and ownership counts at all lifted centers. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma old_count {L : Finset c.Arc} {R : Finset B}
    (inside : ∀ i, c.edge i ∈ L ↔ i ∈ R)
    (out : ∀ a j, c.link a j ∉ L) : L.card = R.card := by
  have eq : L = R.image c.edge := by
    ext x
    rcases x with i|⟨a,j⟩
    · exact (inside i).trans (by simp [edge])
    exact iff_of_false (out a j) (by simp [edge])
  rw [eq,card_image_of_injective _ Sum.inl_injective]

lemma old_three (c : Scheme D B) (u : D) : (row c.J (c.old u)).card = 3 := by
  refine Eq.trans (old_count (R:=row c.F u) ?_ ?_) (c.net.three u)
  · intro i
    rw [mem_row,mem_row]
    rfl
  intro a j
  simp [J,old,link,head,tail,node]

lemma old_owned (c : Scheme D B) (O : D → B → Prop) (u : D) :
    (owned (c.owners O) (c.old u)).card = (owned O u).card := by
  apply old_count
  · intro i
    rw [mem_owned,mem_owned]
    rfl
  intro a j
  simp [owners,old,link,head,tail,node]

lemma count_node (a : c.Key) (S : Finset (c.kind a).Slot) (L : Finset c.Arc) (G : Prop) [Decidable G]
    (old : ∀ i, c.edge i ∈ L ↔ a.val = some i ∧ G)
    (unique : ∀ b j, c.link b j ∈ L → a = b)
    (local' : ∀ j, c.link a j ∈ L ↔ j ∈ S) :
    L.card = S.card + if c.kind a ≠ .isolated ∧ G then 1 else 0 := by
  let R := univ.filter fun i => c.edge i ∈ L
  have memR (i : B) : i ∈ R ↔ a.val = some i ∧ G := by simp [R,old]
  have eq : L = S.image (c.link a) ∪ R.image c.edge := by
    ext i
    rw [mem_union]
    rcases i with i|⟨b,j⟩
    · simp [R,edge,link]
    constructor
    · intro h
      have := unique b j h
      subst b
      exact .inl (mem_image_of_mem _ ((local' j).mp h))
    rintro (l|l)
    · obtain ⟨k,y,t⟩ := mem_image.mp l
      rw [← t]
      exact (local' k).mpr y
    simp [edge] at l
  have dis : Disjoint (S.image (c.link a)) (R.image c.edge) := by
    refine disjoint_left.mpr fun i hi k => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [edge,link] at k
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ (link_inj a),
    card_image_of_injective _ Sum.inl_injective]
  congr 1
  simp only [ne_eq,isolated]
  cases y : a.val with
  | none =>
    have : R = ∅ := by ext i; simp [memR,y]
    simp [this]
  | some i =>
    by_cases g : G
    · have : R = {i} := by ext j; simp [memR,y,g,eq_comm]
      simp [this,g]
    have : R = ∅ := by ext j; simp [memR,g]
    simp [this,g]

lemma node_three (a : c.Key) (v : (c.kind a).Node) : (row c.J (c.node a v)).card = 3 := by
  refine Eq.trans (count_node a ((c.kind a).attached v) _ (v.val = 0) ?_ ?_ ?_)
    ((c.kind a).degree v)
  · intro i
    rw [mem_row]
    rfl
  · exact fun _ _ h => internal ((mem_row _ _ _).mp h)
  intro j
  rw [mem_row,inside]
  simp [Shape.attached]

lemma node_owned (a : c.Key) (v : (c.kind a).Node) (h : c.V A O t) :
    (owned (c.owners O) (c.node a v)).card = if (c.kind a).alive v then 2 else 0 := by
  refine Eq.trans (count_node a ((c.kind a).selected v) _ (v.val = 0 ∧ c.kind a = .unused)
    ?_ ?_ ?_) ?_
  · intro i
    rw [mem_owned]
    rfl
  · exact fun _ _ e => internal (within c O (mem_owned.mp e) (c.rules.board h).here)
  · intro j
    rw [mem_owned,inside_owner]
    simp [Shape.selected]
  have eq : (c.kind a ≠ .isolated ∧ v.val = 0 ∧ c.kind a = .unused) ↔
      (c.kind a = .unused ∧ v.val = 0) :=
    ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨by simp [h.1],h.2,h.1⟩⟩
  rw [if_congr eq rfl rfl,(c.kind a).count v]


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! The completed incidence is simple and trivalent. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma head_ne (a : c.Key) (j : (c.kind a).Slot) : c.head a j ≠ c.tail a j :=
  (node_inj a).ne ((c.kind a).ne j)

lemma ends (a : c.Key) (j : (c.kind a).Slot) : Edge c.J (c.link a j) (c.head a j) (c.tail a j) :=
  ⟨.inl rfl,.inr rfl,head_ne a j⟩

lemma old_tips (h : (tips c.F i).card = 2) :
    tips c.J (c.edge i) = (tips c.F i).image c.old := by
  ext p
  rw [mem_tips,mem_image]
  constructor
  · intro l
    obtain ⟨u,e,k⟩ := real_end h l
    exact ⟨u,(mem_tips c.F _ _).mpr k,e.symm⟩
  rintro ⟨u,y,rfl⟩
  exact (mem_tips c.F _ _).mp y

lemma bridge_tips (a : c.Key) (h : a.val = some i) (hp : c.F p i) :
    tips c.J (c.edge i) = {c.old p,c.node a (c.kind a).root} := by
  ext z
  rw [mem_tips,mem_insert,mem_singleton]
  constructor
  · intro k
    rcases z with q|⟨b,v⟩
    · exact .inl (congrArg c.old (singleton_eq (single h) k hp))
    right
    obtain ⟨l,y⟩ := key_real k
    have eq : b = a := Subtype.ext (l.trans h.symm)
    subst b
    exact congrArg (c.node a) (Fin.ext y)
  rintro (rfl|rfl)
  · exact hp
  exact ⟨h,rfl⟩

lemma mesh (c : Scheme D B) : Mesh c.J := by
  constructor
  · change ∀ i, (tips c.J i).card = 2
    rintro (i|⟨a,j⟩)
    · rcases c.net.tips i with k|k
      · obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (tips c.F i).card)
        let a : c.Key := ⟨some i,k⟩
        have q := bridge_tips a rfl ((mem_tips c.F _ _).mp hp)
        rw [q,card_pair (by simp [old,node])]
      rw [old_tips k,card_image_of_injective _ Sum.inl_injective,k]
    have eq : tips c.J (c.link a j) = {c.head a j,c.tail a j} := by
      ext z
      rw [mem_tips,mem_insert,mem_singleton]
      rfl
    rw [eq,card_pair (head_ne a j)]
  rintro (u|⟨a,v⟩)
  · exact c.old_three u
  exact node_three a v

lemma again (g : Edge c.J X r s) (f : Edge c.J Y r s) {z : c.Pt} (h : c.J z X) :
    c.J z Y := by
  rcases g.ends c.mesh h with rfl|rfl
  · exact f.left
  exact f.right

lemma same_real (g : Edge c.J (c.edge i) r s) (f : Edge c.J Y r s) : c.edge i = Y := by
  have pos : 0 < (tips c.F i).card := by rcases c.net.tips i with h|h <;> omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  have pX : c.J (c.old p) (c.edge i) := (mem_tips c.F _ _).mp hp
  obtain ⟨j,rfl,_⟩ := real_slot (again g f pX)
  rcases c.net.tips i with k|k
  · let a : c.Key := ⟨some i,k⟩
    have y : c.J (c.node a (c.kind a).root) (c.edge i) := ⟨rfl,rfl⟩
    exact congrArg c.edge (Option.some.inj (key_real (again g f y)).1)
  obtain ⟨u,rfl,_⟩ := real_end k g.left
  obtain ⟨v,rfl,_⟩ := real_end k g.right
  have ne : u ≠ v := fun q => g.ne (congrArg c.old q)
  exact congrArg c.edge (c.net.sep (show Edge c.F i u v from ⟨g.left,g.right,ne⟩)
    ⟨f.left,f.right,ne⟩)

lemma same_inside {k : (c.kind b).Slot} (g : Edge c.J (c.link a l) r s)
    (f : Edge c.J (c.link b k) r s) : c.link a l = c.link b k := by
  have h := again g f (ends a l).left
  have w := again g f (ends a l).right
  have eq := internal h
  subst b
  apply congrArg (c.link a)
  apply (c.kind a).unique
  rcases inside.mp h with y|y <;> rcases inside.mp w with z|z
  · exact False.elim ((c.kind a).ne l (y.trans z.symm))
  · exact .inl ⟨y,z⟩
  · exact .inr ⟨y,z⟩
  exact False.elim ((c.kind a).ne l (y.trans z.symm))

lemma separate (c : Scheme D B) : Separate c.J := by
  rintro (i|⟨a,l⟩) Y r s g f
  · exact same_real g f
  rcases Y with j|⟨b,k⟩
  · exact (same_real f g).symm
  exact same_inside g f



end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Transporting a board across the completion of its frozen contacts. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma both_mark (y : c.V A O t) (h : c.J r X) (d : c.mark X) : c.owners O r X := by
  rcases X with i|⟨a,j⟩
  · obtain ⟨p,rfl,e⟩ := real_end (c.rules.pair d) h
    exact (c.rules.board y).both e d
  exact h.imp id (fun e => ⟨d.1,d.2,e⟩)

lemma dual {p q : c.Pt} (g : Edge c.J X r s) (f : Edge c.J X p q) (L : c.Pt → Prop)
    (h : L p ↔ ¬L q) : L r ↔ ¬L s := by
  rcases f.ends c.mesh g.left with eq|eq
  · subst r
    rw [(f.ends c.mesh g.right).resolve_left g.ne.symm]
    exact h
  subst r
  rw [(f.ends c.mesh g.right).resolve_right g.ne.symm,h,not_not]

lemma one_bridge (y : c.V A O t) (h : (tips c.F i).card = 1)
    (g : Edge c.J (c.edge i) r s) : c.owners O r (c.edge i) ↔ ¬c.owners O s (c.edge i) := by
  let a : c.Key := ⟨some i,h⟩
  obtain ⟨u,hu⟩ := card_pos.mp (h.symm ▸ zero_lt_one)
  have f := (mem_tips c.F u i).mp hu
  have v : Edge c.J (c.edge i) (c.old u) (c.node a (c.kind a).root) :=
    ⟨f,⟨rfl,rfl⟩,by simp [old,node]⟩
  apply dual g v (fun p => c.owners O p (c.edge i))
  change O u i ↔ ¬(a.val = some i ∧ (c.kind a).root.val = 0 ∧ c.kind a = .unused)
  rw [unused (show a.val = some i from rfl),← used_iff y h f]
  simp [a,Shape.root]

lemma one_marked (y : c.V A O t) (g : Edge c.J X r s) (n : ¬c.mark X) :
    c.owners O r X ↔ ¬c.owners O s X := by
  rcases X with i|⟨a,j⟩
  · rcases c.net.tips i with h|h
    · exact one_bridge y h g
    obtain ⟨u,rfl,d⟩ := real_end h g.left
    obtain ⟨v,rfl,b⟩ := real_end h g.right
    have ne : u ≠ v := fun q => g.ne (congrArg c.old q)
    exact (c.rules.board y).one (show Edge c.F i u v from ⟨d,b,ne⟩) n
  apply dual g (ends a j) (fun p => c.owners O p (c.link a j))
  refine iff_of_true (.inl rfl) ?_
  rintro (eq|⟨k,v,_⟩)
  · exact head_ne a j eq.symm
  exact n ⟨k,v⟩

lemma board (m : ∀ i, c.mark i ↔ i = X) (h : c.V A O t) :
    Bike.Board c.J X (c.active A) (c.owners O) (c.old t) := by
  refine ⟨at_old.mpr (c.rules.board h).tip,?_,?_,?_,?_⟩
  · intro p i q
    exact within c O q (c.rules.board h).here
  · intro p q
    exact both_mark h q ((m X).mpr rfl)
  · intro i p q d n
    exact one_marked h d (fun u => n ((m i).mp u))
  rintro (u|⟨a,z⟩)
  · rw [old_owned,(c.rules.board h).count]
    simp [active,old]
  rw [node_owned a z h]
  simp [active,old]


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! The exchanges of the completed game all take place in the original graph. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma active_inj (c : Scheme D B) : Function.Injective c.active := by
  intro R S h
  ext p
  rw [← at_old (c:=c),h,at_old]

lemma active_exchange (c : Scheme D B) (A : Finset D) (t u : D) :
    c.active (exchange A t u) = exchange (c.active A) (c.old t) (c.old u) := by
  ext p
  cases p <;> simp [active,exchange,old]

lemma owners_assign (h : (tips c.F i).card = 2) (O : D → B → Prop) (u : D) :
    c.owners (assign O i u) = assign (c.owners O) (c.edge i) (c.old u) := by
  funext p e
  rcases e with j|⟨a,y⟩
  · rcases p with v|⟨b,z⟩
    · simp [owners,assign,edge,old]
    by_cases q : j = i
    · subst j
      have n : b.val ≠ some i := fun k => by have := single k; omega
      simp [assign,owners,edge,old,n]
    simp [assign,owners,edge,q]
  simp [owners,assign,edge]

lemma pivot (b : c.V A O t) (g : Edge c.J Y (c.old t) r) (out : ¬c.owners O (c.old t) Y) :
    c.legal (c.active A) (assign (c.owners O) Y (c.old t)) r := by
  obtain ⟨i,rfl,h⟩ := real_slot g.left
  have two := (c.net.tips i).resolve_left (fun q => out (c.rules.sealedSlot b h q))
  obtain ⟨p,rfl,f⟩ := project two g
  exact ⟨_,_,_,c.rules.pivot b f out,rfl,(owners_assign two O t).symm,rfl⟩

lemma direct (b : c.V A O t) (g : Edge c.J Y (c.old t) r) (o : c.owners O (c.old t) Y)
    (n : r ∉ c.active A) (k : ¬c.shield (c.old t)) :
    c.legal (exchange (c.active A) (c.old t) r) (assign (c.owners O) Y r) r := by
  obtain ⟨i,rfl,h⟩ := real_slot g.left
  rcases r with u|⟨a,z⟩
  · have f : Edge c.F i t u := ⟨h,g.right,fun eq => g.ne (congrArg c.old eq)⟩
    have d := c.rules.direct b f o (fun p => n (at_old.mpr p)) k
    exact ⟨_,_,_,d,(c.active_exchange A t u).symm,
      (owners_assign (c.net.two f) O u).symm,rfl⟩
  exact (n (live_root (key_real g.right).2)).elim

lemma unfreeze (b : c.V A O t) (h : O t i)
    (y : ∃ Z, c.legal (c.active A) Z (c.old t) ∧ ¬Z (c.old t) (c.edge i)) :
    (tips c.F i).card = 2 ∧ ∃ P, c.V A P t ∧ ¬P t i := by
  obtain ⟨_,⟨R,P,u,v,e,rfl,f⟩,ng⟩ := y
  have := c.active_inj e
  have := Sum.inl.inj f
  subst R u
  exact ⟨(c.net.tips i).resolve_left (fun k => ng ((c.rules.frozen b v k).mp h)),P,v,ng⟩

lemma via (m : ∀ i, c.mark i ↔ i = X) (b : c.V A O t)
    (g : Edge c.J Y (c.old t) r) (o : c.owners O (c.old t) Y) (ne : Y ≠ X)
    (hr : r ∈ c.active A) (k : ¬c.locked (c.old t)) (l : ¬c.shield r)
    (y : ∃ Z, c.legal (c.active A) Z (c.old t) ∧ ¬Z (c.old t) Y) :
    ∃ j, j ≠ Y ∧ c.owners O r j ∧ (j = X ∨
      ∃ s, Edge c.J j r s ∧ s ∉ c.active A ∧
        c.legal (exchange (c.active A) (c.old t) s)
          (assign (assign (c.owners O) Y r) j s) s) := by
  obtain ⟨i,rfl,h⟩ := real_slot g.left
  obtain ⟨two,alt⟩ := unfreeze b o y
  obtain ⟨p,rfl,f⟩ := project two g
  have ni : ¬c.dbl i := fun d => ne ((m _).mp d)
  obtain ⟨j,nj,oj,v⟩ := c.rules.via b f o ni (at_old.mp hr) k l alt
  refine ⟨c.edge j,Sum.inl_injective.ne nj,oj,?_⟩
  rcases v with d|⟨q,a,n,u⟩
  · exact .inl ((m _).mp d)
  refine .inr ⟨_,c.lift_edge a,fun y => n (at_old.mp y),_,_,_,u,(c.active_exchange _ _ _).symm,?_,rfl⟩
  rw [← owners_assign two,← owners_assign (c.net.two a)]

lemma motions (m : ∀ i, c.mark i ↔ i = X) :
    Bike.Rules c.J X c.legal c.locked c.shield := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · obtain ⟨A,O,t,b⟩ := c.rules.start
    exact ⟨_,_,_,_,_,_,b,rfl,rfl,rfl⟩
  · rintro _ _ _ ⟨_,_,_,h,rfl,rfl,rfl⟩
    exact board m h
  · rintro _ _ _ _ _ ⟨_,_,_,h,rfl,rfl,rfl⟩
    exact pivot h
  · rintro (p|p) (q|q) a b
    · exact congrArg c.old (c.rules.unique a b)
    · exact False.elim b
    · exact False.elim a
    exact False.elim a
  · rintro _ _ _ (u|u) ⟨_,_,_,h,rfl,rfl,rfl⟩ p
    · exact at_old.mpr (c.rules.fixed h p)
    exact False.elim p
  · rintro _ _ _ _ _ ⟨_,_,_,h,rfl,rfl,rfl⟩
    exact direct h
  rintro _ _ _ _ _ ⟨_,_,_,h,rfl,rfl,rfl⟩
  exact via m h


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Blocked neighbors in the completed graph. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

lemma extra_block (m : ∀ i, c.mark i ↔ i = X)
    (h : c.J (c.node a v) X ∨ c.shield (c.node a v)) : c.kind a = .isolated := by
  have y := h.resolve_right (fun k => k)
  have z := (m X).mpr rfl
  rcases X with i|⟨b,j⟩
  · have := single (key_real y).1
    have := c.rules.pair (i:=i) z
    omega
  have eq := internal y
  subst b
  exact z.1

lemma old_block (m : ∀ i, c.mark i ↔ i = X) (g : Edge c.J Y (c.old u) r)
    (h : c.J r X ∨ c.shield r) :
    ∃ i p, Y = c.edge i ∧ Edge c.F i u p ∧ ((∃ e, c.F p e ∧ c.dbl e) ∨ c.avoid p) := by
  obtain ⟨i,rfl,y⟩ := real_slot g.left
  rcases r with p|⟨a,z⟩
  · refine ⟨i,p,rfl,⟨y,g.right,fun eq => g.ne (congrArg c.old eq)⟩,?_⟩
    rcases h with k|k
    · obtain ⟨e,rfl,l⟩ := real_slot k
      exact .inl ⟨e,l,(m _).mpr rfl⟩
    exact .inr k
  have eq := isolated.mp (extra_block m h)
  have := (key_real g.right).1
  rw [eq] at this
  contradiction

lemma blocked_link (m : ∀ i, c.mark i ↔ i = X)
    (g : Edge c.J Y (c.node a v) r) (h : c.J r X ∨ c.shield r) (n : c.kind a ≠ .isolated) :
    ∃ i, Y = c.edge i ∧ a.val = some i := by
  rcases Y with i|⟨b,j⟩
  · exact ⟨_,rfl,(key_real g.left).1⟩
  have eq := internal g.left
  subst b
  rcases g.right with k|k
  · subst r
    exact (n (extra_block m h)).elim
  subst r
  exact (n (extra_block m h)).elim

lemma pair_link (g : Edge c.J Y (c.node a v) r) (h : c.kind a = .isolated) :
    ∃ p : (c.kind a).Node, r = c.node a p ∧ (v.val < 3 ↔ ¬p.val < 3) := by
  rcases Y with i|⟨b,j⟩
  · have z := (key_real g.left).1
    rw [isolated.mp h] at z
    contradiction
  have eq := internal g.left
  subst b
  have y : ∀ i : (c.kind a).Slot,
      (((c.kind a).ends i).1.val < 3 ↔ ¬ ((c.kind a).ends i).2.val < 3) := by
    rw [h]
    exact Shape.split
  rcases inside.mp g.left with k|k
  · subst v
    exact ⟨_,((ends a j).ends c.mesh g.right).resolve_left g.ne.symm,y j⟩
  subst v
  exact ⟨_,((ends a j).ends c.mesh g.right).resolve_right g.ne.symm,by
    have := y j;tauto⟩

lemma restricted (m : ∀ i, c.mark i ↔ i = X) (z : Restricted c.F c.dbl c.avoid) :
    Bike.Restricted c.J X c.shield := by
  rintro i j (u|⟨a,v⟩) p q g f hp hq
  · obtain ⟨k,w,rfl,d,b⟩ := old_block m g hp
    obtain ⟨l,y,rfl,e,n⟩ := old_block m f hq
    exact congrArg c.edge (z d e b n)
  by_cases a0 : c.kind a = .isolated
  · obtain ⟨r,rfl,dr⟩ := pair_link g a0
    obtain ⟨s,rfl,ds⟩ := pair_link f a0
    by_cases rs : r = s
    · subst s
      exact c.separate g f
    have b : Edge c.J X (c.node a r) (c.node a s) :=
      ⟨hp.resolve_right (fun k => k),hq.resolve_right (fun k => k),(node_inj a).ne rs⟩
    obtain ⟨w,e,ds'⟩ := pair_link b a0
    have := node_inj a e
    subst w
    tauto
  obtain ⟨k,rfl,y⟩ := blocked_link m g hp a0
  obtain ⟨l,rfl,w⟩ := blocked_link m f hq a0
  exact congrArg c.edge (Option.some.inj (y.symm.trans w))


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Pulling an exposed alternating circuit back to the original graph. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

namespace Scheme
variable {c : Scheme D B} {a b : c.Key} {v w : (c.kind a).Node} {l j : (c.kind a).Slot}
variable {r s : c.Pt} {X Y : c.Arc}

variable {R : Finset c.Arc}

def pull (c : Scheme D B) (R : Finset c.Arc) :=
  univ.filter fun i => c.edge i ∈ R

lemma mem_pull : i ∈ c.pull R ↔ c.edge i ∈ R := by simp [pull]

lemma old_degree (c : Scheme D B) (R : Finset c.Arc) (u : D) :
    degree c.J R (c.old u) = degree c.F (c.pull R) u := by
  apply old_count
  · intro j
    rw [mem_part,mem_part,mem_pull]
    rfl
  intro a j h
  obtain ⟨i,e,_⟩ := real_slot (mem_part.mp h).2
  contradiction

lemma old_points : u ∈ points c.F (c.pull R) ↔ c.old u ∈ points c.J R := by
  rw [positive,positive,old_degree]

lemma pull_ring (h : Ring c.J R) (ok : ∀ i ∈ R, ∃ e, i = c.edge e ∧ (tips c.F e).card = 2) :
    Ring c.F (c.pull R) := by
  refine ⟨?_,fun u => by rw [← old_degree];exact h.flat (c.old u)⟩
  intro y f u hu v hv
  let g : c.Pt → Bit := Sum.elim y (fun _ => 0)
  have k : ConstantOn c.J R g := by
    intro i hi p q ip iq
    obtain ⟨e,rfl,n⟩ := ok i hi
    obtain ⟨r,rfl,pr⟩ := real_end n ip
    obtain ⟨s,rfl,qs⟩ := real_end n iq
    exact f e (mem_pull.mpr hi) r s pr qs
  exact h.link g k _ (old_points.mp hu) _ (old_points.mp hv)

lemma mobile (g : Edge c.J X r s) (h : ¬c.shield s)
    (b : ∃ A O P, c.legal A O r ∧ s ∈ A ∧ O r X ∧ c.legal A P r ∧ ¬P r X) :
    ∃ i, X = c.edge i ∧ (tips c.F i).card = 2 ∧
      ∃ t p, Edge c.F i t p ∧ ¬c.avoid p ∧
        ∃ A O P, c.V A O t ∧ p ∈ A ∧ O t i ∧ c.V A P t ∧ ¬P t i := by
  obtain ⟨_,_,P,⟨A,O,t,y,rfl,rfl,rfl⟩,sA,k,vp,n⟩ := b
  obtain ⟨i,rfl,_⟩ := real_slot g.left
  obtain ⟨two,Q,q,z⟩ := unfreeze y k ⟨P,vp,n⟩
  obtain ⟨p,rfl,d⟩ := project two g
  exact ⟨i,rfl,two,t,p,d,h,A,O,Q,y,at_old.mp sA,k,q,z⟩

lemma lower_sweep (m : ∀ i, c.mark i ↔ i = X)
    (h : Bike.SafeSweep c.J X c.legal c.shield (c.active A) (c.owners O) (c.old t)) :
    SafeSweep c.F c.dbl c.V c.avoid A O t := by
  obtain ⟨R,H,cycle,no,seen,free,side,own,drop,ok,change,miss⟩ := h
  have move (i : c.Arc) (hi : i ∈ R) :
      ∃ j, i = c.edge j ∧ (tips c.F j).card = 2 ∧
        ∃ t p, Edge c.F j t p ∧ ¬c.avoid p ∧
          ∃ A O P, c.V A O t ∧ p ∈ A ∧ O t j ∧ c.V A P t ∧ ¬P t j := by
    obtain ⟨t,p,g,h,b⟩ := change _ hi
    exact mobile g h b
  have good (i : B) (hi : i ∈ c.pull R) : (tips c.F i).card = 2 ∧
      ∃ t p, Edge c.F i t p ∧ ¬c.avoid p ∧
        ∃ A O P, c.V A O t ∧ p ∈ A ∧ O t i ∧ c.V A P t ∧ ¬P t i := by
    obtain ⟨j,e,h⟩ := move _ (mem_pull.mp hi)
    exact Sum.inl.inj e ▸ h
  let S := univ.filter fun u => c.old u ∈ H
  have mem (u : D) : u ∈ S ↔ c.old u ∈ H := by simp [S]
  have ring : Ring c.F (c.pull R) := by
    apply pull_ring cycle
    intro i hi
    obtain ⟨j,e,z,_⟩ := move i hi
    exact ⟨j,e,z⟩
  refine ⟨_,S,ring,fun i hi => (good i hi).1,?_,old_points.mpr seen,
    fun k => free ((mem _).mp k),?_,?_,?_,?_,fun i hi => (good i hi).2,?_⟩
  · intro i hi h
    exact no ((m (c.edge i)).mp h ▸ mem_pull.mp hi)
  · intro i hi u v g
    rw [mem,mem]
    exact side _ (mem_pull.mp hi) _ _ (c.lift_edge g)
  · intro i hi u hu n
    exact own _ (mem_pull.mp hi) _ ((mem _).mp hu) n
  · intro u hu y n w
    exact drop _ (old_points.mp hu) (fun d => y ((mem _).mpr d))
      (Sum.inl_injective.ne n) (at_old.mpr w)
  · intro u hu y
    exact ok _ (old_points.mp hu) (fun d => y ((mem _).mpr d))
  intro u hu y
  obtain ⟨_,_,_,⟨A,O,t,b,rfl,rfl,rfl⟩,n⟩ := miss _ (old_points.mp hu) ((mem _).mp y)
  exact ⟨A,O,t,b,fun k => n (at_old.mpr k)⟩


end Scheme
end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! The tip game with arbitrary fixed one-ended slots and an optional double slot. -/
namespace Gillibert.Line.Signal.Bike.Stub
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {D B : Type} [Fintype D] [Fintype B]
variable {F O P Q : D → B → Prop} {A T U W : Finset D} {x e f i j k : B}
variable {u v w p q r s t z : D}
variable {V : Positions D B} {pin protect : D → Prop} {dbl : B → Prop}

theorem Scheme.solve (c : Scheme D B)
    (h : Restricted c.F c.dbl c.avoid ∨
      ((∃ i p, c.F p i ∧ c.dbl i ∧ c.pin p) ∧ ∀ p, ¬c.avoid p)) :
    ∃ A O t, c.V A O t ∧ SafeSweep c.F c.dbl c.V c.avoid A O t := by
  obtain ⟨X,m⟩ := c.one_mark
  have z : Bike.Allowed c.J X c.locked c.shield := by
    rcases h with l|⟨⟨i,p,y,d,k⟩,free⟩
    · exact .inl (c.restricted m l)
    have q : c.J (c.old p) (c.edge i) := y
    rw [(m (c.edge i)).mp d] at q
    refine .inr ⟨⟨_,q,k⟩,?_⟩
    rintro (v|v)
    · exact free v
    exact id
  obtain ⟨_,_,_,⟨A,O,t,b,rfl,rfl,rfl⟩,s⟩ :=
    Bike.flexible_of_allowed c.mesh c.separate z (c.motions m)
  exact ⟨A,O,t,b,Scheme.lower_sweep m s⟩

theorem flexible : Flexible := by
  intro D B d b F dbl V pin protect m r a
  obtain ⟨A,O,t,start⟩ := a.start
  let c : Scheme D B := ⟨F,dbl,V,pin,protect,m,a,O,A,t,start⟩
  exact c.solve (.inl r)

theorem flexible_at_pin (m : Net F) (hx : F u x) (d : dbl x) (q : pin u)
    (a : Rules F dbl V pin (fun _ => False)) :
    ∃ A O t, V A O t ∧ SafeSweep F dbl V (fun _ => False) A O t := by
  obtain ⟨A,O,t,start⟩ := a.start
  let c : Scheme D B := ⟨F,dbl,V,pin,(fun _ => False),m,a,O,A,t,start⟩
  exact c.solve (.inr ⟨⟨x,u,hx,d,q⟩,fun _ => id⟩)

theorem pinned : FlexibleAtPin := by
  intro D B d b F dbl V pin x u
  exact flexible_at_pin




end
end Gillibert.Line.Signal.Bike.Stub
end

section
/-! Labeling ordinary contacts of independent deep positions. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}

/-- No two deep positions are adjacent. -/
def Separated (I : P → E → Prop) (L : Finset E) :=
  ∀ ⦃y⦄, DeepSite I L y → ∀ ⦃i b⦄, i ∈ L → Edge I i y b → BorderSite I L b

structure Stand (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop
    extends Impasse I C L e r x where
  apart : Separated I L

/-- An actual deep-to-border arm. -/
structure Arm (I : P → E → Prop) (L : Finset E) (d : Hub I L) (i : E) (b : P) : Prop where
  mem : i ∈ L
  edge : Edge I i d.val b

/-- A special slot combines all arms whose border lies in T. -/
def key (x : P) (T : Finset P) (b : P) : P := if b ∈ T then x else b

def Labeled (I : P → E → Prop) (L : Finset E) (x : P) (T : Finset P)
    (d : Hub I L) (s : P) := ∃ i b, Arm I L d i b ∧ key x T b = s

abbrev Mooring (I : P → E → Prop) (L : Finset E) (x : P) (T : Finset P) :=
    {s : P // ∃ d, Labeled I L x T d s}

abbrev labels (I : P → E → Prop) (L : Finset E) (x : P) (T : Finset P)
    (d : Hub I L) (s : Mooring I L x T) := Labeled I L x T d s.val

def lineOf (I : P → E → Prop) (L : Finset E) (x : P) (T : Finset P)
    (d : Hub I L) (s : Mooring I L x T) : E :=
  if h : labels I L x T d s then Classical.choose h else Classical.choose (Harbor.witness d.property.1)

def endOf (I : P → E → Prop) (L : Finset E) (x : P) (T : Finset P)
    (d : Hub I L) (s : Mooring I L x T) : P :=
  if h : labels I L x T d s then Classical.choose (Classical.choose_spec h) else x

variable {s l : Mooring I L x T}

omit [Fintype E] in
lemma label_of (h : labels I L x T d s) :
    Arm I L d (lineOf I L x T d s) (endOf I L x T d s) ∧
      key x T (endOf I L x T d s) = s.val := by
  rw [lineOf,endOf,dif_pos h,dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

omit [Fintype P] [Fintype E] in
lemma unmarked (k : key x T b = p) (h : p ≠ x) : b ∉ T ∧ b = p := by
  by_cases y : b ∈ T
  · exact False.elim (h (k.symm.trans (if_pos y)))
  exact ⟨y,(if_neg y).symm.trans k⟩

omit [Fintype P] [Fintype E] in
lemma tagged (m : x ∈ T) (k : key x T b = x) : b ∈ T := by
  by_contra n
  exact n (((if_neg n).symm.trans k).symm ▸ m)

omit [Fintype E] in
lemma label_tag (m : x ∈ T) (u : labels I L x T d s) (sx : s.val = x) :
    endOf I L x T d s ∈ T :=
  tagged m ((label_of u).2.trans sx)

omit [Fintype E] in
lemma label_free (m : x ∈ T) (sx : s.val ≠ x) (h : Edge (labels I L x T) s d u) :
    Opposite (labels I L x T) (endOf I L x T) x s d u := by
  obtain ⟨n,d1⟩ := unmarked (label_of h.left).2 sx
  obtain ⟨_,u1⟩ := unmarked (label_of h.right).2 sx
  exact ⟨h,d1.trans u1.symm,fun eq => n (eq.symm ▸ m)⟩

structure Marking (I : P → E → Prop) (C L : Finset E) (e : E)
    (r x : P) (T : Finset P) : Prop extends Stand I C L e r x where
  root : x ∈ T
  at_most_one : ∀ ⦃d i b j y⦄, Arm I L d i b → Arm I L d j y → b ∈ T → y ∈ T → i = j
  at_most_two : ∀ ⦃d i b u j y⦄, Arm I L d i b → Arm I L u j y →
    b ∈ T → y ∈ T → d ≠ u → ∀ ⦃v k z⦄, Arm I L v k z → z ∈ T → v = d ∨ v = u
  short : ∀ ⦃d i b u j y⦄, Arm I L d i b → Arm I L u j y →
    b ∈ T → y ∈ T → d ≠ u → Track I 5 d.val u.val j ∨ Track I 5 u.val d.val i



end
end Gillibert.Harbor
end

section
/-! A rotation that exposes the neighbor of the original cut can be followed by
two steps through the original chord. Girth isolates these steps from prior omissions. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b u v : P} {i j k f g : E}

def Near (I : P → E → Prop) (f : E) (x p : P) :=
  ∃ i, Track I 3 p x i ∧ i ≠ f

omit [Fintype E] in
lemma Track.more {n l : ℕ} (a : Track I n x y e) (h : n ≤ l := by decide) :
    Track I l x y e := by
  obtain ⟨A,s,u,q,k⟩ := a
  exact ⟨A,s,u,q,k.trans h⟩

namespace Ridge
variable (h : Ridge I C L e r x f b g v)
include h

lemma through (d : p = x ∨ Near I f x p) : Track I 5 p v g := by
  have gf : g ≠ f := fun eq => h.fc (eq ▸ h.gc)
  rcases d with rfl|⟨j,s,n⟩
  · exact ((begin_track h.mesh h.spoke).extend h.mesh h.girth h.side gf).more
  exact (s.extend h.mesh h.girth h.spoke n.symm).extend h.mesh h.girth h.side gf

lemma reject (a : Opening I C L A e r z f g) (q : Route I L B e r x)
    (sf : can_trim I L B x) (use : f ∈ B)
    (out : ∀ p ∈ points I C, p ∉ points I B → Near I f x p)
    (add : ∀ i ∈ B, i ∉ A → ∀ p, I p i → Near I f x p) : False := by
  have fresh (i : E) (u : i ∈ B) (d : I v i) : i ∈ A := by
    by_contra n
    exact (h.through (.inr (add i u n _ d))).ne rfl
  have vx : x ≠ v := (h.through (p:=x) (.inl rfl)).ne
  have vb : v ∈ points I B := by
    by_contra n
    exact (h.through (.inr (out _ (on_support h.gc h.side.right) n))).ne rfl
  obtain ⟨d,k⟩ := h.shrink q sf use h.spoke
  have act : v ∈ points I (B.erase f) := by
    rw [k]
    exact mem_erase.mpr ⟨vx.symm,vb⟩
  have ge : g ≠ e := by
    intro eq
    subst g
    rcases h.cut.ends h.mesh h.side.right with eq|eq
    · exact h.dv.1 (eq ▸ h.sock.root)
    exact vx eq.symm
  have miss : g ∉ B := fun u => a.missed (fresh _ u h.side.right)
  obtain ⟨j,hj,w,dw,P,kP⟩ := h.spin d (h.sock.sub h.gc)
    (fun u => miss (mem_of_mem_erase u)) h.side act ge
  rw [k] at kP
  have wa := fresh _ (mem_of_mem_erase hj) dw.left
  have wx := (mem_erase.mp (kP ▸ P.path.right : w ∈ (points I B).erase x)).1
  apply a.clean wa dw h.dv
  refine h.deep P ?_ wx
  intro i p il u
  rw [kP]
  by_contra n
  have t : Track I 5 p v g := by
    apply h.through
    by_cases px : p = x
    · exact .inl px
    exact .inr (out _ (h.pure (on_support il u.right)) (fun k => n (mem_erase.mpr ⟨px,k⟩)))
  have pj : ¬ I p j := by
    intro l
    exact n (k ▸ on_support hj l)
  have jg : j ≠ g := fun eq => miss (eq ▸ mem_of_mem_erase hj)
  exact (t.extend h.mesh h.girth dw jg).far h.mesh h.girth pj u (by decide) rfl

end Ridge



end
end Gillibert.Harbor
end

section
/-! Local uniqueness and short paths between pairs of slots. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}

lemma Gate.other_edge (h : Gate I L x y b z i j) (m : Mesh I) (q : Edge I k b w)
    (ord : w ∉ terminals I L) : k = i ∨ k = j := by
  obtain ⟨f,_,t,ht,u⟩ := h.border.spoke
  have fi : f ≠ i := by
    rintro rfl
    exact h.ord (((u.ends m h.left.left).resolve_left h.left.ne).symm ▸ ht)
  have fj : f ≠ j := by
    rintro rfl
    exact h.ord' (((u.ends m h.right.left).resolve_left h.right.ne).symm ▸ ht)
  have fk : f ≠ k := by
    rintro rfl
    exact ord (((u.ends m q.right).resolve_left q.ne.symm).symm ▸ ht)
  have sub : {f,i,j} ⊆ row I b :=
    insert_subset ((mem_row ..).mpr u.left)
      (insert_subset ((mem_row ..).mpr h.left.right)
        (singleton_subset_iff.mpr ((mem_row ..).mpr h.right.right)))
  have eq : row I b = {f,i,j} :=
    (eq_of_subset_of_card_le sub (by rw [show (row I b).card = 3 from m.three _,
      card_insert_of_notMem (by simp [fi,fj]),card_pair (h.diff m)])).symm
  have p := (mem_row ..).mpr q.left
  rw [eq,mem_insert,mem_insert,mem_singleton] at p
  exact p.resolve_left fk.symm

lemma Arm.ne (h : Arm I L d i b) (m : Mesh I)
    (g : Arm I L u j b) (n : d ≠ u) : i ≠ j := by
  rintro rfl
  exact n (Subtype.ext ((g.edge.ends m h.edge.left).resolve_right h.edge.ne))

lemma Arm.same (h : Arm I L d i b) (m : Mesh I)
    (g : Arm I L u i b) : d = u :=
  Subtype.ext ((g.edge.ends m h.edge.left).resolve_right h.edge.ne)

lemma Arm.port (h : Arm I L d i b) (m : Mesh I) (g : Arm I L d i y) : b = y :=
  (g.edge.ends m h.edge.right).resolve_left h.edge.ne.symm

namespace Stand
variable (n : Stand I C L e r x)
include n

lemma border_of (h : Arm I L d i b) : BorderSite I L b :=
  n.apart d.property h.mem h.edge

lemma only (h : Arm I L d i b) (g : Arm I L u j b)
    (ne : d ≠ u) (f : Arm I L v' k b) : v' = d ∨ v' = u := by
  have gate : Gate I L d.val d.val b u.val i j :=
    ⟨n.border_of h,h.edge.ne.symm,h.edge,g.edge,h.mem,g.mem,
      d.property.2.1,u.property.2.1,Subtype.val_injective.ne ne⟩
  rcases gate.other_edge n.mesh f.edge.symm v'.property.2.1 with rfl|rfl
  · exact .inl (f.same n.mesh h)
  exact .inr (f.same n.mesh g)

lemma via_border (h : Arm I L d i b) (g : Arm I L u j b)
    (ne : d ≠ u) : Track I 2 d.val u.val j :=
  (begin_track n.mesh h.edge).extend n.mesh n.girth g.edge.symm (h.ne n.mesh g ne).symm

lemma unique_border (path : Track I 5 d.val u.val i) (h : Arm I L d j b)
    (g : Arm I L u k b) : k = i := by
  by_contra no
  have q := path.extend n.mesh n.girth g.edge no
  exact (q.extend n.mesh n.girth h.edge.symm
    (h.ne n.mesh g (fun eq => path.ne (congrArg Subtype.val eq)))).ne rfl

end Stand



end
end Gillibert.Harbor
end

section
/-! The projected slots form a trivalent network, allowing one-ended labels. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}

namespace Marking
variable (n : Marking I C L e r x T)
include n

lemma arms (h : Arm I L d i b) (g : Arm I L d j y)
    (k : key x T b = key x T y) : i = j := by
  by_cases z : key x T y = x
  · exact n.at_most_one h g (tagged n.root (k.trans z)) (tagged n.root z)
  have by' := (unmarked k z).2.trans (unmarked rfl z).2.symm
  subst y
  exact n.sep h.edge g.edge

lemma from_arm (h : Arm I L d i b) (k : key x T b = s.val) :
    labels I L x T d s ∧ lineOf I L x T d s = i ∧ endOf I L x T d s = b := by
  have lab : labels I L x T d s := ⟨i,b,h,k⟩
  obtain ⟨v,q⟩ := label_of lab
  have eq := n.arms v h (q.trans k.symm)
  exact ⟨lab,eq,Arm.port (eq ▸ v) n.mesh h⟩

lemma distinct (h : labels I L x T d s) (g : labels I L x T d l)
    (eq : lineOf I L x T d s = lineOf I L x T d l) : s = l := by
  obtain ⟨a,u⟩ := label_of h
  obtain ⟨b,v⟩ := label_of g
  have same := Arm.port (eq ▸ a) n.mesh b
  exact Subtype.ext (u.symm.trans (same ▸ v))

lemma three (d : Hub I L) : (row (labels I L x T) d).card = 3 := by
  let f := lineOf I L x T d
  have good (w : Mooring I L x T) (h : w ∈ row (labels I L x T) d) :
      f w ∈ row I d.val :=
    (mem_row ..).mpr ((label_of ((mem_row ..).mp h)).1.edge.left)
  refine Eq.trans (card_bij (fun w _ => f w) good ?_ ?_)
    (show (row I d.val).card = 3 from n.mesh.three _)
  · intro l a s b z
    exact n.distinct ((mem_row ..).mp a) ((mem_row ..).mp b) z
  intro i hi
  obtain ⟨b,q⟩ := other n.mesh ((mem_row ..).mp hi)
  have ia : i ∈ L := full_edge n.mesh (n.sock.full n.mesh d.property.1 d.property.2.1) q.left
  have arm : Arm I L d i b := ⟨ia,q⟩
  let s : Mooring I L x T := ⟨key x T b,d,i,b,arm,rfl⟩
  obtain ⟨u,v,_⟩ := n.from_arm (s:=s) arm rfl
  exact ⟨s,(mem_row ..).mpr u,v⟩

lemma two (h : Edge (labels I L x T) s d u) (g : labels I L x T v' s) :
    v' = d ∨ v' = u := by
  obtain ⟨a,z⟩ := label_of h.left
  obtain ⟨b,w⟩ := label_of h.right
  obtain ⟨c,o⟩ := label_of g
  by_cases sx : s.val = x
  · exact n.at_most_two a b (tagged n.root (z.trans sx)) (tagged n.root (w.trans sx))
      h.ne c (tagged n.root (o.trans sx))
  rw [(unmarked z sx).2] at a
  rw [(unmarked w sx).2] at b
  rw [(unmarked o sx).2] at c
  exact n.only a b h.ne c

lemma size (s : Mooring I L x T) :
    (tips (labels I L x T) s).card = 1 ∨ (tips (labels I L x T) s).card = 2 := by
  obtain ⟨d,h⟩ := s.property
  have dm : d ∈ tips (labels I L x T) s := (mem_tips ..).mpr h
  by_cases g : ∃ u ∈ tips (labels I L x T) s, d ≠ u
  · obtain ⟨u,a,b⟩ := g
    have eq : tips (labels I L x T) s = {d,u} := by
      apply Subset.antisymm
      · intro w hw
        rw [mem_insert,mem_singleton]
        exact n.two ⟨h,(mem_tips ..).mp a,b⟩ ((mem_tips ..).mp hw)
      exact insert_subset dm (singleton_subset_iff.mpr a)
    exact .inr (eq ▸ card_pair b)
  left
  exact card_eq_one.mpr ⟨d,Subset.antisymm (fun a h => mem_singleton.mpr
    (by_contradiction fun e => g ⟨a,h,Ne.symm e⟩)) (singleton_subset_iff.mpr dm)⟩

end Marking



end
end Gillibert.Harbor
end

section
/-! No parallel labels arise, including the longer slot at the opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}

namespace Marking
variable (n : Marking I C L e r x T)
include n

lemma short_pair (h : Edge (labels I L x T) s d u) :
    Track I 5 d.val u.val (lineOf I L x T u s) ∨
    Track I 5 u.val d.val (lineOf I L x T d s) := by
  obtain ⟨a,z⟩ := label_of h.left
  obtain ⟨b,w⟩ := label_of h.right
  by_cases sx : s.val = x
  · exact n.short a b (tagged n.root (z.trans sx)) (tagged n.root (w.trans sx)) h.ne
  rw [(unmarked z sx).2] at a
  rw [(unmarked w sx).2] at b
  exact .inl ((n.via_border a b h.ne).more (by decide))

lemma normal_unique (h : Edge (labels I L x T) s d u)
    (g : Edge (labels I L x T) l d u) (ne : l.val ≠ x) : l = s := by
  obtain ⟨a,z⟩ := label_of g.left
  obtain ⟨b,w⟩ := label_of g.right
  rw [(unmarked z ne).2] at a
  rw [(unmarked w ne).2] at b
  rcases n.short_pair h with short|short
  · exact n.distinct g.right h.right (n.unique_border short a b)
  exact n.distinct g.left h.left (n.unique_border short b a)

lemma separate : Separate (labels I L x T) := by
  intro i j d u h g
  by_cases z : i.val = x
  · by_cases w : j.val = x
    · exact Subtype.ext (z.trans w.symm)
    exact (n.normal_unique h g w).symm
  exact n.normal_unique g h z

lemma pier : Pier I C L e r x (labels I L x T) Subtype.val
    (endOf I L x T) (lineOf I L x T) := by
  refine ⟨n.toImpasse,⟨n.three,n.size,n.separate⟩,Subtype.val_injective,fun a => a.property,
    fun a h => ⟨⟨a,h⟩,rfl⟩,fun _ _ h => n.border_of (label_of h).1,
    fun _ _ h => ⟨(label_of h).1.mem,(label_of h).1.edge⟩,?_⟩
  intro a s c l ha hc eq
  exact Subtype.ext ((label_of ha).2.symm.trans (eq ▸ (label_of hc).2))

end Marking



end
end Gillibert.Harbor
end

section
/-! A solitary unselected arm can only point toward the opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}

abbrev hubs (I : P → E → Prop) (L : Finset E) := @Subtype.val P (DeepSite I L)

def CloseTo (I : P → E → Prop) (L : Finset E) (x b : P) :=
    Beside I L x b ∨ ∃ i ∈ L, ∃ y, Edge I i b y ∧
      BorderSite I L y ∧ ∃ j ∈ L, Edge I j y x

namespace Stand
variable (n : Stand I C L e r x)
include n

lemma x_ne (d : Hub I L) : d.val ≠ x :=
  fun eq => n.is_border.2.2 (eq ▸ d.property.2)

lemma start_active (ok : acceptTip True) :
    ∃ A d, Admitted I L e r x (hubs I L) acceptTip A d := by
  obtain ⟨A,z,h,nz,safe⟩ := ready n.mesh n.sep n.sock n.he n.cut n.is_border.2.1
  have p : Route I L A e r z :=
    ⟨h.path,h.sub,n.sock.on_ring.trans h.active,h.hits n.mesh n.sock,h.open_end⟩
  have k : DeepSite I L z :=
    ⟨points_mono I h.sub h.path.right,n.deep p safe nz⟩
  have xa := h.active (on_support n.he n.cut.right)
  exact ⟨A,⟨z,k⟩,p,by rw [eq_true xa]; exact ok⟩

lemma peak (a : Largest I L e r x (hubs I L) acceptTip A d)
    (b : Route I L B e r t) (eq : active I (hubs I L) A = active I (hubs I L) B)
    (ok : acceptTip (x ∈ points I B)) (il : i ∈ L) (y : Edge I i t w) (out : w ∉ points I B) :
    w = x := by
  by_contra wx
  let c : Hub I L := ⟨w,(n.missing b (on_support il y.right) out).resolve_left wx⟩
  obtain ⟨b',pts⟩ := n.attach b il y out
  have ax : (x ∈ points I (insert i B)) = (x ∈ points I B) := by
    rw [pts]; simp [Ne.symm wx]
  have small := a.2 (show Admitted I L e r x (hubs I L) acceptTip (insert i B) c from ⟨b',ax.symm ▸ ok⟩)
  rw [eq] at small
  have sub : active I (hubs I L) B ⊆ active I (hubs I L) (insert i B) := by
    intro q h
    rw [at_active,pts]
    exact mem_insert_of_mem (at_active.mp h)
  have old := eq_of_subset_of_card_le sub small
  have inC : c ∈ active I (hubs I L) (insert i B) :=
    at_active.mpr (pts ▸ mem_insert_self _ _)
  exact out (at_active.mp (old.symm ▸ inC))

lemma quiet (a : Largest I L e r x (hubs I L) acceptTip A d)
    (b : Route I L B e r t) (eq : active I (hubs I L) A = active I (hubs I L) B)
    (ok : acceptTip (x ∈ points I B)) (q : BorderSite I L t) (tx : t ≠ x) :
    (∃ i ∈ L, Edge I i t x) ∧ x ∉ points I B := by
  obtain ⟨i,il,w,y,out⟩ := n.blocked b q tx
  have h := n.peak a b eq ok il y out
  subst w
  exact ⟨⟨i,il,y⟩,out⟩

lemma arm_ne (a : Arm I L d i b) : i ≠ e := by
  intro eq
  subst i
  exact (n.cut.ends n.mesh a.edge.left).elim
    (fun dr => d.property.2.1 (dr.symm ▸ n.sock.root)) (n.x_ne d)

end Stand



end
end Gillibert.Harbor
end

section
/-! A solitary arm used for an outward move must run into x. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}

def Response (I : P → E → Prop) (L A : Finset E) (e : E) (r x : P) (d : Hub I L) (i : E) (b : P) :=
    b = x ∨ ∃ j y B, Gate I L x d.val b y i j ∧ Route I L B e r y ∧
      points I B = points I A ∧ (y = x ∨
        (BorderSite I L y ∧ ∃ k ∈ L, Edge I k y x ∧ x ∉ points I B))

lemma Response.close (h : Response I L A e r x d i b) : CloseTo I L x b := by
  rcases h with h|⟨j,y,B,g,_,_,eq|⟨bo,k,kl,q,_⟩⟩
  · exact .inl (.inl h)
  · subst y
    exact .inl (.inr ⟨j,g.jl,g.right.symm⟩)
  exact .inr ⟨j,g.jl,y,g.right.symm,bo,k,kl,q⟩

namespace Marking
variable (n : Marking I C L e r x T)
include n

lemma response (a : Largest I L e r x (hubs I L) acceptTip A d)
    (u : labels I L x T d s) (one : (tips (labels I L x T) s).card = 1)
    (miss : lineOf I L x T d s ∉ A) :
    Response I L A e r x d (lineOf I L x T d s) (endOf I L x T d s) := by
  have arm := (label_of u).1
  have bo := n.border_of arm
  have p := a.1.1
  change Route I L A e r d.val at p
  by_cases bx : endOf I L x T d s = x
  · exact .inl bx
  right
  obtain ⟨j,ja,y,g,b,pts⟩ := n.spin p arm.mem miss arm.edge (n.present p bo bx) (n.arm_ne arm)
  have dy : d.val ≠ y := by
    intro eq
    subst y
    exact miss (n.sep g.symm arm.edge ▸ ja)
  have gate : Gate I L x d.val (endOf I L x T d s) y (lineOf I L x T d s) j :=
    ⟨bo,bx,arm.edge,g.symm,arm.mem,p.sub ja,d.property.2.1,n.free b,dy⟩
  refine ⟨j,y,_,gate,b,pts,?_⟩
  by_cases yx : y = x
  · exact .inl yx
  have v := on_support gate.jl g.right
  have bd : BorderSite I L y := by
    refine ⟨v,n.free b,?_⟩
    intro h
    let c : Hub I L := ⟨y,v,h⟩
    obtain ⟨_,_,w⟩ := n.pier.twin u (c:=c) g
    have e : Edge (labels I L x T) s d c := ⟨u,w,fun eq => dy (congrArg Subtype.val eq)⟩
    have b : 1 < (tips (labels I L x T) s).card := one_lt_card.mpr
      ⟨d,(mem_tips ..).mpr u,c,(mem_tips ..).mpr w,e.ne⟩
    omega
  obtain ⟨⟨k,kl,q⟩,out⟩ := n.quiet a b (by unfold active;rw [pts])
    (by rw [pts];exact a.1.2) bd yx
  exact .inr ⟨bd,k,kl,q,out⟩

end Marking



end
end Gillibert.Harbor
end

section
/-! A chain of border sites ending at its first core. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

inductive Axis (I : P → E → Prop) (L : Finset E) :
    P → E → Hub I L → E → P → ℕ → Prop where
  | immediate {d : Hub I L} {i b} : Arm I L d i b → Axis I L b i d i b 1
  | further {d : Hub I L} {k b n x i y j} : i ∈ L → Edge I i x y → BorderSite I L y →
      i ≠ j → Axis I L y j d k b n → Axis I L x i d k b (n+1)

namespace Axis
variable (a : Axis I L x i d k b n)
include a

omit [Fintype E] in
lemma positive : 0 < n := by cases a <;> omega

omit [Fintype E] in
lemma arm : Arm I L d k b := by
  induction a with
  | immediate h => exact h
  | further _ _ _ _ _ ih => exact ih

omit [Fintype E] in
lemma first : i ∈ L ∧ ∃ y, Edge I i x y ∧ y ∉ terminals I L := by
  cases a with
  | immediate h => exact ⟨h.mem,_,h.edge.symm,d.property.2.1⟩
  | further il g by' => exact ⟨il,_,g,by'.2.1⟩

lemma through (mesh : Mesh I) (girth : AtLeast I 8) (path : Track I m z x f)
    (diff : i ≠ f) (small : m+n ≤ 7) : Track I (m+n) z d.val k := by
  induction a generalizing m f with
  | immediate h => exact path.extend mesh girth h.edge.symm diff (by omega)
  | further _ ed _ nq _ ih =>
    have u := ih (path.extend mesh girth ed diff (by omega)) nq.symm (by omega)
    simpa only [Nat.add_assoc,Nat.add_comm 1] using u

lemma path (mesh : Mesh I) (girth : AtLeast I 8) (small : n ≤ 7) : Track I n d.val x i := by
  induction a with
  | immediate h => exact begin_track mesh h.edge
  | further _ ed _ neq _ ih => exact (ih (by omega)).extend mesh girth ed.symm neq (by omega)

lemma unique (mesh : Mesh I) (sep : Separate I) (ord : x ∉ terminals I L) (h : Axis I L x i u j y m) :
    d = u ∧ k = j ∧ b = y ∧ n = m := by
  induction a generalizing u j y m with
  | @immediate d i x g =>
    cases h with
    | immediate z => exact ⟨g.same mesh z,rfl,rfl,rfl⟩
    | further _ z q =>
      have eq := (z.ends mesh g.edge.left).resolve_left g.edge.ne
      exact False.elim (q.2.2 (eq ▸ d.property.2))
  | @further d k b n x i v o il ed bo neq tail ih =>
    cases h with
    | immediate g =>
      have eq := (ed.ends mesh g.edge.left).resolve_left g.edge.ne
      exact False.elim (bo.2.2 (eq ▸ u.property.2))
    | @further _ _ _ _ _ _ w t _ ew _ nt rest =>
      have eq := (ed.ends mesh ew.right).resolve_left ew.ne.symm
      subst w
      obtain ⟨ol,p,pv,op⟩ := tail.first
      obtain ⟨_,q,qv,oq⟩ := rest.first
      have xp : x ≠ p := by
        intro eq
        subst p
        exact neq (sep ed pv.symm)
      have gate : Gate I L x x v p i o := ⟨bo,ed.ne.symm,ed,pv.symm,il,ol,ord,op,xp⟩
      have eqto := (gate.other_edge mesh qv oq).resolve_left nt.symm
      subst t
      obtain ⟨e,f,g,h⟩ := ih bo.2.1 rest
      exact ⟨e,f,g,congrArg (· + 1) h⟩

end Axis



end
end Gillibert.Harbor
end

section
/-! The two possible directions away from the missing contact at x. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

omit [Fintype E] in
lemma Axis.one (a : Axis I L x i d k b 1) : i = k ∧ b = x := by
  cases a with
  | immediate _ => exact ⟨rfl,rfl⟩
  | further _ _ _ _ h => have := h.positive;omega

omit [Fintype E] in
lemma Axis.beside (a : Axis I L x i d k b n) (p : n ≤ 2) : Beside I L x b := by
  cases a with
  | immediate _ => exact .inl rfl
  | @further _ _ _ n _ _ _ _ il f _ _ t =>
    have := t.positive
    have eq : n = 1 := by omega
    subst n
    exact .inr ⟨_,il,t.one.2.symm ▸ f.symm⟩

omit [Fintype E] in
lemma Axis.close (a : Axis I L x i d k b n) (p : n ≤ 3) : CloseTo I L x b := by
  cases a with
  | immediate _ => exact .inl (.inl rfl)
  | @further _ _ _ n _ _ v _ il f bo _ t =>
    rcases t.beside (by omega) with eq|⟨j,l,q⟩
    · exact .inl (.inr ⟨_,il,eq.symm ▸ f.symm⟩)
    exact .inr ⟨j,l,v,q,bo,_,il,f.symm⟩

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma of_beside (a : Arm I L d i b) (p : Beside I L x b) :
    ∃ j n, Axis I L x j d i b n ∧ n ≤ 2 := by
  rcases p with eq|⟨j,jl,q⟩
  · subst b
    exact ⟨_,_,.immediate a,by decide⟩
  have ji : j ≠ i := by
    rintro rfl
    exact h.x_ne d ((q.ends h.mesh a.edge.left).resolve_left a.edge.ne)
  exact ⟨_,_,.further jl q.symm (h.border_of a) ji (.immediate a),by decide⟩

lemma of_close (a : Arm I L d i b) (p : CloseTo I L x b) :
    ∃ j n, Axis I L x j d i b n ∧ n ≤ 3 := by
  by_cases z : Beside I L x b
  · obtain ⟨j,n,u,v⟩ := h.of_beside a z
    exact ⟨j,n,u,by omega⟩
  obtain ⟨j,jl,y,q,bo,k,kl,g⟩ := p.resolve_left z
  have kj : k ≠ j := by
    rintro rfl
    exact z (.inl ((g.ends h.mesh q.left).resolve_left q.ne))
  have ji : j ≠ i := by
    rintro rfl
    exact bo.2.2 (((q.ends h.mesh a.edge.left).resolve_left a.edge.ne) ▸ d.property.2)
  exact ⟨_,_,.further kl g.symm bo kj
    (.further jl q.symm (h.border_of a) ji (.immediate a)),by decide⟩

lemma two_exit (a : Axis I L x i d k b n) (c : Axis I L x j u f y m) (ij : i ≠ j)
    (dx : Edge I o x t) (ord : t ∉ terminals I L) : o = i ∨ o = j := by
  obtain ⟨il,p,g,pn⟩ := a.first
  obtain ⟨jl,q,g',qn⟩ := c.first
  have gate : Gate I L p p x q i j :=
    ⟨h.is_border,g.ne,g.symm,g'.symm,il,jl,pn,qn,by rintro rfl; exact ij (h.sep g g')⟩
  exact gate.other_edge h.mesh dx ord

end Stand



end
end Gillibert.Harbor
end

section
/-! A pair of short arms meeting the two free sides of x. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

structure Coupled (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P)
    (d : Hub I L) (i k : E) (b : P) (n : ℕ)
    (u : Hub I L) (j f : E) (y : P) (m : ℕ) : Prop
    extends Stand I C L e r x where
  left : Axis I L x i d k b n
  right : Axis I L x j u f y m
  diff : i ≠ j
  lshort : n ≤ 3
  rshort : m ≤ 3
  total : n + m ≤ 5

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

lemma path : Track I (n+m) d.val u.val f :=
  h.right.through h.mesh h.girth (h.left.path h.mesh h.girth (h.lshort.trans (by decide)))
    h.diff.symm (h.total.trans (by decide))

lemma ne : d ≠ u := fun eq => h.path.ne (congrArg Subtype.val eq)

lemma choose (a : Axis I L x o v' g t l') :
    (v' = d ∧ g = k ∧ t = b ∧ l' = n) ∨ (v' = u ∧ g = f ∧ t = y ∧ l' = m) := by
  obtain ⟨_,_,p,no⟩ := a.first
  rcases h.two_exit h.left h.right h.diff p no with eq|eq
  · subst o
    exact .inl (a.unique h.mesh h.sep h.is_border.2.1 h.left)
  subst o
  exact .inr (a.unique h.mesh h.sep h.is_border.2.1 h.right)

lemma close (a : Arm I L v' g t) (p : CloseTo I L x t) :
    (v' = d ∧ g = k ∧ t = b) ∨ (v' = u ∧ g = f ∧ t = y) := by
  obtain ⟨_,_,a',_⟩ := h.of_close a p
  exact (h.choose a').imp (fun v => ⟨v.1,v.2.1,v.2.2.1⟩) (fun v => ⟨v.1,v.2.1,v.2.2.1⟩)

lemma near (a : Arm I L v' g t) (p : Beside I L x t) :
    (v' = d ∧ n ≤ 2) ∨ (v' = u ∧ m ≤ 2) := by
  obtain ⟨_,_,a',lt⟩ := h.of_beside a p
  rcases h.choose a' with v|v
  · exact .inl ⟨v.1,v.2.2.2 ▸ lt⟩
  exact .inr ⟨v.1,v.2.2.2 ▸ lt⟩

lemma tagged_arms (a : Arm I L v' g t) (p : t ∈ ({x,b,y} : Finset P)) :
    (v' = d ∧ g = k ∧ t = b) ∨ (v' = u ∧ g = f ∧ t = y) := by
  apply h.close a
  rw [mem_insert,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl|rfl
  · exact .inl (.inl rfl)
  · exact h.left.close h.lshort
  exact h.right.close h.rshort

lemma marking : Marking I C L e r x {x,b,y} := by
  refine ⟨h.toStand,mem_insert_self _ _,?_,?_,?_⟩
  · intro a i p j q u v pu qv
    have := h.ne
    have ha := h.tagged_arms u pu
    have hb := h.tagged_arms v qv
    grind
  · intro a i p c j q u v pu qv ne w l t d f
    have ha := h.tagged_arms u pu
    have hb := h.tagged_arms v qv
    have hc := h.tagged_arms d f
    grind
  intro a i p c j q u v pu qv ne
  rcases h.tagged_arms u pu with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    rcases h.tagged_arms v qv with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact (ne rfl).elim
  · exact .inl (h.path.more h.total)
  · exact .inr (h.path.more h.total)
  exact (ne rfl).elim

end Coupled



end
end Gillibert.Harbor
end

section
/-! The distinguished slot at a paired opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

variable {v₁ v₂ : Hub I L} {s₀ : Mooring I L x {x,b,y}}

def mainSlot (h : Coupled I C L e r x d i k b n u j f y m) : Mooring I L x ((insert x (insert b (singleton y : Finset P)))) :=
  ⟨x,d,k,b,h.left.arm,if_pos (by simp : b ∈ ((insert x (insert b (singleton y : Finset P)))))⟩

lemma left_spec : ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) d h.mainSlot ∧ ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) d h.mainSlot = k ∧ ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) d h.mainSlot = b :=
  h.marking.from_arm h.left.arm (if_pos (by simp : b ∈ ((insert x (insert b (singleton y : Finset P))))))

lemma right_spec : ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) u h.mainSlot ∧ ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) u h.mainSlot = f ∧ ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) u h.mainSlot = y :=
  h.marking.from_arm h.right.arm (if_pos (by simp : y ∈ ((insert x (insert b (singleton y : Finset P))))))

lemma joint : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot d u :=
  ⟨h.left_spec.1,h.right_spec.1,h.ne⟩

lemma sides (g : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot v₁ v₂) :
    (v₁ = d ∧ v₂ = u) ∨ (v₁ = u ∧ v₂ = d) := by
  rcases h.marking.two h.joint g.left with rfl|rfl
  · exact .inl ⟨rfl,(h.marking.two h.joint g.right).resolve_left g.ne.symm⟩
  exact .inr ⟨rfl,(h.marking.two h.joint g.right).resolve_right g.ne.symm⟩

lemma primary (a : ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ s₀) (c : CloseTo I L x (((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ s₀)) : s₀ = h.mainSlot := by
  obtain ⟨arm,tag⟩ := label_of a
  have t : ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ s₀ ∈ ((insert x (insert b (singleton y : Finset P)))) := by
    rcases h.close arm c with ⟨_,_,z⟩|⟨_,_,z⟩ <;> simp [z]
  exact Subtype.ext (tag.symm.trans (if_pos t))

lemma regular (g : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) s₀ v₁ v₂) (ne : s₀ ≠ h.mainSlot) :
    Opposite ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) x s₀ v₁ v₂ :=
  label_free h.marking.root (fun q => ne (Subtype.ext q)) g

lemma solitary (a : Largest I L e r x ((hubs I L)) acceptTip A v₁)
    (u : ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ s₀) (one : (tips ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) s₀).card = 1) : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ s₀ ∈ A := by
  by_contra miss
  have eq := h.primary u (h.marking.response a u one miss).close
  subst s₀
  have t : 1 < (tips ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot).card :=
    one_lt_card.mpr ⟨_,(mem_tips ..).mpr h.joint.left,_,(mem_tips ..).mpr h.joint.right,h.ne⟩
  omega

end Coupled

end
end Gillibert.Harbor
end

section
/-! A double assignment at the joined opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

variable {v₁ v₂ : Hub I L} {s₀ : Mooring I L x {x,b,y}}

theorem double (init : ∃ A d, Admitted I L e r x ((hubs I L)) acceptTip A d)
    (both : ∀ ⦃A a⦄, Admitted I L e r x ((hubs I L)) acceptTip A a → k ∈ A ∧ f ∈ A) : False := by
  let pin (v : Hub I L) := v = d
  let dbl (s : Mooring I L x ((insert x (insert b (singleton y : Finset P))))) := s = h.mainSlot
  have own : ∀ ⦃A a c⦄, Admitted I L e r x ((hubs I L)) acceptTip A a →
      ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) c h.mainSlot → ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) c h.mainSlot ∈ A := by
    intro A a c p z
    rcases h.marking.two h.joint z with eq|eq
    · rw [eq,h.left_spec.2.1]
      exact (both p).1
    rw [eq,h.right_spec.2.1]
    exact (both p).2
  have m : Passage I C L e r x ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((hubs I L)) ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) acceptTip dbl pin (fun _ => False) := by
    refine ⟨h.marking.pier,init,fun _ _ a b => a.trans b.symm,?_,?_,?_,fun _ _ a b =>
      a.trans b.symm,?_,?_,fun _ _ _ a d o => h.solitary a d o,?_⟩
    · intro A a c p q
      change c = d at q
      subst c
      exact on_support (both p).1 h.left.arm.edge.left
    · intro A a p _
      apply h.marking.pier.safe p.1
      intro s u eq
      have q := h.primary u (.inl (.inl eq))
      subst s
      exact eq ▸ on_support (own p u) ((label_of u).1.edge.right)
    · intro a _ s z q
      exact h.primary z (.inl q)
    · intro s eq
      change s = h.mainSlot at eq
      subst s
      have t : 1 < (tips ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot).card :=
        one_lt_card.mpr ⟨_,(mem_tips ..).mpr h.joint.left,_,(mem_tips ..).mpr h.joint.right,h.ne⟩
      exact (h.marking.size _).resolve_left t.ne.symm
    · intro A a c s p u q
      change s = h.mainSlot at q
      subst s
      exact own p u
    intro a c s z no bad
    exact (bad (h.regular z no)).elim
  exact Passage.stop_at_pin Bike.Stub.pinned m h.joint.left rfl rfl

end Coupled

end
end Gillibert.Harbor
end

section
/-! Entering a core from a border chain at the opening. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma off_root (q : Edge I i x b) (bo : b ∉ terminals I L) : i ≠ e := by
  rintro rfl
  exact bo (((h.cut.ends h.mesh q.right).resolve_right q.ne.symm).symm ▸ h.sock.root)

lemma x_used (p : Route I L A e r d.val) (q : Edge I i x b)
    (bo : b ∉ terminals I L) : i ∈ A ↔ x ∈ points I A := by
  refine ⟨fun z => on_support z q.left,fun act => ?_⟩
  have two := p.path.two act h.cut.ne.symm (h.x_ne d).symm
  exact (gap_unique h.mesh two p.gap h.cut.right q.left).resolve_left (h.off_root q bo)

lemma x_gate (p : Route I L A e r d.val) (a : Gate I L x y b x i j) : i ∈ A ↔ x ∉ points I A := by
  have bd : b ≠ d.val := fun eq => a.border.2.2 (eq.symm ▸ d.property.2)
  rw [h.gate_split p a bd,← h.x_used p a.right a.border.2.1]

lemma restore (p : Route I L A e r t) (il : i ∈ L)
    (q : Edge I i t d.val) (out : d.val ∉ points I A) :
    ∃ B, Route I L B e r d.val ∧ (x ∈ points I B ↔ x ∈ points I A) ∧
      (active I (hubs I L) A).card < (active I (hubs I L) B).card := by
  obtain ⟨b,pts⟩ := h.attach p il q out
  refine ⟨_,b,?_,?_⟩
  · rw [pts]; simp [(h.x_ne d).symm]
  have sub : active I (hubs I L) A ⊆ active I (hubs I L) (insert i A) := by
    intro w u
    rw [at_active,pts]
    exact mem_insert_of_mem (at_active.mp u)
  exact card_lt_card ⟨sub,fun a => out (at_active.mp
    (a (at_active.mpr (pts ▸ mem_insert_self _ _)) : d ∈ active I (hubs I L) A))⟩

lemma advance (p : Route I L A e r b) (a : Arm I L d i b) (miss : i ∉ A)
    (path : Track I n x d.val i) (small : n ≤ 3) :
    ∃ B, ∃ w : Hub I L, Route I L B e r w.val ∧ (x ∈ points I B ↔ x ∈ points I A) ∧
      (active I (hubs I L) A).card < (active I (hubs I L) B).card := by
  by_cases live : d.val ∈ points I A
  · obtain ⟨j,ja,v,z,p',pts⟩ := h.spin p a.mem miss a.edge.symm live (h.arm_ne a)
    have tr := path.extend h.mesh h.girth z (by rintro rfl; exact miss ja) (by omega)
    have bo := h.apart d.property (p.sub ja) z
    obtain ⟨k,kl,w,f,out⟩ := h.blocked p' bo tr.ne.symm
    have kj : k ≠ j := by
      intro eq
      subst k
      exact out (pts ▸ on_support ja f.right)
    have wx := (tr.extend h.mesh h.girth f kj (by omega)).ne.symm
    let u : Hub I L := ⟨w,(h.missing p' (on_support kl f.right) out).resolve_left wx⟩
    obtain ⟨B,hb,eq,lt⟩ := h.restore (d:=u) p' kl f out
    refine ⟨B,u,hb,eq.trans (by rw [pts]),?_⟩
    unfold active at *
    rw [pts] at lt
    exact lt
  obtain ⟨B,hb,eq,lt⟩ := h.restore p a.mem a.edge.symm live
  exact ⟨B,d,hb,eq,lt⟩

end Stand



end
end Gillibert.Harbor
end

section
/-! The two even chains incident to the missing contact at x. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma second (u : Axis I L x i d k b 2) : Gate I L x d.val b x k i := by
  cases u with
  | further il q bo _ tail =>
    obtain ⟨rfl,rfl⟩ := tail.one
    exact ⟨bo,q.ne.symm,tail.arm.edge,q,tail.arm.mem,il,d.property.2.1,h.is_border.2.1,h.x_ne d⟩

lemma bare (p : Route I L A e r b) (g : Arm I L d i b) (bx : b ≠ x) : i ∉ A := by
  intro act
  obtain ⟨k,ka,t,ht,q⟩ := h.compulsory p (h.border_of g) bx
  have eq := at_leaf p.path.last act g.edge.right ka q.left
  subst k
  exact d.property.2.1 (((q.ends h.mesh g.edge.left).resolve_left g.edge.ne).symm ▸ ht)

lemma advance_two (a : Axis I L x i d k b 2) (p : Route I L A e r b)
    (out : x ∉ points I A) :
    ∃ B q, Admitted I L e r x (hubs I L) Not B q := by
  have p2 := h.second a
  have tr := (begin_track h.mesh p2.right).extend h.mesh h.girth p2.left.symm (p2.diff h.mesh)
  obtain ⟨B,w,r,eq,_⟩ := h.advance p a.arm (h.bare p a.arm p2.free) tr (by decide)
  exact ⟨B,w,r,fun v => out (eq.mp v)⟩

lemma lens_start (a : Axis I L x i d k b 2) (c : Axis I L x j u f y 2) (ij : i ≠ j) :
    ∃ B q, Admitted I L e r x (hubs I L) Not B q := by
  obtain ⟨p,_⟩ := h.start
  have active : can_trim I L (C.erase e) x := by
    intro o t ol g
    by_cases q : t ∈ terminals I L
    · exact p.keep q
    rcases h.two_exit a c ij g q with eq|eq
    · subst o
      have tb := ((h.second a).right.ends h.mesh g.right).resolve_left g.ne.symm
      exact tb.symm ▸ h.present p (h.second a).border (h.second a).free
    subst o
    have ty := ((h.second c).right.ends h.mesh g.right).resolve_left g.ne.symm
    exact ty.symm ▸ h.present p (h.second c).border (h.second c).free
  obtain ⟨o,oa,z⟩ := Harbor.witness p.path.right
  obtain ⟨v,q⟩ := other h.mesh z
  obtain ⟨b',pts⟩ := h.shrink p active oa q
  have out : x ∉ points I ((C.erase e).erase o) := by rw [pts]; exact notMem_erase _ _
  rcases h.two_exit a c ij q (h.free b') with eq|eq
  · subst o
    have vb := ((h.second a).right.ends h.mesh q.right).resolve_left q.ne.symm
    exact h.advance_two a (vb ▸ b') out
  subst o
  have vy := ((h.second c).right.ends h.mesh q.right).resolve_left q.ne.symm
  exact h.advance_two c (vy ▸ b') out

lemma no_lens (a : Axis I L x i d k b 2) (c : Axis I L x j u f y 2) (ij : i ≠ j) : False := by
  have p : Coupled I C L e r x d i k b 2 u j f y 2 :=
    ⟨h,a,c,ij,by decide,by decide,by decide⟩
  apply p.double (h.lens_start a c ij)
  intro A w z
  exact ⟨(h.x_gate z.1 (h.second a)).mpr z.2,(h.x_gate z.1 (h.second c)).mpr z.2⟩

lemma no_double (a : Axis I L x i d k b 1) (c : Axis I L x j u f y 1) (ij : i ≠ j) : False := by
  obtain ⟨a1,a2⟩ := a.one
  obtain ⟨c1,c2⟩ := c.one
  subst k f b y
  have p : Coupled I C L e r x d i i x 1 u j j x 1 :=
    ⟨h,a,c,ij,by decide,by decide,by decide⟩
  apply p.double (h.start_active (acceptTip:=id) trivial)
  intro A w z
  exact ⟨(h.x_used z.1 a.arm.edge.symm d.property.2.1).mpr z.2,
    (h.x_used z.1 c.arm.edge.symm u.property.2.1).mpr z.2⟩

end Stand




end
end Gillibert.Harbor
end

section
/-! A virtual slot changes only its two core contacts. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

def Aside (I : P → E → Prop) (L : Finset E) (i j : E) (A B : Finset E) :=
    ∀ ⦃d o y⦄, Arm I L d o y → o ≠ i → o ≠ j → (o ∈ B ↔ o ∈ A)

structure Shuttle (I : P → E → Prop) (L : Finset E) (e : E) (r : P)
    (protect : Hub I L → Prop) (d : Hub I L) (i : E) (u : Hub I L) (j : E) : Prop where
  split : ∀ ⦃A a⦄, Route I L A e r (hubs I L a) → (i ∈ A ↔ j ∉ A)
  stop : ∀ ⦃A⦄, Route I L A e r d.val → i ∈ A → u.val ∈ points I A → protect u
  pivot : ∀ ⦃A⦄, Route I L A e r d.val → i ∉ A →
    ∃ B, Route I L B e r u.val ∧ active I (hubs I L) B = active I (hubs I L) A ∧
      i ∈ B ∧ Aside I L i j A B
  direct : ∀ ⦃A⦄, Route I L A e r d.val → i ∈ A → u.val ∉ points I A → ¬protect d →
    ∃ B, Route I L B e r u.val ∧
      active I (hubs I L) B = Bike.exchange (active I (hubs I L) A) d u ∧
      j ∈ B ∧ Aside I L i j A B

lemma Arm.avoid (a : Arm I L d i b) (m : Mesh I) (q : Edge I j z y)
    (g : BorderSite I L z) (f : BorderSite I L y) : i ≠ j := by
  intro eq
  subst j
  rcases q.ends m a.edge.left with dz|dy
  · exact g.2.2 (dz ▸ d.property.2)
  exact f.2.2 (dy ▸ d.property.2)

omit [Fintype E] in
lemma active_same (h : points I B = points I A) :
    active I (hubs I L) B = active I (hubs I L) A := by unfold active;rw [h]

omit [Fintype E] in
lemma active_add_border (bo : BorderSite I L b) (h : points I B = insert b (points I A)) :
    active I (hubs I L) B = active I (hubs I L) A := by
  ext d
  have ne : hubs I L d ≠ b := fun eq => bo.2.2 (eq ▸ d.property.2)
  rw [at_active,h,mem_insert,at_active,or_iff_right ne]

omit [Fintype E] in
lemma active_drop_border (bo : BorderSite I L b) (h : points I B = (points I A).erase b) :
    active I (hubs I L) B = active I (hubs I L) A := by
  ext d
  have ne : hubs I L d ≠ b := fun eq => bo.2.2 (eq ▸ d.property.2)
  rw [at_active,h,mem_erase,at_active,and_iff_right ne]

omit [Fintype E] in
lemma active_add_core (h : points I B = insert d.val (points I A)) :
    active I (hubs I L) B = insert d (active I (hubs I L) A) := by
  ext u
  rw [at_active,h,mem_insert,mem_insert,at_active]
  exact or_congr Subtype.val_injective.eq_iff Iff.rfl

omit [Fintype E] in
lemma active_drop_core (h : points I B = (points I A).erase d.val) :
    active I (hubs I L) B = (active I (hubs I L) A).erase d := by
  ext u
  rw [at_active,h,mem_erase,mem_erase,at_active]
  exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl



end
end Gillibert.Harbor
end

section
/-! The projection of the two opposite transfers at a virtual slot. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

variable {v₁ v₂ : Hub I L} {s₀ : Mooring I L x {x,b,y}}

lemma assigned (q : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot v₁ v₂)
    (use : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ h.mainSlot ∈ B) (out : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₂ h.mainSlot ∉ B)
    (keep : Aside I L (((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ h.mainSlot) (((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₂ h.mainSlot) A B) :
    owners ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) B = Bike.assign (owners ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) A) h.mainSlot v₁ := by
  funext u l
  apply propext
  rw [Bike.assign]
  by_cases z : l = h.mainSlot
  · subst l
    rw [if_pos rfl]
    constructor
    · rintro ⟨hl,own⟩
      exact (h.marking.two q hl).resolve_right (fun k => out (k ▸ own))
    rintro rfl
    exact ⟨q.left,use⟩
  rw [if_neg z]
  by_cases p : ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) u l
  · have ne1 : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) u l ≠ ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ h.mainSlot :=
      fun eq => z (h.marking.pier.wires p q.left eq).2
    have ne2 : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) u l ≠ ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₂ h.mainSlot :=
      fun eq => z (h.marking.pier.wires p q.right eq).2
    exact and_congr Iff.rfl (keep (label_of p).1 ne1 ne2)
  exact iff_of_false (fun q => p q.1) (fun q => p q.1)

lemma shifting (q : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) h.mainSlot v₁ v₂)
    (move : Shuttle I L e r protect v₁ (((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ h.mainSlot) v₂ (((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₂ h.mainSlot)) :
    Shift I L e r x ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((hubs I L)) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) (fun _ => True) protect h.mainSlot v₁ v₂ := by
  refine ⟨fun _ _ p => move.split p.1,fun _ p => move.stop p.1,?_,?_⟩
  · intro A a no
    obtain ⟨B,p,eq,use,keep⟩ := move.pivot a.1 no
    exact ⟨B,⟨p,trivial⟩,eq,h.assigned q use ((move.split (a:=v₂) p).mp use) keep⟩
  intro A a use out ok
  obtain ⟨B,p,eq,use2,keep⟩ := move.direct a.1 use out ok
  have n1 : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) v₁ h.mainSlot ∉ B := fun z => ((move.split (a:=v₂) p).mp z) use2
  exact ⟨B,⟨p,trivial⟩,eq,h.assigned q.symm use2 n1 (fun _ _ _ arm a b => keep arm b a)⟩

lemma shifts (q : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) s₀ v₁ v₂) (bad : ¬Opposite ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) x s₀ v₁ v₂)
    (left : Shuttle I L e r protect d k u f) (right : Shuttle I L e r protect u f d k) :
    Shift I L e r x ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((hubs I L)) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) (fun _ => True) protect s₀ v₁ v₂ := by
  have eq : s₀ = h.mainSlot := by_contradiction fun no => bad (h.regular q no)
  subst s₀
  apply h.shifting q
  rcases h.sides q with ⟨a,c⟩|⟨a,c⟩
  · rw [a,c,h.left_spec.2.1,h.right_spec.2.1]
    exact left
  rw [a,c,h.left_spec.2.1,h.right_spec.2.1]
  exact right

end Coupled

end
end Gillibert.Harbor
end

section
/-! No common neighbor at the ends of the shorter virtual slot. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

variable {v₁ v₂ : Hub I L} {s₀ : Mooring I L x {x,b,y}}
variable {l₀ : Mooring I L x {x,b,y}}

lemma triangle (small : n+m ≤ 3) (a : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) s₀ v₁ d)
    (c : Edge ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) l₀ v₁ u) : False := by
  have sm : s₀ ≠ h.mainSlot := by
    intro eq
    subst s₀
    exact (h.marking.two h.joint a.left).elim a.ne c.ne
  have lm : l₀ ≠ h.mainSlot := by
    intro eq
    subst l₀
    exact (h.marking.two h.joint c.left).elim a.ne c.ne
  have ls : l₀ ≠ s₀ := by
    intro eq
    subst l₀
    exact (h.marking.two a c.right).elim c.ne.symm h.ne.symm
  have pair := h.marking.pier
  have u1 := (pair.gate (h.regular c lm)).flip
  have d1 := pair.gate (h.regular a sm)
  have no : ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) u l₀ ≠ f := by
    rw [← h.right_spec.2.1]
    exact fun eq => lm (pair.wires c.right h.joint.right eq).2
  have step1 := h.path.extend h.mesh h.girth u1.left no (by omega)
  have step2 := step1.extend h.mesh h.girth u1.right.symm (u1.diff h.mesh).symm (by omega)
  have step3 := step2.extend h.mesh h.girth d1.left
    (fun eq => ls (pair.wires c.left a.left eq.symm).2) (by omega)
  exact (step3.extend h.mesh h.girth d1.right.symm (d1.diff h.mesh).symm (by omega)).ne rfl

lemma restrict (short : n ≤ 2 → n + m ≤ 3) :
    Bike.Stub.Restricted ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) (fun _ => False) (fun v => (v = d ∧ n ≤ 2) ∨ v = u) := by
  intro s l a p q b c hp hq
  have y := hp.resolve_left (by rintro ⟨_,_,f⟩; exact f)
  have z := hq.resolve_left (by rintro ⟨_,_,f⟩; exact f)
  rcases y with ⟨pd,sm⟩|pu <;> rcases z with ⟨qd,tm⟩|qu
  · subst p q
    exact h.marking.separate b c
  · subst p q
    exact (h.triangle (short sm) b c).elim
  · subst p q
    exact (h.triangle (short tm) c b).elim
  subst p q
  exact h.marking.separate b c

end Coupled

end
end Gillibert.Harbor
end

section
/-! A virtual slot, representing either odd chain at x. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

lemma Stand.pinned (h : Stand I C L e r x) (q : Arm I L d i x)
    (p : Route I L A e r u.val) : d.val ∈ points I A := by
  by_cases xa : x ∈ points I A
  · exact on_support ((h.x_used p q.edge.symm d.property.2.1).mpr xa) q.edge.left
  obtain ⟨z,a,g⟩ := seen.mp (p.hits q.mem)
  exact ((q.edge.ends h.mesh g).resolve_right (fun v => xa (v ▸ a))) ▸ a

namespace Coupled
variable (h : Coupled I C L e r x d i k b n u j f y m)
include h

variable {v₁ v₂ : Hub I L} {s₀ : Mooring I L x {x,b,y}}

theorem cross (tm : m = 2) (small : n ≤ 2 → n + m ≤ 3)
    (left : Shuttle I L e r (fun v => (v = d ∧ n ≤ 2) ∨ v = u) d k u f)
    (right : Shuttle I L e r (fun v => (v = d ∧ n ≤ 2) ∨ v = u) u f d k) : False := by
  let pin (v : Hub I L) := v = d ∧ n = 1
  let protect (v : Hub I L) := (v = d ∧ n ≤ 2) ∨ v = u
  have p : Passage I C L e r x ((labels I L x ((insert x (insert b (singleton y : Finset P)))))) ((hubs I L)) ((endOf I L x ((insert x (insert b (singleton y : Finset P)))))) ((lineOf I L x ((insert x (insert b (singleton y : Finset P)))))) (fun _ => True) (fun _ => False) pin protect := by
    refine ⟨h.marking.pier,h.start_active trivial,fun _ _ a b => a.1.trans b.1.symm,?_,?_,?_,
      fun _ _ z => z.elim,fun _ z => z.elim,fun _ _ _ _ _ _ z => z.elim,
      fun _ _ _ a d o => h.solitary a d o,fun _ _ _ d _ bad => h.shifts d bad left right⟩
    · intro A a c p z
      obtain ⟨cd,on⟩ := z
      subst c n
      have bx := h.left.one.2
      exact h.pinned (bx ▸ h.left.arm) p.1
    · intro A a p ok
      apply h.marking.pier.safe p.1
      intro s u eq
      have arm := (label_of u).1
      rw [eq] at arm
      have q := (h.choose (.immediate arm)).resolve_right (fun z => by omega)
      have v : pin a := ⟨q.1,q.2.2.2.symm⟩
      exact False.elim (ok.elim (fun t => t v) (fun t => t (.inl ⟨q.1,by omega⟩)))
    intro a z s u f
    exact z ((h.near (label_of u).1 f).imp_right And.left)
  exact p.stop Bike.Stub.flexible (h.restrict small)

end Coupled

end
end Gillibert.Harbor
end

section
/-! Entering or leaving the missing root contact along a short chain. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma trim_x (p : Route I L A e r x) (q : Edge I i x b) (ia : i ∈ A)
    (bo : b ∉ terminals I L) (v : Edge I j x y) (jl : j ∈ L)
    (yo : y ∉ terminals I L) (by' : b ≠ y) (act : y ∈ points I A) :
    Route I L (A.erase i) e r b ∧ points I (A.erase i) = (points I A).erase x := by
  have gate : Gate I L b b x y i j :=
    ⟨h.is_border,q.ne,q.symm,v.symm,p.sub ia,jl,bo,yo,by'⟩
  apply h.shrink p _ ia q
  intro o t _ f
  by_cases z : t ∈ terminals I L
  · exact p.keep z
  rcases gate.other_edge h.mesh f z with e|e
  · subst o
    exact on_support ia f.right
  subst o
  exact ((v.ends h.mesh f.right).resolve_left f.ne.symm).symm ▸ act

lemma quick (a : Arm I L d i x) (v : Gate I L x u.val y x f j)
    (left : protect d) (right : protect u) : Shuttle I L e r protect d i u f := by
  refine ⟨?_,fun _ _ _ _ => right,?_,fun _ _ _ _ no => (no left).elim⟩
  · intro A t p
    rw [h.x_used p a.edge.symm d.property.2.1,h.x_gate p v,not_not]
  intro A p miss
  have out := mt (h.x_used p a.edge.symm d.property.2.1).mpr miss
  obtain ⟨q,pts⟩ := h.attach p a.mem a.edge out
  have no : j ∉ insert i A := by
    intro w
    rcases mem_insert.mp w with eq|y
    · subst j
      exact v.border.2.2 (((v.right.ends h.mesh a.edge.left).resolve_left a.edge.ne) ▸ d.property.2)
    exact out (on_support y v.right.left)
  obtain ⟨b,t⟩ := h.gate_spin q v.flip no
  have if' : i ≠ f := by
    intro eq
    subst f
    cases other_endpoint h.mesh a.edge v.left with
    | inl z => exact v.free z.2
    | inr z => exact h.x_ne u z.1
  refine ⟨_,b,(active_same t).trans (active_add_border h.is_border pts),
    mem_erase.mpr ⟨if',mem_insert_of_mem (mem_insert_self _ _)⟩,?_⟩
  intro d o w g oi of'
  have oj := g.avoid h.mesh v.right h.is_border v.border
  simp only [mem_erase,mem_insert]; tauto

lemma back (a : Arm I L d i x) (v : Gate I L x u.val y x f j)
    (left : protect d) (right : protect u) : Shuttle I L e r protect u f d i := by
  refine ⟨?_,fun _ _ _ _ => left,?_,fun _ _ _ _ no => (no right).elim⟩
  · intro A t p
    rw [h.x_used p a.edge.symm d.property.2.1,h.x_gate p v]
  intro A p miss
  have act := by_contradiction fun n => miss ((h.x_gate p v).mpr n)
  have ia := (h.x_used p a.edge.symm d.property.2.1).mpr act
  obtain ⟨q,pts⟩ := h.gate_spin p v miss
  have ij := (Arm.avoid a h.mesh v.right h.is_border v.border)
  have ib : i ∈ (insert f A).erase j := mem_erase.mpr ⟨ij,mem_insert_of_mem ia⟩
  have dy : d.val ≠ y := fun eq => v.border.2.2 (eq ▸ d.property.2)
  obtain ⟨b,t⟩ := h.trim_x q a.edge.symm ib d.property.2.1 v.right v.jl v.border.2.1 dy
    (h.present q v.border v.free)
  have fi : f ≠ i := fun e => miss (e.symm ▸ ia)
  refine ⟨_,b,(active_drop_border h.is_border t).trans (active_same pts),
    mem_erase.mpr ⟨fi,mem_erase.mpr ⟨v.diff h.mesh,mem_insert_self _ _⟩⟩,?_⟩
  intro d o w g of' oi
  have oj := g.avoid h.mesh v.right h.is_border v.border
  simp only [mem_erase,mem_insert]; tauto

lemma no_short (a : Axis I L x i d k b 1) (c : Axis I L x j u f y 2) (ij : i ≠ j) : False := by
  obtain ⟨a1,a2⟩ := a.one
  subst k b
  have p : Coupled I C L e r x d i i x 1 u j f y 2 :=
    ⟨h,a,c,ij,by decide,by decide,by decide⟩
  exact p.cross rfl (by decide)
    (h.quick a.arm (h.second c) (.inl ⟨rfl,by decide⟩) (.inr rfl))
    (h.back a.arm (h.second c) (.inl ⟨rfl,by decide⟩) (.inr rfl))

end Stand



end
end Gillibert.Harbor
end

section
/-! The long virtual slot uses two gates on one side and one on the other. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

lemma Stand.third (h : Stand I C L e r x) (q : Axis I L x i d k b 3) :
    ∃ z g, Gate I L x d.val b z k g ∧ Gate I L x b z x g i := by
  cases q with
  | @further _ _ _ _ _ _ z o il xz zo no tail =>
    cases tail with
    | further gl zb bo _ rest =>
      obtain ⟨rfl,rfl⟩ := rest.one
      have bx : b ≠ x := fun e => no (h.sep xz (e ▸ zb.symm))
      have dz : d.val ≠ z := fun e => zo.2.2 (e ▸ d.property.2)
      exact ⟨_,_,⟨bo,bx,rest.arm.edge,zb,rest.arm.mem,gl,d.property.2.1,zo.2.1,dz⟩,
        ⟨zo,xz.ne.symm,zb.symm,xz,gl,il,bo.2.1,h.is_border.2.1,bx⟩⟩

structure Passage3 (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P)
    (d : Hub I L) (i k : E) (b : P) (u : Hub I L) (j f : E) (y z : P) (g : E) : Prop
    extends Coupled I C L e r x d i k b 3 u j f y 2 where
  startGate : Gate I L x d.val b z k g
  nextGate : Gate I L x b z x g i
  endGate : Gate I L x u.val y x f j

namespace Passage3
variable (h : Passage3 I C L e r x d i k b u j f y z g)
include h

lemma zy : z ≠ y := by
  intro eq
  subst y
  exact h.diff (h.sep h.nextGate.right h.endGate.right)

lemma fk : f ≠ k := by
  rintro rfl
  rcases other_endpoint h.mesh h.startGate.left h.endGate.left with q|q
  · exact h.ne (Subtype.ext q.1.symm)
  exact h.startGate.border.2.2 (q.1 ▸ u.property.2)

lemma safe (p : Route I L A e r v'.val) : can_trim I L A v'.val := by
  intro s t sl q
  have bo := h.apart v'.property sl q
  apply h.present p bo
  rintro rfl
  have a : Axis I L t s v' s t 1 := .immediate ⟨sl,q⟩
  rcases h.choose a with ⟨_,_,_,z⟩|⟨_,_,_,z⟩ <;> omega

lemma left_iff (p : Route I L A e r v'.val) : k ∈ A ↔ x ∈ points I A := by
  have neq : b ≠ v'.val := fun e => h.startGate.border.2.2 (e.symm ▸ v'.property.2)
  rw [h.gate_split p h.startGate neq,h.x_gate p h.nextGate,not_not]

lemma right_iff (p : Route I L A e r v'.val) : f ∈ A ↔ x ∉ points I A :=
  h.x_gate p h.endGate

lemma interior (q : Arm I L v' o t) : o ≠ g ∧ o ≠ i ∧ o ≠ j :=
  ⟨q.avoid h.mesh h.nextGate.left h.startGate.border h.nextGate.border,
    q.avoid h.mesh h.nextGate.right h.is_border h.nextGate.border,
    q.avoid h.mesh h.endGate.right h.is_border h.endGate.border⟩

lemma x3 (p : Route I L A e r v'.val) (a : x ∈ points I A) :
    i ∈ A ∧ j ∈ A ∧ g ∉ A :=
  ⟨(h.x_used p h.nextGate.right h.nextGate.border.2.1).mpr a,
    (h.x_used p h.endGate.right h.endGate.border.2.1).mpr a,
    fun z => ((h.x_gate p h.nextGate).mp z) a⟩

lemma x0 (p : Route I L A e r v'.val) (a : x ∉ points I A) :
    i ∉ A ∧ j ∉ A ∧ g ∈ A :=
  ⟨fun z => a (on_support z h.nextGate.right.left),
    fun z => a (on_support z h.endGate.right.left),(h.x_gate p h.nextGate).mpr a⟩

end Passage3



end
end Gillibert.Harbor
end

section
/-! Rotations back and forth along the five-edge virtual slot. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Passage3
variable (h : Passage3 I C L e r x d i k b u j f y z g)
include h

lemma forth (p : Route I L A e r d.val) (miss : k ∉ A) :
    ∃ B, Route I L B e r u.val ∧ active I (hubs I L) B = active I (hubs I L) A ∧
      k ∈ B ∧ Aside I L k f A B := by
  have out := mt (h.left_iff p).mpr miss
  obtain ⟨_,nj,_⟩ := h.x0 p out
  obtain ⟨q,pts⟩ := h.gate_spin p h.startGate miss
  obtain ⟨q',pts'⟩ := h.attach q h.nextGate.jl h.nextGate.right.symm (pts.symm ▸ out)
  obtain ⟨kg,ki,kj⟩ := h.interior h.left.arm
  have ji := h.diff.symm
  have no : j ∉ insert i ((insert k A).erase g) := by
    simp only [mem_insert,mem_erase]; tauto
  obtain ⟨q'',pts''⟩ := h.gate_spin q' h.endGate.flip no
  refine ⟨_,q'',(active_same pts'').trans ((active_add_border h.is_border pts').trans
    (active_same pts)),mem_erase.mpr ⟨h.fk.symm,mem_insert_of_mem (mem_insert_of_mem
    (mem_erase.mpr ⟨kg,mem_insert_self _ _⟩))⟩,?_⟩
  intro w o t arm nk nf
  obtain ⟨ng,ni,nj⟩ := h.interior arm
  simp only [mem_insert,mem_erase]; tauto

lemma reverse (p : Route I L A e r u.val) (miss : f ∉ A) :
    ∃ B, Route I L B e r d.val ∧ active I (hubs I L) B = active I (hubs I L) A ∧
      f ∈ B ∧ Aside I L f k A B := by
  have act := by_contradiction fun n => miss ((h.right_iff p).mpr n)
  obtain ⟨ia,_,gn⟩ := h.x3 p act
  obtain ⟨q,pts⟩ := h.gate_spin p h.endGate miss
  obtain ⟨fg,fi,fj⟩ := h.interior h.right.arm
  have ia' : i ∈ (insert f A).erase j := mem_erase.mpr ⟨h.diff,mem_insert_of_mem ia⟩
  obtain ⟨q',pts'⟩ := h.trim_x q h.nextGate.right ia' h.nextGate.border.2.1
    h.endGate.right h.endGate.jl h.endGate.border.2.1 h.zy
    (h.present q h.endGate.border h.endGate.free)
  have no : g ∉ ((insert f A).erase j).erase i := by
    simp only [mem_insert,mem_erase]; tauto
  obtain ⟨q'',pts''⟩ := h.gate_spin q' h.startGate.flip no
  refine ⟨_,q'',(active_same pts'').trans ((active_drop_border h.is_border pts').trans
    (active_same pts)),mem_erase.mpr ⟨h.fk,mem_insert_of_mem
    (mem_erase.mpr ⟨fi,mem_erase.mpr ⟨fj,mem_insert_self _ _⟩⟩)⟩,?_⟩
  intro w o t arm nf nk
  obtain ⟨ng,ni,nj⟩ := h.interior arm
  simp only [mem_insert,mem_erase]; tauto

end Passage3



end
end Gillibert.Harbor
end

section
/-! A direct exchange and a forbidden turn on the five-edge virtual slot. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Passage3
variable (h : Passage3 I C L e r x d i k b u j f y z g)
include h

lemma exchange (p : Route I L A e r d.val) (used : k ∈ A) (out : u.val ∉ points I A) :
    ∃ B, Route I L B e r u.val ∧
      active I (hubs I L) B = Bike.exchange (active I (hubs I L) A) d u ∧
      f ∈ B ∧ Aside I L k f A B := by
  obtain ⟨_,ja,gn⟩ := h.x3 p ((h.left_iff p).mp used)
  obtain ⟨q,pts⟩ := h.shrink p (h.safe p) used h.startGate.left
  obtain ⟨q',pts'⟩ := h.gate_spin q h.nextGate (fun n => gn (mem_of_mem_erase n))
  have jk := (h.interior h.left.arm).2.2.symm
  have ja' : j ∈ (insert g (A.erase k)).erase i :=
    mem_erase.mpr ⟨h.diff.symm,mem_insert_of_mem (mem_erase.mpr ⟨jk,ja⟩)⟩
  obtain ⟨q'',pts''⟩ := h.trim_x q' h.endGate.right ja' h.endGate.border.2.1
    h.nextGate.right h.nextGate.jl h.nextGate.border.2.1 h.zy.symm
    (h.present q' h.nextGate.border h.nextGate.free)
  have no : u.val ∉ points I (((insert g (A.erase k)).erase i).erase j) := by
    rw [pts'',pts',pts]
    exact fun n => out (mem_of_mem_erase (mem_of_mem_erase n))
  obtain ⟨path,act⟩ := h.attach q'' h.endGate.il h.endGate.left.symm no
  refine ⟨_,path,?_,mem_insert_self _ _,?_⟩
  · rw [active_add_core act,active_drop_border h.is_border pts'',active_same pts',
      active_drop_core pts]
    ext; simp [Bike.exchange]
  intro w o t arm nk nf
  obtain ⟨ng,ni,nj⟩ := h.interior arm
  simp only [mem_insert,mem_erase]; tauto

lemma no_turn (p : Route I L A e r u.val) (used : f ∈ A) (act : d.val ∈ points I A) :
    False := by
  have out := (h.right_iff p).mp used
  obtain ⟨ni,_,_⟩ := h.x0 p out
  obtain ⟨q,pts⟩ := h.shrink p (h.safe p) used h.endGate.left
  obtain ⟨q',pts'⟩ := h.attach q h.endGate.jl h.endGate.right.symm
    (by rw [pts]; exact fun n => out (mem_of_mem_erase n))
  have no : i ∉ insert j (A.erase f) := fun v =>
    ni (mem_of_mem_erase ((mem_insert.mp v).resolve_left h.diff))
  obtain ⟨q'',pts''⟩ := h.gate_spin q' h.nextGate.flip no
  obtain ⟨o,_,w,ed,abs⟩ := h.blocked q'' h.startGate.border h.startGate.free
  have wo : w ∉ terminals I L := fun ht => abs (q''.keep ht)
  rcases h.startGate.other_edge h.mesh ed wo with eq|eq
  · subst o
    have wd := (h.startGate.left.ends h.mesh ed.right).resolve_right ed.ne.symm
    apply abs
    rw [pts'',pts',pts,wd]
    exact mem_insert_of_mem (mem_erase.mpr ⟨Subtype.val_injective.ne h.ne,act⟩)
  subst o
  have wz := (h.startGate.right.ends h.mesh ed.right).resolve_right ed.ne.symm
  exact abs (wz.symm ▸ h.present q'' h.nextGate.border h.nextGate.free)

lemma impossible : False := by
  apply h.cross rfl (by decide)
  · refine ⟨?_,fun _ _ _ _ => .inr rfl,fun _ => h.forth,fun _ p v out _ =>
      h.exchange p v out⟩
    intro A a p
    rw [h.left_iff p,h.right_iff p,not_not]
  refine ⟨?_,fun _ p v act => (h.no_turn p v act).elim,fun _ => h.reverse,
    fun _ _ _ _ no => (no (.inr rfl)).elim⟩
  intro A a p
  rw [h.left_iff p,h.right_iff p]

end Passage3

lemma Stand.no_long (h : Stand I C L e r x) (a : Axis I L x i d k b 3)
    (c : Axis I L x j u f y 2) (ij : i ≠ j) : False := by
  obtain ⟨z,g,q,s⟩ := h.third a
  exact (show Passage3 I C L e r x d i k b u j f y z g from
    ⟨⟨h,a,c,ij,by decide,by decide,by decide⟩,q,s,h.second c⟩).impossible



end
end Gillibert.Harbor
end

section
/-! A maximum route that ends at or beside x would force two opposite short chains. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma offside (p : Route I L A e r t) (miss : i ∉ A) (ti : I t i) :
    ∃ j ∈ L, j ∉ A ∧ j ≠ i ∧ ∃ y, Edge I j t y := by
  have two : degree I (insert i A) t = 2 := by rw [degree_add miss,if_pos ti,p.path.last]
  obtain ⟨j,no,tj⟩ := (full_or_gap h.mesh t (insert i A)).resolve_left (by omega)
  rw [mem_insert,not_or] at no
  have full := h.sock.full h.mesh (points_mono I p.sub p.path.right) (h.free p)
  exact ⟨_,full_edge h.mesh full tj,no.2,no.1,other h.mesh tj⟩

lemma forces_two (a : Largest I L e r x (hubs I L) (fun _ => True) A d)
    (p : Route I L B e r t) (eq : active I (hubs I L) A = active I (hubs I L) B)
    (miss : i ∉ B) (ti : I t i) (dir : (t = x ∧ i = e) ∨ (x ∉ points I B ∧ Edge I i x t)) :
    ∃ j, j ∉ B ∧ j ≠ i ∧ ∃ (u : Hub I L), ∃ f y, Axis I L t j u f y 2 := by
  obtain ⟨j,jl,jn,ji,y,q⟩ := h.offside p miss ti
  have tr : Track I 2 x y j := by
    rcases dir with ⟨rfl,_⟩|⟨_,dx⟩
    · exact (begin_track h.mesh q).more (by decide)
    exact (begin_track h.mesh dx).extend h.mesh h.girth q ji
  have je : j ≠ e := by
    rcases dir with ⟨_,rfl⟩|⟨out,_⟩
    · exact ji
    intro z
    subst j
    exact (h.cut.ends h.mesh q.left).elim p.path.ne.symm (fun tx => out (tx ▸ p.path.right))
  have bo : BorderSite I L y := by
    have yl := on_support jl q.right
    have ord : y ∉ terminals I L := fun ht => jn (h.forced p jl q.right ht je)
    refine ⟨yl,ord,?_⟩
    intro g
    let u : Hub I L := ⟨y,yl,g⟩
    obtain ⟨C,w,c,_,lt⟩ := h.advance p (d:=u) ⟨jl,q.symm⟩ jn tr (by decide)
    have small := a.2 (show Admitted I L e r x (hubs I L) (fun _ => True) C w from
      ⟨c,trivial⟩)
    rw [eq] at small
    exact (not_lt_of_ge small) lt
  obtain ⟨f,fb,z,v,c,pts⟩ := h.spin p jl jn q (h.present p bo tr.ne.symm) je
  have jf : j ≠ f := by rintro rfl; exact jn fb
  have tr' := tr.extend h.mesh h.girth v jf.symm
  have zl := on_support (p.sub fb) v.right
  have deep : Deep I L z := by
    by_contra ng
    obtain ⟨⟨k,_,ed⟩,out⟩ := h.quiet a c
      (eq.trans (active_same pts).symm) trivial ⟨zl,h.free c,ng⟩ tr'.ne.symm
    have kf : k ≠ f := by
      intro z
      subst k
      exact out (pts.symm ▸ on_support fb ed.right)
    exact (tr'.extend h.mesh h.girth ed kf).ne rfl
  let u : Hub I L := ⟨z,zl,deep⟩
  exact ⟨j,jn,ji,u,f,y,.further jl q bo jf (.immediate ⟨p.sub fb,v.symm⟩)⟩

lemma no_x (a : Largest I L e r x (hubs I L) (fun _ => True) A d)
    (p : Route I L B e r x) (eq : active I (hubs I L) A = active I (hubs I L) B) : False := by
  obtain ⟨j,jn,je,u,f,y,q⟩ := h.forces_two a p eq p.gap h.cut.right (.inl ⟨rfl,rfl⟩)
  have g := h.second q
  have safe : can_trim I L B x := by
    intro l b _ ed
    have two : degree I (insert j B) x = 2 := by rw [degree_add jn,if_pos g.right.left,p.path.last]
    have en : e ∉ insert j B := fun z => (mem_insert.mp z).elim je.symm p.gap
    rcases gap_unique h.mesh two en h.cut.right ed.left with z|z
    · subst l
      exact ((h.cut.ends h.mesh ed.right).resolve_right ed.ne.symm).symm ▸ p.path.left
    rcases mem_insert.mp z with z|z
    · subst l
      exact ((g.right.ends h.mesh ed.right).resolve_left ed.ne.symm).symm ▸
        h.present p g.border g.free
    exact on_support z ed.right
  obtain ⟨i,ib,v⟩ := Harbor.witness p.path.right
  have ij : i ≠ j := by rintro rfl;exact jn ib
  obtain ⟨b,v⟩ := other h.mesh v
  obtain ⟨p',pts⟩ := h.shrink p safe ib v
  by_cases z : Deep I L b
  · let c : Hub I L := ⟨b,on_support (p.sub ib) v.right,z⟩
    exact h.no_short (.immediate (d:=c) ⟨p.sub ib,v.symm⟩) q ij
  have out : x ∉ points I (B.erase i) := by rw [pts];exact notMem_erase _ _
  obtain ⟨k,_,ki,c,w,t,z'⟩ := h.forces_two a p' (eq.trans (active_drop_border h.is_border pts).symm)
    (notMem_erase _ _) v.right (.inr ⟨out,v⟩)
  exact h.no_long (.further (p.sub ib) v ⟨on_support (p.sub ib) v.right,h.free p',z⟩
    ki.symm z') q ij

end Stand



end
end Gillibert.Harbor
end

section
/-! No exceptional slot is needed away from the paired chains. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Stand
variable (h : Stand I C L e r x)
include h

lemma no_pair (a : Axis I L x i d k b n) (c : Axis I L x j u f y m)
    (le : n ≤ 2) (le' : m ≤ 2) : i = j := by
  by_contra ij
  have := a.positive
  have := c.positive
  rcases show n = 1 ∨ n = 2 by omega with rfl|rfl <;>
    rcases show m = 1 ∨ m = 2 by omega with rfl|rfl
  · exact h.no_double a c ij
  · exact h.no_short a c ij
  · exact h.no_short c a (Ne.symm ij)
  exact h.no_lens a c ij

lemma nearby_unique (a : Arm I L d i b) (c : Arm I L u j y)
    (s : Beside I L x b) (t : Beside I L x y) : d = u := by
  obtain ⟨k,n,q,le⟩ := h.of_beside a s
  obtain ⟨f,m,z,le'⟩ := h.of_beside c t
  have kf := h.no_pair q z le le'
  subst f
  exact (q.unique h.mesh h.sep h.is_border.2.1 z).1

lemma solo : Marking I C L e r x {x} := by
  refine ⟨h,mem_singleton_self _,?_,?_,?_⟩
  · intro d i b j y a c hb hy
    rw [mem_singleton.mp hb] at a
    rw [mem_singleton.mp hy] at c
    exact h.sep a.edge c.edge
  · intro d i b u j y a c hb hy ne
    exact (ne (h.nearby_unique a c (.inl (mem_singleton.mp hb))
      (.inl (mem_singleton.mp hy)))).elim
  intro d i b u j y a c hb hy ne
  exact (ne (h.nearby_unique a c (.inl (mem_singleton.mp hb))
    (.inl (mem_singleton.mp hy)))).elim

lemma solid (a : Largest I L e r x (hubs I L) (fun _ => True) A d)
    (g : Arm I L d i b) (resp : Response I L A e r x d i b) : i ∈ A := by
  by_contra no
  rcases resp with eq | ⟨j,y,B,_,q,pts,z⟩
  · subst b
    have out := mt (h.x_used a.1.1 g.edge.symm d.property.2.1).mpr no
    obtain ⟨q,pts⟩ := h.attach a.1.1 g.mem g.edge out
    exact h.no_x a q (active_add_border h.is_border pts).symm
  rcases z with rfl|⟨_,k,kl,v,out⟩
  · exact h.no_x a q (active_same pts).symm
  obtain ⟨q',pts'⟩ := h.attach q kl v out
  exact h.no_x a q' ((active_add_border h.is_border pts').trans (active_same pts)).symm

end Stand



end
end Gillibert.Harbor
end

section
/-! A prescribed exit when no two degree-three vertices of the ordinary graph meet. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

open Gillibert.Line.Signal
variable [Fintype E] {L : Finset E} {r t w b v : P} {i j k f g : E}
variable {T : Finset P} {d u v' : Hub I L}
variable {s l : Mooring I L x T}
variable {acceptTip : Prop → Prop}
variable {m l' n : ℕ} {o : E}
variable {protect pin : Hub I L → Prop}

namespace Stand
variable (h : Stand I C L e r x)
include h

theorem impossible : False := by
  let pin (v : Hub I L) := ∃ i, Arm I L v i x
  let protect (v : Hub I L) := ∃ i b, Arm I L v i b ∧ Beside I L x b
  have one : ∀ ⦃d u⦄, protect d → protect u → d = u := by
    rintro d u ⟨_,_,a,q⟩ ⟨_,_,b,t⟩
    exact h.nearby_unique a b q t
  have sub : ∀ ⦃d⦄, pin d → protect d := by
    rintro d ⟨_,q⟩
    exact ⟨_,_,q,.inl rfl⟩
  have p : Passage I C L e r x ((labels I L x ((singleton x : Finset P)))) ((hubs I L)) ((endOf I L x ((singleton x : Finset P)))) ((lineOf I L x ((singleton x : Finset P)))) (fun _ => True) (fun _ => False) pin protect := by
    refine ⟨h.solo.pier,h.start_active trivial,fun _ _ a b => one (sub a) (sub b),?_,?_,?_,
      fun _ _ z => z.elim,fun _ z => z.elim,fun _ _ _ _ _ _ z => z.elim,?_,?_⟩
    · rintro A a c p ⟨i,g⟩
      exact h.pinned g p.1
    · intro A a p ok
      apply h.solo.pier.safe p.1
      intro s u eq
      have g := (label_of u).1
      rw [eq] at g
      have z : pin a := ⟨_,g⟩
      exact (ok.elim (fun n => n z) (fun n => n (sub z))).elim
    · intro a n s u q
      exact n ⟨_,_,(label_of u).1,q⟩
    · intro A a s p u z
      by_contra no
      exact no (h.solid p (label_of u).1 (h.solo.response p u z no))
    intro a c s g _ bad
    have sx : s.val ≠ x := by
      intro eq
      apply g.ne
      apply h.nearby_unique (label_of g.left).1 (label_of g.right).1
      · exact .inl (mem_singleton.mp (label_tag h.solo.root g.left eq))
      exact .inl (mem_singleton.mp (label_tag h.solo.root g.right eq))
    exact (bad (label_free h.solo.root sx g)).elim
  apply p.stop Bike.Stub.flexible
  rintro i j u a b g k (⟨_,_,z⟩|v) (⟨_,_,w⟩|t) <;> try contradiction
  have ab := one v t
  subst b
  exact h.solo.separate g k

end Stand

theorem escape_separated (m : Mesh I) (girth : AtLeast I 8) (s : Socket I C L r)
    (u : Separated I L) (he : e ∈ C) (cut : Edge I e r x) :
    Escape I L e r := by
  by_contra no
  exact (show Stand I C L e r x from ⟨⟨m,girth,s,he,cut,no⟩,u⟩).impossible

theorem answer_separated (m : Mesh I) (girth : AtLeast I 8) (s : Socket I C L r)
    (u : Separated I L) : ∃ A z, Answer I L A r z := by
  obtain ⟨i,ic,q⟩ := Harbor.witness (s.on_ring s.root)
  obtain ⟨x,d⟩ := other m q
  obtain ⟨A,z,h,_⟩ := escape_separated m girth s u ic d
  exact ⟨A,z,h⟩

end
end Gillibert.Harbor
end

section
/-! Incidences at deep vertices whose direct contacts form a matching. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

/-- The opposite endpoint labels the contact, including a direct deep contact. -/
abbrev Slot (I : P → E → Prop) (L : Finset E) :=
    {s : P // ∃ (d : Hub I L) (i : E), Arm I L d i s}

def incidence (I : P → E → Prop) (L : Finset E) (d : Hub I L) (s : Slot I L) : Prop :=
  ∃ i, Arm I L d i s.val

def wire (I : P → E → Prop) (L : Finset E) (d : Hub I L) (s : Slot I L) : E :=
  if h : incidence I L d s then Classical.choose h else Classical.choose (Harbor.witness d.property.1)

abbrev core (I : P → E → Prop) (L : Finset E) (d : Hub I L) : P := d.val

def isCut (I : P → E → Prop) (L : Finset E) (x : P) (s : Slot I L) := s.val = x

def paired (I : P → E → Prop) (L : Finset E) (d : Hub I L) : Prop :=
  ∃ i b, Arm I L d i b ∧ DeepSite I L b

/-- All border sites have two deep neighbors. Only the contacts directly
between deep vertices can lack a terminal. -/
structure Shape (I : P → E → Prop) (L : Finset E) : Prop where
  border : ∀ ⦃b⦄, BorderSite I L b →
    ∃ (a c : Hub I L) (i j : E), Arm I L a i b ∧ Arm I L c j b ∧ a ≠ c
  matching : ∀ ⦃b⦄, DeepSite I L b →
    ∀ ⦃a c i j⦄, Arm I L a i b → Arm I L c j b → a = c

/-- At the opening, both neighboring deep vertices have no direct contact.
Each center has at most one neighboring center incident to the opening
or to a direct deep contact after suppressing border sites. -/
structure Sparse (I : P → E → Prop) (L : Finset E) (x : P) : Prop extends Shape I L where
  far : ∀ ⦃a i⦄, Arm I L a i x → ¬paired I L a
  spare : Bike.Stub.Restricted (incidence I L) (isCut I L x) (paired I L)

structure Frame (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop
    extends Impasse I C L e r x where
  shape : Shape I L

structure Scene (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop
    extends Frame I C L e r x where
  space : Sparse I L x

variable {s l : Slot I L}

omit [Fintype E] in
lemma wire_arm (f : incidence I L d s) : Arm I L d (wire I L d s) s.val := by
  rw [wire,dif_pos f]
  exact Classical.choose_spec f

omit [Fintype E] in
lemma link (f : incidence I L d s) : wire I L d s ∈ L ∧ Edge I (wire I L d s) d.val s.val :=
  ⟨(wire_arm f).mem,(wire_arm f).edge⟩

omit [Fintype E] in
lemma disjoint (h : BorderSite I L b) (d : Hub I L) : d.val ≠ b :=
  fun eq => h.2.2 (eq ▸ d.property.2)

omit [Fintype E] in
lemma across (g : Arm I L d i b) (j : DeepSite I L b) : paired I L d :=
  ⟨i,b,g,j⟩

omit [Fintype E] in
lemma border_of (g : Arm I L d i b) (j : ¬DeepSite I L b) : BorderSite I L b :=
  ⟨on_support g.mem g.edge.right,d.property.2.2 g.mem g.edge,
    fun h => j ⟨on_support g.mem g.edge.right,h⟩⟩

namespace Frame
variable (n : Frame I C L e r x)
include n

lemma x_ne (a : Hub I L) : (core I L) a ≠ x := by
  intro eq
  have z := a.property.2
  change a.val = x at eq
  rw [eq] at z
  exact z.2 (n.sock.sub n.he) n.cut.symm n.sock.root

lemma r_ne (a : Hub I L) : r ≠ (core I L) a :=
  fun h => a.property.2.1 ((show r = a.val from h) ▸ n.sock.root)

lemma away (f : (incidence I L) a s) : (wire I L) a s ≠ e := by
  intro eq
  have d := (link f).2
  rw [eq] at d
  exact (n.cut.ends n.mesh d.left).elim (n.r_ne _).symm (n.x_ne _)

lemma simple (f : (incidence I L) a s) (h : (incidence I L) a l) (eq : (wire I L) a s = (wire I L) a l) : s = l :=
  Subtype.ext (Arm.port (eq ▸ wire_arm f) n.mesh (wire_arm h))

lemma only (v : I a.val i) : ∃ s, (incidence I L) a s ∧ (wire I L) a s = i := by
  obtain ⟨b,t⟩ := other n.mesh v
  have g : Arm I L a i b := ⟨full_edge n.mesh (n.sock.full n.mesh a.property.1 a.property.2.1) v,t⟩
  let s : Slot I L := ⟨b,a,i,g⟩
  have h : (incidence I L) a s := ⟨i,g⟩
  exact ⟨s,h,n.sep (link h).2 t⟩

lemma three (a : Hub I L) : (row (incidence I L) a).card = 3 := by
  have good (s : Slot I L) (h : s ∈ row (incidence I L) a) : (wire I L) a s ∈ row I a.val :=
    (mem_row ..).mpr (link ((mem_row ..).mp h)).2.left
  refine Eq.trans (card_bij (fun s _ => (wire I L) a s) good ?_ ?_)
    (show (row I a.val).card = 3 from n.mesh.three _)
  · intro l b s f z
    exact n.simple ((mem_row ..).mp b) ((mem_row ..).mp f) z
  intro i hi
  obtain ⟨s,u,rfl⟩ := n.only ((mem_row ..).mp hi)
  exact ⟨s,(mem_row ..).mpr u,rfl⟩

lemma border (f : Edge (incidence I L) s a c) : BorderSite I L s.val :=
  border_of (wire_arm f.left) (fun d => f.ne (n.shape.matching d
    (wire_arm f.left) (wire_arm f.right)))

lemma ends (f : Edge (incidence I L) s a c) (g : (incidence I L) h s) : h = a ∨ h = c := by
  have gate : Gate I L a.val a.val s.val c.val ((wire I L) a s) ((wire I L) c s) :=
    ⟨n.border f,(link f.left).2.ne.symm,(link f.left).2,(link f.right).2,
      (link f.left).1,(link f.right).1,a.property.2.1,c.property.2.1,Subtype.val_injective.ne f.ne⟩
  rcases gate.other_edge n.mesh (link g).2.symm h.property.2.1 with eq|eq
  · exact .inl (Arm.same (eq ▸ wire_arm g) n.mesh (wire_arm f.left))
  exact .inr (Arm.same (eq ▸ wire_arm g) n.mesh (wire_arm f.right))

lemma pair (f : Edge (incidence I L) s a c) : tips (incidence I L) s = {a,c} := by
  ext d
  rw [mem_tips,mem_insert,mem_singleton]
  refine ⟨n.ends f,?_⟩
  rintro (rfl|rfl)
  · exact f.left
  exact f.right

lemma two (h : BorderSite I L s.val) : (tips (incidence I L) s).card = 2 := by
  obtain ⟨a,c,i,j,u,v,w⟩ := n.shape.border h
  rw [n.pair (show Edge (incidence I L) s a c from ⟨⟨i,u⟩,⟨j,v⟩,w⟩),card_pair w]

lemma sizes (s : Slot I L) : (tips (incidence I L) s).card = 1 ∨ (tips (incidence I L) s).card = 2 := by
  obtain ⟨a,i,h⟩ := s.property
  by_cases hs : DeepSite I L s.val
  · left
    refine card_eq_one.mpr ⟨a,?_⟩
    ext d
    rw [mem_tips,mem_singleton]
    refine ⟨?_,?_⟩
    · rintro ⟨j,v⟩
      exact n.shape.matching hs v h
    rintro rfl
    exact ⟨i,h⟩
  exact .inr (n.two (border_of h hs))

lemma separate : Separate (incidence I L) := by
  intro s l a c f g
  have m := n.mesh
  have gr := n.girth
  have t := (begin_track m (link f.left).2).extend m gr (link f.right).2.symm
    (Arm.ne (wire_arm f.right) m (wire_arm f.left) f.ne.symm)
  by_contra h
  have b := t.extend m gr (link g.right).2
    (fun eq => h (n.simple f.right g.right eq.symm))
  exact (b.extend m gr (link g.left).2.symm
    (Arm.ne (wire_arm g.left) m (wire_arm g.right) g.ne)).ne rfl

lemma net : Bike.Stub.Net (incidence I L) := ⟨n.three,n.sizes,n.separate⟩

end Frame

end
end Gillibert.Line.Signal.Twin
end

section
/-! Reading the support and retied slots on the projected graph. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Frame
variable (n : Frame I C L e r x)
include n

lemma wires (d : Edge (incidence I L) s a c) (u : (incidence I L) h l) (eq : (wire I L) h l = (wire I L) a s) :
    h = a ∧ l = s := by
  have g := (link u).2
  rw [eq] at g
  rcases other_endpoint n.mesh (link d.left).2 g with ⟨eq1,eq2⟩|⟨eq1,_⟩
  · exact ⟨Subtype.ext eq1,Subtype.ext eq2⟩
  exact False.elim (disjoint (n.border d) _ eq1)

lemma counts (A : Finset E) (a : Hub I L) :
    (Bike.owned (owners (incidence I L) (wire I L) A) a).card = degree I A ((core I L) a) := by
  have eq : (Bike.owned (owners (incidence I L) (wire I L) A) a).image ((wire I L) a) = part I A ((core I L) a) := by
    ext i
    rw [mem_image,mem_part]
    constructor
    · rintro ⟨s,h,rfl⟩
      obtain ⟨u,v⟩ := (mem_filter.mp h).2
      exact ⟨v,(link u).2.left⟩
    rintro ⟨h,i⟩
    obtain ⟨s,u,rfl⟩ := n.only i
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,u,h⟩,rfl⟩
  rw [degree,← eq]
  exact (card_image_of_injOn (fun _ u _ v f =>
    n.simple (mem_filter.mp u).2.1 (mem_filter.mp v).2.1 f)).symm

lemma update (d : Edge (incidence I L) s a c) (A : Finset E) :
    owners (incidence I L) (wire I L) (retie (wire I L) A s a c) = Bike.assign (owners (incidence I L) (wire I L) A) s a := by
  funext u l
  apply propext
  simp only [owners,Bike.assign,retie,mem_insert,mem_erase]
  by_cases ls : l = s
  · subst l
    rw [if_pos rfl]
    constructor
    · rintro ⟨us,h|h⟩
      · exact (n.wires d us h).1
      exact (n.ends d us).resolve_right (fun eq => h.1 (eq ▸ rfl))
    rintro rfl
    exact ⟨d.left,.inl rfl⟩
  rw [if_neg ls]
  constructor
  · rintro ⟨ul,h|h⟩
    · exact (ls (n.wires d ul h).2).elim
    exact ⟨ul,h.2⟩
  rintro ⟨ul,h⟩
  exact ⟨ul,.inr ⟨fun eq => ls (n.wires d.symm ul eq).2,h⟩⟩

lemma revise (d : Edge (incidence I L) s a c) (A : Finset E) :
    (insert ((wire I L) a s) A).erase ((wire I L) c s) = retie (wire I L) A s a c := by
  have ne : (wire I L) c s ≠ (wire I L) a s :=
    fun eq => d.ne.symm (n.wires d d.right eq).1
  exact erase_insert_of_ne ne.symm

lemma gate (d : Edge (incidence I L) s a c) (k : ¬(isCut I L x) s) :
    Gate I L x ((core I L) a) s.val ((core I L) c) ((wire I L) a s) ((wire I L) c s) :=
  ⟨n.border d,k,(link d.left).2,(link d.right).2,
   (link d.left).1,(link d.right).1,a.property.2.1,c.property.2.1,Subtype.val_injective.ne d.ne⟩

lemma twin (d : Edge I i s.val c.val) : (wire I L) c s = i ∧ (incidence I L) c s := by
  obtain ⟨l,v,rfl⟩ := n.only d.right
  have eq := ((link v).2.ends n.mesh d.left).resolve_left d.ne
  have ls : s = l := Subtype.ext eq
  subst l
  exact ⟨rfl,v⟩

lemma split (p : Route I L A e r ((core I L) h)) (d : Edge (incidence I L) s a c) (k : ¬(isCut I L x) s) :
    owners (incidence I L) (wire I L) A a s ↔ ¬owners (incidence I L) (wire I L) A c s := by
  simpa only [owners,d.left,d.right,true_and] using
    n.gate_split p (n.gate d k) (disjoint (n.border d) h).symm

lemma stable (d : Edge (incidence I L) s a c) (A : Finset E) :
    Stable (incidence I L) (wire I L) (retie (wire I L) A s a c) A := by
  intro b i st
  have ne : i ≠ s := by
    rintro rfl
    rw [n.pair d,card_pair d.ne] at st
    omega
  rw [n.update d,Bike.assign,if_neg ne]

lemma swap (p : Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t)) D A a)
    (h : Route I L B e r ((core I L) d))
    (eq : points I B = insert ((core I L) d) ((points I A).erase ((core I L) a)))
    (out : d ∉ active I (core I L) A) (f : Stable (incidence I L) (wire I L) B A) :
    Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t)) D B d := by
  apply p.move _ _ f
  · have xeq : x ∈ points I B ↔ x ∈ points I A := by
      rw [eq,mem_insert,mem_erase]
      simp [(n.x_ne d).symm,(n.x_ne a).symm]
    exact ⟨h,(propext xeq.symm) ▸ p.1.1.2⟩
  rw [exchange_active Subtype.val_injective eq,active_exchange (at_active.mpr p.route.path.right) out]

end Frame

end
end Gillibert.Line.Signal.Twin
end

section
/-! Recovering an absent center at an exposed border contact. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Frame
variable (n : Frame I C L e r x)
include n

lemma regain (p : Route I L A e r s.val) (as : (incidence I L) a s)
    (bo : BorderSite I L s.val) (act : (core I L) a ∈ points I A)
    (xx : x ∈ points I A) (nd : ¬(isCut I L x) s) :
    ∃ c, Edge (incidence I L) s a c ∧ (core I L) c ∉ points I A := by
  obtain ⟨i,il,y,q,out⟩ := n.blocked p bo nd
  have d := (n.missing p (on_support il q.right) out).resolve_left
    (by rintro rfl; exact out xx)
  let c : Hub I L := ⟨y,d⟩
  have t := n.twin (s:=s) (c:=c) q
  exact ⟨c,⟨as,t.2,by rintro rfl; exact out act⟩,out⟩

lemma through (p : Route I L A e r s.val) (as : (incidence I L) a s)
    (miss : (wire I L) a s ∉ A) (act : (core I L) a ∈ points I A)
    (xx : x ∈ points I A) (safe : ¬(paired I L) a) :
    ∃ l, l ≠ s ∧ owners (incidence I L) (wire I L) A a l ∧
      ((isCut I L x) l ∨ ∃ d, Edge (incidence I L) l a d ∧ (core I L) d ∉ points I A ∧
        Route I L (retie (wire I L) (insert ((wire I L) a s) A) l d a) e r ((core I L) d) ∧
        points I (retie (wire I L) (insert ((wire I L) a s) A) l d a) = insert ((core I L) d) (points I A)) := by
  obtain ⟨u,v⟩ := link as
  obtain ⟨i,ia,w,b,pb,pts⟩ := n.spin p u miss v.symm act (n.away as)
  obtain ⟨l,al,rfl⟩ := n.only b.left
  have ls : l ≠ s := by rintro rfl;exact miss ia
  have eq := ((link al).2.ends n.mesh b.right).resolve_left b.ne.symm
  subst w
  refine ⟨l,ls,⟨al,ia⟩,?_⟩
  by_cases lo : (isCut I L x) l
  · exact .inl lo
  right
  have reg := border_of (wire_arm al) (fun d => safe (across (wire_arm al) d))
  obtain ⟨d,f,out⟩ := n.regain pb al reg (pts ▸ act) (pts ▸ xx) lo
  obtain ⟨jl,j⟩ := link f.right
  obtain ⟨h,hs⟩ := n.attach pb jl j.symm out
  rw [pts] at out hs
  exact ⟨d,f,out,h,hs⟩

lemma double (p : (Admitted I L e r x (core I L) ((fun t : Prop => t))) A a) (f : (incidence I L) c s) (h : (isCut I L x) s) : (wire I L) c s ∈ A := by
  have two := p.1.path.two (show x ∈ points I A from p.2)
    n.cut.ne.symm (n.x_ne a).symm
  have h' := (link f).2.right
  rw [show s.val = x from h] at h'
  exact (gap_unique n.mesh two p.1.gap n.cut.right h').resolve_left (n.away f)

lemma board (p : (Admitted I L e r x (core I L) ((fun t : Prop => t))) A a) :
    Bike.Stub.Board (incidence I L) (isCut I L x) (active I (core I L) A) (owners (incidence I L) (wire I L) A) a := by
  refine ⟨at_active.mpr p.1.path.right,fun _ _ h => h.1,
    fun _ _ u h => ⟨u,n.double p u h⟩,fun _ _ _ d h => n.split p.1 d h,?_⟩
  intro u
  rw [n.counts]
  by_cases ua : u = a
  · subst u
    rw [if_pos rfl,p.1.path.last]
  rw [if_neg ua]
  by_cases h : u ∈ active I (core I L) A
  · rw [if_pos h]
    exact p.1.path.two (at_active.mp h) (n.r_ne u).symm (Subtype.val_injective.ne ua)
  rw [if_neg h]
  exact absent (fun m => h (at_active.mpr m))

end Frame

namespace Scene
variable (n : Scene I C L e r x)
include n

lemma first : ∃ A a, (Admitted I L e r x (core I L) ((fun t : Prop => t))) A a := by
  obtain ⟨u,c,i,j,g,h,ne⟩ := n.space.border n.is_border
  let s : Slot I L := ⟨x,u,i,g⟩
  have d : Edge (incidence I L) s u c := ⟨⟨i,g⟩,⟨j,h⟩,ne⟩
  have p := n.start.1
  obtain ⟨a,ao,miss⟩ : ∃ a, (incidence I L) a s ∧ (wire I L) a s ∉ C.erase e := by
    by_cases q : (wire I L) u s ∈ C.erase e
    · exact ⟨c,d.right,fun b => d.ne
        (n.wires d.symm d.left (at_leaf p.path.last b (link d.right).2.right
          q (link d.left).2.right)).1⟩
    exact ⟨u,d.left,q⟩
  by_cases act : (core I L) a ∈ points I (C.erase e)
  · obtain ⟨l,diff,_,v⟩ := n.through (s:=s) p ao miss act p.path.right
      (n.space.far (wire_arm ao))
    obtain ⟨w,_,_,ready,pts⟩ := v.resolve_left (fun m => diff (Subtype.ext m))
    exact ⟨_,w,ready,pts.symm ▸ mem_insert_of_mem p.path.right⟩
  obtain ⟨q,pts⟩ := n.attach p (link ao).1 (link ao).2.symm act
  exact ⟨_,a,q,pts.symm ▸ mem_insert_of_mem p.path.right⟩

end Scene

end
end Gillibert.Line.Signal.Twin
end

section
/-! At a maximal support every tip already uses any direct deep contact. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Scene
variable (n : Scene I C L e r x)
include n

omit n in
lemma no_growth (p : Largest I L e r x (core I L) (fun t => t) A a)
    (u : Route I L B e r ((core I L) c)) (away : (core I L) c ∉ points I A)
    (eq : points I B = insert ((core I L) c) (points I A)) : False := by
  have b : (Admitted I L e r x (core I L) ((fun t : Prop => t))) B c :=
    ⟨u,show x ∈ points I B from eq.symm ▸ mem_insert_of_mem p.1.2⟩
  have sub : active I (core I L) A ⊆ active I (core I L) B := by
    intro w h
    exact at_active.mpr (eq.symm ▸ mem_insert_of_mem (at_active.mp h))
  have same := eq_of_subset_of_card_le sub (p.2 b)
  exact away (at_active.mp (same.symm ▸ (at_active.mpr u.path.right :
    c ∈ active I (core I L) B)))

lemma uses_direct (p : Largest I L e r x (core I L) (fun t => t) A a)
    (arm : Arm I L a i b) (dep : DeepSite I L b) : i ∈ A := by
  by_contra miss
  let c : Hub I L := ⟨b,dep⟩
  have v : Arm I L c i a.val := ⟨arm.mem,arm.edge.symm⟩
  by_cases act : b ∈ points I A
  · have ne : i ≠ e := by
      intro eq
      subst i
      exact (n.cut.ends n.mesh arm.edge.left).elim (n.r_ne _).symm (n.x_ne _)
    obtain ⟨j,ja,w,f,q,pts⟩ := n.spin p.1.1 arm.mem miss arm.edge act ne
    obtain ⟨s,u,rfl⟩ := n.only (a:=c) f.left
    have eq := ((link u).2.ends n.mesh f.right).resolve_left f.ne.symm
    subst w

    have reg : BorderSite I L s.val := by
      apply border_of (wire_arm u)
      intro d
      have g : Arm I L ⟨s.val,d⟩ ((wire I L) c s) b := ⟨(link u).1,(link u).2.symm⟩
      have ab : s.val = a.val := congrArg Subtype.val (n.space.matching dep g arm)
      have t := (link u).2
      rw [ab] at t
      exact miss ((n.sep t v.edge) ▸ ja)
    have nd : ¬(isCut I L x) s := by
      intro cut
      have f := wire_arm u
      rw [show s.val = x from cut] at f
      exact n.space.far f (across v a.property)
    obtain ⟨d,k,out⟩ := n.regain q u reg (pts ▸ act) (pts ▸ p.1.2) nd
    obtain ⟨z,h⟩ := n.attach q (link k.right).1 (link k.right).2.symm out
    rw [pts] at out h
    exact no_growth p z out h
  obtain ⟨q,h⟩ := n.attach p.1.1 arm.mem arm.edge act
  exact no_growth p (c:=c) q act h

lemma solitary (p : Largest I L e r x (core I L) (fun t => t) A a)
    (u : (incidence I L) a s) (one : (tips (incidence I L) s).card = 1) : (wire I L) a s ∈ A := by
  apply n.uses_direct p (wire_arm u)
  by_contra no
  have two := n.two (border_of (wire_arm u) no)
  omega

lemma safe (p : Largest I L e r x (core I L) (fun t => t) A a) :
    can_trim I L A ((core I L) a) := by
  intro i t m f
  have u : Arm I L a i t := ⟨m,f⟩
  by_cases tt : DeepSite I L t
  · exact on_support (n.uses_direct p u tt) f.right
  by_cases tx : t = x
  · exact tx.symm ▸ (show x ∈ points I A from p.1.2)
  exact n.present p.1.1 (border_of u tt) tx

end Scene

end
end Gillibert.Line.Signal.Twin
end

section
/-! Moving the free tip across an ordinary border label. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Scene
variable (n : Scene I C L e r x)
include n

lemma roll (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a)
    (d : Edge (incidence I L) s a c) (miss : (wire I L) a s ∉ A) :
    (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D (retie (wire I L) A s a c) c ∧
    points I (retie (wire I L) A s a c) = points I A := by
  have nd : ¬(isCut I L x) s := fun h => miss (n.double p.1.1 d.left h)
  obtain ⟨q,pts⟩ := n.gate_spin p.route (n.gate d nd) miss
  rw [n.revise d] at q pts
  refine ⟨p.move ⟨q,by rw [pts];exact p.1.1.2⟩ ?_ (n.stable d A),pts⟩
  unfold active
  rw [pts]

lemma trade (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a)
    (d : Edge (incidence I L) s a c) (own : (wire I L) a s ∈ A)
    (out : (core I L) c ∉ points I A) :
    (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D (retie (wire I L) A s c a) c ∧
    points I (retie (wire I L) A s c a) = insert ((core I L) c) ((points I A).erase ((core I L) a)) := by
  obtain ⟨b,pts⟩ := n.shrink p.route (n.safe p.1) own (link d.left).2
  obtain ⟨u,v⟩ := link d.right
  obtain ⟨h,hs⟩ := n.attach b u v.symm (fun x => out (points_mono I (erase_subset _ _) x))
  rw [pts] at hs
  exact ⟨n.swap p h hs (fun z => out (at_active.mp z)) (n.stable d.symm A),hs⟩

lemma via (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a)
    (ed : Edge (incidence I L) s a c) (turn : owners (incidence I L) (wire I L) A a s)
    (act : c ∈ active I (core I L) A) (nd : ¬(isCut I L x) s) (ok : ¬(paired I L) c) :
    ∃ l, l ≠ s ∧ owners (incidence I L) (wire I L) A c l ∧
      ((isCut I L x) l ∨ ∃ d, Edge (incidence I L) l c d ∧ d ∉ active I (core I L) A ∧
        (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D (retie (wire I L) (retie (wire I L) A s c a) l d c) d ∧
        points I (retie (wire I L) (retie (wire I L) A s c a) l d c) =
          insert ((core I L) d) ((points I A).erase ((core I L) a))) := by
  obtain ⟨b,pts⟩ := n.shrink p.route (n.safe p.1) turn.2 (link ed.left).2
  have miss : (wire I L) c s ∉ A.erase ((wire I L) a s) := fun h =>
    (n.split p.route ed nd).mp turn ⟨ed.right,mem_of_mem_erase h⟩
  have ca : (core I L) c ∈ points I (A.erase ((wire I L) a s)) := by
    rw [pts]
    exact mem_erase.mpr ⟨Subtype.val_injective.ne ed.ne.symm,at_active.mp act⟩
  have xx : x ∈ points I (A.erase ((wire I L) a s)) := by
    rw [pts]
    exact mem_erase.mpr ⟨(n.x_ne a).symm,p.1.1.2⟩
  obtain ⟨l,ls,cl,alt⟩ := n.through b ed.right miss ca xx ok
  refine ⟨l,ls,⟨cl.1,mem_of_mem_erase cl.2⟩,?_⟩
  rcases alt with lo|⟨d,f,no,h,hs⟩
  · exact .inl lo
  have da : d ≠ a := by
    rintro rfl
    exact ls (n.separate f ed.symm)
  rw [pts] at no hs
  have out : d ∉ active I (core I L) A :=
    fun u => no (mem_erase.mpr ⟨Subtype.val_injective.ne da,at_active.mp u⟩)
  have k := n.swap p h hs out ((n.stable f.symm _).trans (n.stable ed.symm _))
  exact .inr ⟨d,f,out,k,hs⟩

end Scene

end
end Gillibert.Line.Signal.Twin
end

section
/-! The vacancy game on a partial subdivision with isolated direct contacts. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Scene
variable (n : Scene I C L e r x)
include n

lemma play (f : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D D q) : Bike.Stub.Play (incidence I L) (isCut I L x) ((From I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D) := by
  constructor
  · exact ⟨_,_,q,D,f,rfl,rfl⟩
  · rintro _ _ _ ⟨_,p,rfl,rfl⟩
    exact n.board p.1.1
  rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d miss
  obtain ⟨u,pts⟩ := n.roll p d (fun i => miss ⟨d.left,i⟩)
  exact ⟨_,u,by unfold active;rw [pts],(n.update d A).symm⟩

lemma rules (f : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D D q) :
    Bike.Stub.Rules (incidence I L) (isCut I L x) ((From I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D) (fun _ => False) (paired I L) := by
  refine ⟨n.play f,fun _ _ h => h.elim,fun _ _ _ _ _ h => h.elim,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d own out _
    have gap : (core I L) c ∉ points I A := fun u => out (at_active.mpr u)
    obtain ⟨u,pts⟩ := n.trade p d own.2 gap
    exact ⟨_,u,(exchange_active Subtype.val_injective pts).symm,(n.update d.symm A).symm⟩
  · rintro _ _ a s c ⟨A,p,rfl,rfl⟩ d own nd act _ ok _
    obtain ⟨l,ls,cl,alt⟩ := n.via p d own act nd ok
    refine ⟨l,ls,cl,?_⟩
    rcases alt with lo|⟨u,ed,out,k,pts⟩
    · exact .inl lo
    exact .inr ⟨u,ed,out,_,k,(exchange_active Subtype.val_injective pts).symm,
      ((n.update ed.symm _).trans (congrArg (fun M => Bike.assign M l u)
        (n.update d.symm A))).symm⟩
  · intro s l h k
    exact Subtype.ext (Eq.trans h (Eq.symm k))
  · intro s h
    exact n.two ((show s.val = x from h).symm ▸ n.is_border)
  · rintro _ _ _ _ _ _ _ _ ⟨_,p,rfl,rfl⟩ ⟨_,u,rfl,rfl⟩ h
    exact (p.2 h).trans (u.2 h).symm
  rintro _ _ _ _ ⟨_,p,rfl,rfl⟩ d h
  exact ⟨d,n.solitary p.1 d h⟩

end Scene

end
end Gillibert.Line.Signal.Twin
end

section
/-! The terminal path when direct contacts form a sparse matching. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}
variable {s l : Slot I L}

namespace Scene
variable (n : Scene I C L e r x)
include n

theorem impossible : False := by
  obtain ⟨D,a,h⟩ := choose_launch (incidence I L) (wire I L) n.first
  obtain ⟨_,_,_,⟨A,p,rfl,rfl⟩,sw⟩ := Bike.Stub.flexible _ _ _ _ _ _ _
    n.net n.space.spare (n.rules h)
  obtain ⟨R,H,ring,pair,no,tip,nH,split,use,free,_⟩ := sw
  let J := fun d i => (incidence I L) d i ∧ i ∈ R
  have tpair (i) (ir : i ∈ R) : (tips J i).card = 2 := by
    have same : tips J i = tips (incidence I L) i := by ext; simp [mem_tips,J,ir]
    rw [same,pair i ir]
  have lift {b c s} (g : Edge J s b c) : Edge (incidence I L) s b c := ⟨g.left.1,g.right.1,g.ne⟩
  have deg : ∀ a, part J R a = part (incidence I L) R a := by
    intro a
    ext i
    simp [J,mem_part,and_comm]
  have pts : points J R = points (incidence I L) R := by simp only [points,deg]
  have ring' : Ring J R := by
    constructor
    · intro f u b h c k
      rw [pts] at h k
      exact ring.link f (fun i z p q m l => u i z p q ⟨m,z⟩ ⟨l,z⟩) b h c k
    intro a
    simpa only [degree,deg] using ring.flat a
  have m : MovesOn I r J R H (core I L) (wire I L) ((Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D) := by
    refine ⟨n.mesh,tpair,Subtype.val_injective,n.r_ne,
      fun _ _ h => (link h.1).2.left,?_,
      fun _ _ p => p.route.path,?_,?_⟩
    · intro b i c j u v eq
      obtain ⟨_,d⟩ := another_at (pair _ v.2) v.1
      exact (n.wires d u.1 eq).2
    · intro B b c s q sr d own
      have miss : (wire I L) b s ∉ B := fun h =>
        (n.split q.route (lift d) (no s sr)).mp ⟨d.left.1,h⟩ ⟨d.right.1,own⟩
      obtain ⟨b,pts⟩ := n.roll q (lift d) miss
      exact ⟨_,b,subset_insert _ _,pts⟩
    intro B b c s q _ _ d own out
    obtain ⟨b,pts⟩ := n.trade q (lift d) own out
    exact ⟨_,b,subset_insert _ _,pts.le.trans (insert_subset_insert _ (erase_subset _ _))⟩
  rw [← pts] at tip free
  exact m.no_sweep p ring' tip nH (fun i h u v d => split i h u v (lift d))
    (fun _ s _ u g => (use _ s _ u g.1).2)
    (fun _ c u t w => free _ c u t (at_active.mpr w))

end Scene

theorem escape_sparse (m : Mesh I) (gr : AtLeast I 8) (s : Socket I C L r)
    (u : Sparse I L x) (he : e ∈ C) (cut : Edge I e r x) :
    Escape I L e r := by
  by_contra no
  exact (show Scene I C L e r x from ⟨⟨⟨m,gr,s,he,cut,no⟩,u.toShape⟩,u⟩).impossible

theorem answer_sparse (m : Mesh I) (gr : AtLeast I 8) (s : Socket I C L r)
    (u : ∃ i ∈ C, ∃ x, Edge I i r x ∧ Sparse I L x) :
    ∃ B z, Answer I L B r z := by
  obtain ⟨i,ic,x,k,h⟩ := u
  obtain ⟨A,z,p,_⟩ := escape_sparse m gr s h ic k
  exact ⟨A,z,p⟩

end
end Gillibert.Line.Signal.Twin
end

section
/-! Direct partners and the two contacts at the opening. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

/-- Every deep point has exactly one direct deep contact. -/
structure Complete (I : P → E → Prop) (L : Finset E) : Prop extends Shape I L where
  pairedAt : ∀ a, paired I L a

structure Perfect (I : P → E → Prop) (C L : Finset E) (e : E) (r x : P) : Prop
    extends Frame I C L e r x where
  full : ∀ a, paired I L a

def adjacent (I : P → E → Prop) (L : Finset E) (a c : Hub I L) :=
  ∃ i, Arm I L a i c.val

def mate (I : P → E → Prop) (L : Finset E) (a : Hub I L) : Hub I L :=
  if h : ∃ c, adjacent I L a c then Classical.choose h else a

def joint (I : P → E → Prop) (L : Finset E) (a : Hub I L) : E :=
  if h : adjacent I L a (mate I L a) then Classical.choose h
  else Classical.choose (Harbor.witness a.property.1)

def Marked (I : P → E → Prop) (L : Finset E) (x : P) (a : Hub I L) :=
  ∃ i, Arm I L a i x

def Locked (I : P → E → Prop) (L : Finset E) (x : P) (a : Hub I L) :=
  Marked I L x a ∨ Marked I L x (mate I L a)

def Regular (I : P → E → Prop) (L : Finset E) (x : P) (s : Slot I L) :=
  BorderSite I L s.val ∧ ¬isCut I L x s

def Ready (I : P → E → Prop) (L : Finset E) (e : E) (r x : P) (A : Finset E)
    (a : Hub I L) :=
  Route I L A e r a.val ∧ x ∉ points I A ∧ ∀ c, Locked I L x c → joint I L c ∈ A

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma joined (a : Hub I L) : Arm I L a ((joint I L) a) ((mate I L) a).val := by
  obtain ⟨i,b,h,d⟩ := n.full a
  have v : ∃ c, adjacent I L a c := ⟨⟨b,d⟩,i,h⟩
  have w : adjacent I L a ((mate I L) a) := by
    rw [mate,dif_pos v]
    exact Classical.choose_spec v
  rw [joint,dif_pos w]
  exact Classical.choose_spec w

def partner (a : Hub I L) : Slot I L := ⟨((mate I L) a).val,a,(joint I L) a,n.joined a⟩

lemma mate_of (g : Arm I L a i c.val) : c = (mate I L) a :=
  n.shape.matching a.property (show Arm I L c i a.val from ⟨g.mem,g.edge.symm⟩)
    (show Arm I L ((mate I L) a) ((joint I L) a) a.val from ⟨(n.joined a).mem,(n.joined a).edge.symm⟩)

lemma mate_mate (a : Hub I L) : (mate I L) ((mate I L) a) = a :=
  (n.mate_of (a:=(mate I L) a) (c:=a) ⟨(n.joined a).mem,(n.joined a).edge.symm⟩).symm

lemma joint_mate (a : Hub I L) : (joint I L) ((mate I L) a) = (joint I L) a := by
  have g := (n.joined ((mate I L) a)).edge
  rw [n.mate_mate] at g
  exact n.sep g (n.joined a).edge.symm

lemma mate_ne (a : Hub I L) : a ≠ (mate I L) a :=
  fun eq => (n.joined a).edge.ne (congrArg Subtype.val eq)

lemma locked_mate (a : Hub I L) : (Locked I L x) ((mate I L) a) ↔ (Locked I L x) a := by
  unfold Locked
  rw [n.mate_mate,or_comm]

lemma partner_edge (a : Hub I L) : (incidence I L) a (n.partner a) := ⟨_,n.joined a⟩

lemma wire_joint (a : Hub I L) : (wire I L) a (n.partner a) = (joint I L) a :=
  n.sep (wire_arm (n.partner_edge a)).edge (n.joined a).edge

lemma single (a : Hub I L) : (tips (incidence I L) (n.partner a)).card = 1 := by
  refine card_eq_one.mpr ⟨a,?_⟩
  ext d
  rw [mem_tips,mem_singleton]
  refine ⟨fun g => n.shape.matching ((mate I L) a).property (wire_arm g) (n.joined a),?_⟩
  rintro rfl
  exact n.partner_edge _

lemma other_border (g : (incidence I L) a s) (ne : s ≠ n.partner a) : BorderSite I L s.val := by
  apply border_of (wire_arm g)
  intro d
  exact ne (Subtype.ext (congrArg (fun q : Hub I L => q.val)
    (n.mate_of (c:=⟨s.val,d⟩) (wire_arm g))))

lemma x_slot : ∃ s : Slot I L, (isCut I L x) s := by
  obtain ⟨a,c,i,j,g,_⟩ := n.shape.border n.is_border
  exact ⟨⟨x,a,i,g⟩,rfl⟩

lemma mark_size : (univ.filter (Marked I L x)).card = 2 := by
  obtain ⟨s,hs⟩ := n.x_slot
  have eq : univ.filter (Marked I L x) = tips (incidence I L) s := by
    ext d
    rw [mem_tips,mem_filter,and_iff_right (mem_univ _)]
    unfold incidence
    rw [show s.val = x from hs]
    rfl
  rw [eq]
  exact n.two ((show s.val = x from hs).symm ▸ n.is_border)

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! A regular slot cannot connect two centers belonging to the fixed direct pairs. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma joint_wire_ne (g : (incidence I L) a s) (b : BorderSite I L s.val) : (wire I L) a s ≠ (joint I L) a := by
  intro eq
  have v := (link g).2
  rw [eq] at v
  exact disjoint b ((mate I L) a) ((v.ends n.mesh (n.joined a).edge.right).resolve_left
    (n.joined a).edge.ne.symm)

lemma joint_cut_ne (h : Arm I L a i x) : i ≠ (joint I L) a := by
  intro eq
  subst i
  exact n.x_ne ((mate I L) a) ((h.edge.ends n.mesh (n.joined a).edge.right).resolve_left
    (n.joined a).edge.ne.symm)

lemma locked_track (g : (incidence I L) a s) (r₁ : (Regular I L x) s) (k : (Locked I L x) a) :
    Track I 3 x s.val ((wire I L) a s) := by
  rcases k with ⟨i,t⟩|⟨i,t⟩
  · have ne : (wire I L) a s ≠ i := fun eq => r₁.2
      ((t.edge.ends n.mesh (eq ▸ (link g).2.right)).resolve_left (link g).2.ne.symm)
    exact ((begin_track n.mesh t.edge.symm).extend n.mesh n.girth (link g).2 ne).more
      (by decide)
  have f := (begin_track n.mesh t.edge.symm).extend n.mesh n.girth
    (n.joined a).edge.symm (fun eq => n.joint_cut_ne t (eq.symm.trans (n.joint_mate a).symm))
  exact f.extend n.mesh n.girth (link g).2 (n.joint_wire_ne g r₁.1)

lemma apart (d : Edge (incidence I L) s a c) (k : (Locked I L x) a) (r₁ : (Regular I L x) s) : ¬(Locked I L x) c := by
  have t := (n.locked_track d.left r₁ k).extend n.mesh n.girth (link d.right).2.symm
    (Arm.ne (wire_arm d.right) n.mesh (wire_arm d.left) d.ne.symm)
  rintro (⟨i,f⟩|⟨i,f⟩)
  · refine (t.far n.mesh n.girth ?_ f.edge) rfl
    intro h
    exact ((link d.right).2.ends n.mesh h).elim
      (n.x_ne c).symm (fun eq => r₁.2 eq.symm)
  have w := t.extend n.mesh n.girth (n.joined c).edge (n.joint_wire_ne d.right r₁.1).symm
  refine (w.far n.mesh n.girth ?_ f.edge) rfl
  intro h
  exact ((n.joined c).edge.ends n.mesh h).elim (n.x_ne c).symm (n.x_ne ((mate I L) c)).symm

lemma row_regular (a : Hub I L) : ∃ s, (incidence I L) a s ∧ (Regular I L x) s := by
  obtain ⟨z,hz⟩ := n.x_slot
  by_contra no
  have sub : row (incidence I L) a ⊆ {n.partner a,z} := by
    intro i hi
    rw [mem_insert,mem_singleton]
    by_cases h : i = n.partner a
    · exact .inl h
    right
    have g := (mem_row ..).mp hi
    have nd : (isCut I L x) i := by_contradiction fun v => no ⟨i,g,n.other_border g h,v⟩
    exact Subtype.ext (Eq.trans nd (Eq.symm hz))
  have b := (card_le_card sub).trans (card_insert_le _ _)
  rw [n.three,card_singleton] at b
  omega

lemma ordinary_neighbor (h : (Locked I L x) a) : ∃ c s, Edge (incidence I L) s a c ∧ (Regular I L x) s ∧ ¬(Locked I L x) c := by
  obtain ⟨s,g,r₁⟩ := n.row_regular a
  obtain ⟨c,d⟩ := another_at (n.two r₁.1) g
  exact ⟨c,s,d,r₁,n.apart d h r₁⟩

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Summing the signed unused contacts on an arbitrary shore. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

def shore (I : P → E → Prop) (L : Finset E) (x : P) (S : Finset (Hub I L)) :=
  univ.filter fun s => Regular I L x s ∧
    ∃ a ∈ S, ∃ c ∉ S, Edge (incidence I L) s a c

def enters (I : P → E → Prop) (L : Finset E) (x : P) (S : Finset (Hub I L)) (A : Finset E) :=
  (shore I L x S).filter fun s => ∃ a ∈ S, owners (incidence I L) (wire I L) A a s

def arrow (I : P → E → Prop) (L : Finset E) (x : P) (A : Finset E)
    (a : Hub I L) (s : Slot I L) : ℤ :=
  if incidence I L a s ∧ Regular I L x s then if wire I L a s ∈ A then -1 else 1 else 0

def toll (I : P → E → Prop) (L : Finset E) (x : P) (A : Finset E) (a : Hub I L) : ℤ :=
  ∑ s, arrow I L x A a s

def Closed (I : P → E → Prop) (L : Finset E) (x : P) (S : Finset (Hub I L)) :=
  ∀ a ∈ S, ¬Locked I L x a → mate I L a ∈ S

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma shore_edge (b : (Regular I L x) s) (d : Edge (incidence I L) s a c) :
    s ∈ (shore I L x) S ↔ (a ∈ S ∧ c ∉ S) ∨ (c ∈ S ∧ a ∉ S) := by
  constructor
  · intro h
    obtain ⟨_,u,f,v,g,z⟩ := (mem_filter.mp h).2
    rcases n.ends d z.left with rfl|rfl <;> rcases n.ends d z.right with rfl|rfl <;>
      first | exact .inl ⟨f,g⟩ | exact .inr ⟨f,g⟩ | exact (g f).elim
  rintro (⟨f,g⟩|⟨f,g⟩)
  · exact mem_filter.mpr ⟨mem_univ _,b,a,f,c,g,d⟩
  exact mem_filter.mpr ⟨mem_univ _,b,c,f,a,g,d.symm⟩

lemma enters_edge (b : (Regular I L x) s) (d : Edge (incidence I L) s a c) (u : a ∈ S) (v : c ∉ S) :
    s ∈ (enters I L x) S A ↔ (wire I L) a s ∈ A := by
  rw [enters,mem_filter]
  constructor
  · rintro ⟨_,p,h,k,q⟩
    exact (n.ends d k).elim (fun eq => eq ▸ q) (fun eq => (v (eq ▸ h)).elim)
  intro w
  exact ⟨(n.shore_edge b d).mpr (.inl ⟨u,v⟩),_,u,d.left,w⟩

lemma flow_on (d : Edge (incidence I L) s a c) (b : (Regular I L x) s) (A : Finset E) (S : Finset (Hub I L)) :
    ∑ y ∈ S, (arrow I L x) A y s =
      (if a ∈ S then if (wire I L) a s ∈ A then -1 else 1 else 0) +
      (if c ∈ S then if (wire I L) c s ∈ A then -1 else 1 else 0) := by
  let f (z : Hub I L) (i : ℤ) := if z ∈ S then i else 0
  have eq : ∑ y ∈ S, (arrow I L x) A y s = ∑ y ∈ ({a,c} : Finset (Hub I L)), f y ((arrow I L x) A y s) := by
    have q : ∑ y ∈ S, (arrow I L x) A y s = ∑ y, f y ((arrow I L x) A y s) := by
      simp only [f,← sum_filter]
      simp
    rw [q]
    symm
    apply sum_subset (subset_univ _)
    intro z _ h
    have nz : ¬(incidence I L) z s := by
      intro k
      exact h (by rw [mem_insert,mem_singleton]; exact n.ends d k)
    simp [arrow,nz,f]
  rw [eq,sum_pair d.ne]
  simp [f,arrow,d.left,d.right,b]

lemma slot_flux (h : Route I L A e r ((core I L) q)) (s : Slot I L) (S : Finset (Hub I L)) :
    ∑ y ∈ S, (arrow I L x) A y s =
      (if s ∈ (shore I L x) S then 1 else 0) - 2 * (if s ∈ (enters I L x) S A then 1 else 0) := by
  by_cases b : (Regular I L x) s
  · obtain ⟨a,i,t⟩ := s.property
    obtain ⟨c,d⟩ := another_at (n.two b.1) (show (incidence I L) a s from ⟨i,t⟩)
    have split : (wire I L) a s ∈ A ↔ (wire I L) c s ∉ A := by
      simpa only [owners,d.left,d.right,true_and] using n.split h d b.2
    rw [n.flow_on d b]
    by_cases u : a ∈ S <;> by_cases v : c ∈ S
    · have off : s ∉ (shore I L x) S := by rw [n.shore_edge b d];simp [u,v]
      have o : s ∉ (enters I L x) S A := fun k => off (mem_filter.mp k).1
      by_cases z : (wire I L) c s ∈ A <;> simp [u,v,split,z,off,o]
    · simp only [n.enters_edge b d u v,n.shore_edge b d]
      by_cases z : (wire I L) a s ∈ A <;> simp [u,v,z]
    · simp only [n.enters_edge b d.symm v u,n.shore_edge b d]
      by_cases z : (wire I L) c s ∈ A <;> simp [u,v,z]
    have off : s ∉ (shore I L x) S := by rw [n.shore_edge b d];simp [u,v]
    have o : s ∉ (enters I L x) S A := fun k => off (mem_filter.mp k).1
    simp [u,v,off,o]
  have off : s ∉ (shore I L x) S := fun k => b (mem_filter.mp k).2.1
  have o : s ∉ (enters I L x) S A := fun k => off (mem_filter.mp k).1
  simp [off,o,arrow,b]

lemma flux (h : Route I L A e r ((core I L) q)) (S : Finset (Hub I L)) :
    ∑ a ∈ S, (toll I L x) A a = (((shore I L x) S).card : ℤ) - 2 * ((enters I L x) S A).card := by
  unfold toll
  rw [sum_comm]
  simp_rw [n.slot_flux h]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,← sum_filter]
  simp

lemma total (h : Route I L A e r ((core I L) q)) : ∑ a, (toll I L x) A a = 0 := by
  rw [n.flux h]
  simp [enters,shore]

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Computing the local flux from the path degree and the direct contact. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma rate_at (f : x ∉ points I A ∨ ¬(Marked I L x) a) (cut : (isCut I L x) l) (s : Slot I L) :
    (arrow I L x) A a s = (if (incidence I L) a s then 1 else 0) - 2 * (if owners (incidence I L) (wire I L) A a s then 1 else 0)
      - (if s = n.partner a then (if (joint I L) a ∈ A then -1 else 1) else 0)
      - (if s = l then (if (Marked I L x) a then 1 else 0) else 0) := by
  by_cases sp : s = n.partner a
  · subst s
    have nd : n.partner a ≠ l :=
      fun q => n.x_ne ((mate I L) a) ((congrArg Subtype.val q).trans cut)
    have no : ¬(Regular I L x) (n.partner a) := fun h => h.1.2.2 ((mate I L) a).property.2
    by_cases q : (joint I L) a ∈ A <;>
      simp [arrow,no,nd,owners,n.partner_edge,n.wire_joint,q]
  by_cases sl : s = l
  · subst s
    have m : (incidence I L) a l ↔ (Marked I L x) a := by
      unfold incidence
      rw [show l.val = x from cut]
      rfl
    have off : ¬owners (incidence I L) (wire I L) A a l := by
      rintro ⟨u,b⟩
      rcases f with f|f
      · exact f ((show l.val = x from cut) ▸ on_support b (link u).2.right)
      exact f (m.mp u)
    have no : ¬(Regular I L x) l := fun h => h.2 cut
    simp [arrow,no,off,sp,m]
  have nd : ¬(isCut I L x) s := fun d => sl (Subtype.ext (Eq.trans d (Eq.symm cut)))
  by_cases u : (incidence I L) a s
  · have g : (Regular I L x) s := ⟨n.other_border u sp,nd⟩
    by_cases h : (wire I L) a s ∈ A <;> simp [arrow,owners,u,g,sp,sl,h]
  simp [arrow,owners,u,sp,sl]

lemma rate (f : x ∉ points I A ∨ ¬(Marked I L x) a) :
    (toll I L x) A a = 3 - 2 * degree I A ((core I L) a) - (if (joint I L) a ∈ A then -1 else 1)
      - (if (Marked I L x) a then 1 else 0) := by
  obtain ⟨l,h⟩ := n.x_slot
  unfold toll
  simp_rw [n.rate_at f h]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,
    sum_ite_eq',sum_ite_eq',← sum_filter,← sum_filter]
  have active := n.counts A a
  change (univ.filter (fun s => owners (incidence I L) (wire I L) A a s)).card = degree I A ((core I L) a) at active
  have full : (univ.filter ((incidence I L) a)).card = 3 := n.three a
  simp [full,active]

omit n in
lemma site_degree (p : Route I L A e r ((core I L) q)) (a : Hub I L) (ne : r ≠ (core I L) a) :
    (degree I A ((core I L) a) : ℤ) =
      (if (core I L) a ∈ points I A then 2 else 0) - (if a = q then 1 else 0) := by
  by_cases aq : a = q
  · subst a
    simp [p.path.last,p.path.right]
  by_cases u : (core I L) a ∈ points I A
  · simp [p.path.two u ne.symm (Subtype.val_injective.ne aq),u,aq]
  simp [absent u,u,aq]

lemma chosen_rate (p : Route I L A e r ((core I L) q)) (j : (joint I L) a ∈ A)
    (f : x ∉ points I A ∨ ¬(Marked I L x) a) :
    (toll I L x) A a = (if a = q then 2 else 0) - (if (Marked I L x) a then 1 else 0) := by
  have d := site_degree p a (n.r_ne a)
  have v : (core I L) a ∈ points I A := on_support j (n.joined a).edge.left
  rw [n.rate f,if_pos j,d,if_pos v]
  split <;> omega

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Equality at every direct pair once x has been omitted. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

/-- The part of the signed contact count left after removing the
contributions of the free tip and the two neighbors of the opening. -/
def residue (I : P → E → Prop) (L : Finset E) (x : P) (A : Finset E)
    (q a : Hub I L) : ℤ :=
  toll I L x A a - ((if a = q then 2 else 0) - (if Marked I L x a then 1 else 0))

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma residual (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A) (a : Hub I L) :
    (residue I L x) A q a =
      if (joint I L) a ∈ A then 0 else if (core I L) a ∈ points I A then -2 else 2 := by
  unfold residue
  by_cases f : (joint I L) a ∈ A
  · rw [if_pos f,n.chosen_rate p f (.inl off),sub_self]
  rw [n.rate (a:=a) (.inl off),if_neg f,if_neg f,site_degree p a (n.r_ne a)]
  split <;> split <;> omega

lemma one_present (p : Route I L A e r ((core I L) q)) (a : Hub I L) :
    (core I L) a ∈ points I A ∨ (core I L) ((mate I L) a) ∈ points I A := by
  obtain ⟨y,h,v⟩ := seen.mp (p.hits (n.joined a).mem)
  exact ((n.joined a).edge.ends n.mesh v).elim
    (fun t => .inl ((show y = (core I L) a from t) ▸ h)) (fun t => .inr ((show y = (core I L) ((mate I L) a) from t) ▸ h))

lemma mate_sum (S : Finset (Hub I L)) (f : Hub I L → ℤ)
    (h : ∀ a ∈ S, (mate I L) a ∈ S) : ∑ a ∈ S, f ((mate I L) a) = ∑ a ∈ S, f a := by
  refine sum_bij' (fun a _ => (mate I L) a) (fun a _ => (mate I L) a) h h ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => n.mate_mate a
  exact fun a _ => n.mate_mate a

lemma pair_residue (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A) (a : Hub I L) :
    (residue I L x) A q a + (residue I L x) A q ((mate I L) a) = 0 := by
  have one (u : Hub I L) (_ : u ∈ (univ : Finset _)) :
      (residue I L x) A q u + (residue I L x) A q ((mate I L) u) ≤ 0 := by
    rw [n.residual p off,n.residual p off,n.joint_mate]
    have w := n.one_present p u
    rcases w with w|w <;> simp only [if_pos w] <;> split_ifs <;> omega
  have c : ∑ u, (residue I L x) A q u = 0 := by
    unfold residue
    rw [sum_sub_distrib,n.total p,sum_sub_distrib,sum_ite_eq',← sum_filter]
    simp [n.mark_size]
  apply (sum_eq_zero_iff_of_nonpos one).mp _ a (mem_univ _)
  rw [sum_add_distrib,n.mate_sum _ ((residue I L x) A q) (fun _ _ => mem_univ _),c,add_zero]

lemma joint_if (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A)
    (u : (core I L) a ∈ points I A) (v : (core I L) ((mate I L) a) ∈ points I A) : (joint I L) a ∈ A := by
  have h := n.pair_residue p off a
  by_contra z
  rw [n.residual p off,n.residual p off,n.joint_mate] at h
  simp [u,v,z] at h

lemma closed_zero (p : (Ready I L e r x) A q) (h : (Closed I L x) S) :
    ∑ a ∈ S, (residue I L x) A q a = 0 := by
  let T := S.filter fun a => ¬(Locked I L x) a
  have g : ∀ a ∈ T, (mate I L) a ∈ T := by
    intro a at'
    obtain ⟨hs,nk⟩ := mem_filter.mp at'
    exact mem_filter.mpr ⟨h a hs nk,fun z => nk ((n.locked_mate _).mp z)⟩
  have eq : ∑ a ∈ T, (residue I L x) A q a = ∑ a ∈ S, (residue I L x) A q a := by
    apply sum_subset (filter_subset _ _)
    intro a hs ht
    have k : (Locked I L x) a := by_contradiction fun z => ht (mem_filter.mpr ⟨hs,z⟩)
    rw [n.residual p.1 p.2.1,if_pos (p.2.2 _ k)]
  have sum : ∑ a ∈ T, ((residue I L x) A q a + (residue I L x) A q ((mate I L) a)) = 0 :=
    sum_eq_zero fun a _ => n.pair_residue p.1 p.2.1 a
  rw [sum_add_distrib,n.mate_sum _ ((residue I L x) A q) g,eq] at sum
  omega

lemma balance (p : (Ready I L e r x) A q) (h : (Closed I L x) S) :
    (((shore I L x) S).card : ℤ) - 2 * ((enters I L x) S A).card =
      (if q ∈ S then 2 else 0) - (S.filter (Marked I L x)).card := by
  have g := n.closed_zero p h
  unfold residue at g
  rw [sum_sub_distrib,n.flux p.1,sum_sub_distrib,sum_ite_eq',← sum_filter] at g
  simpa using sub_eq_zero.mp g

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Preparing a supported end once the opening has been exposed. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma marked_active (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A)
    (h : (Marked I L x) a) : (core I L) a ∈ points I A := by
  obtain ⟨i,u⟩ := h
  obtain ⟨y,z,g⟩ := seen.mp (p.hits u.mem)
  exact (show y = (core I L) a from (u.edge.ends n.mesh g).resolve_right (fun k => off (k ▸ z))) ▸ z

lemma other_mark (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A)
    (h : (Marked I L x) a) (aq : a ≠ q) : (joint I L) a ∈ A := by
  have two := p.path.two (n.marked_active p off h) (n.r_ne a).symm (Subtype.val_injective.ne aq)
  obtain ⟨i,u⟩ := h
  have miss : i ∉ A := fun v => off (on_support v u.edge.right)
  exact (gap_unique n.mesh two miss u.edge.left (n.joined a).edge.left).resolve_left
    (n.joint_cut_ne u).symm

lemma ready_of (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A)
    (hasJoint : (joint I L) q ∈ A) : (Ready I L e r x) A q := by
  have good (a : Hub I L) (h : (Marked I L x) a) : (joint I L) a ∈ A := by
    by_cases aq : a = q
    · exact aq.symm ▸ hasJoint
    exact n.other_mark p off h aq
  refine ⟨p,off,?_⟩
  rintro a (h|h)
  · exact good _ h
  rw [← n.joint_mate a]
  exact good _ h

lemma prepare (p : Route I L A e r ((core I L) q)) (off : x ∉ points I A) :
    ∃ B a, (Ready I L e r x) B a := by
  by_cases f : (joint I L) q ∈ A
  · exact ⟨_,_,n.ready_of p off f⟩
  have no : (core I L) ((mate I L) q) ∉ points I A :=
    fun z => f (n.joint_if p off p.path.right z)
  obtain ⟨b,pts⟩ := n.attach p (n.joined q).mem (n.joined q).edge no
  refine ⟨_,_,n.ready_of (q:=(mate I L) q) b ?_ ?_⟩
  · rw [pts,mem_insert]
    exact not_or.mpr ⟨(n.x_ne _).symm,off⟩
  rw [n.joint_mate]
  exact mem_insert_self _ _

lemma border_neighbor (b₁ : BorderSite I L b)
    (u : Edge I i b y) (ny : y ∉ terminals I L) : DeepSite I L y := by
  obtain ⟨a,c,j,k,g,h,ne⟩ := n.shape.border b₁
  have gate : Gate I L a.val a.val b c.val j k :=
    ⟨b₁,g.edge.ne.symm,g.edge,h.edge,g.mem,h.mem,a.property.2.1,c.property.2.1,
      Subtype.val_injective.ne ne⟩
  rcases gate.other_edge n.mesh u ny with rfl|rfl
  · exact ((u.ends n.mesh g.edge.left).resolve_left g.edge.ne) ▸ a.property
  exact ((u.ends n.mesh h.edge.left).resolve_left h.edge.ne) ▸ c.property

lemma from_exposed (p : Route I L A e r x)
    (both : ∀ a, (Marked I L x) a → (core I L) a ∈ points I A) : ∃ B a, (Ready I L e r x) B a := by
  have safe : can_trim I L A x := by
    intro i y u d
    by_cases t : y ∈ terminals I L
    · exact p.keep t
    let a : Hub I L := ⟨y,n.border_neighbor n.is_border d t⟩
    exact both a ⟨i,u,d.symm⟩
  obtain ⟨i,h,f⟩ := Harbor.witness p.path.right
  obtain ⟨y,d⟩ := other n.mesh f
  obtain ⟨b,pts⟩ := n.shrink p safe h d
  let a : Hub I L := ⟨y,n.border_neighbor n.is_border d (n.free b)⟩
  apply n.prepare (q:=a) b
  rw [pts]
  exact notMem_erase _ _

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! A first route with the opening still occupied. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma at_border (p : Route I L A e r s.val) (bo : BorderSite I L s.val)
    (nd : ¬(isCut I L x) s) (xx : x ∈ points I A) :
    ∃ B a, (Admitted I L e r x (core I L) ((fun t : Prop => t))) B a ∧ points I B = insert ((core I L) a) (points I A) ∧ (core I L) a ∉ points I A := by
  obtain ⟨i,m,y,d,out⟩ := n.blocked p bo nd
  have g := (n.missing p (on_support m d.right) out).resolve_left (fun h => out (h.symm ▸ xx))
  let a : Hub I L := ⟨y,g⟩
  obtain ⟨u,v⟩ := n.attach p m d out
  exact ⟨_,a,⟨u,v.symm ▸ mem_insert_of_mem xx⟩,v,out⟩

lemma initial : ∃ A a, (Admitted I L e r x (core I L) ((fun t : Prop => t))) A a := by
  obtain ⟨u,c,i,j,g,h,ne⟩ := n.shape.border n.is_border
  let s : Slot I L := ⟨x,u,i,g⟩
  have d : Edge (incidence I L) s u c := ⟨⟨i,g⟩,⟨j,h⟩,ne⟩
  have p := n.start.1
  obtain ⟨a,ao,miss⟩ : ∃ a, (incidence I L) a s ∧ (wire I L) a s ∉ C.erase e := by
    by_cases q : (wire I L) u s ∈ C.erase e
    · exact ⟨c,d.right,fun b => d.ne
        (n.wires d.symm d.left (at_leaf p.path.last b (link d.right).2.right
          q (link d.left).2.right)).1⟩
    exact ⟨u,d.left,q⟩

  by_cases act : (core I L) a ∈ points I (C.erase e)
  · obtain ⟨k,ka,w,b,pb,pts⟩ :=
      n.spin p (link ao).1 miss (link ao).2.symm act (n.away ao)
    have xx : x ∈ points I ((insert ((wire I L) a s) (C.erase e)).erase k) := pts.symm ▸ p.path.right
    obtain ⟨l,al,rfl⟩ := n.only b.left
    have eq := ((link al).2.ends n.mesh b.right).resolve_left b.ne.symm
    subst w
    by_cases deep : DeepSite I L l.val
    · exact ⟨_,⟨l.val,deep⟩,pb,xx⟩
    have nd : ¬(isCut I L x) l := fun v => miss ((n.sep (link al).2
      ((show l.val = s.val from v).symm ▸ (link ao).2)) ▸ ka)
    obtain ⟨_,_,p,_⟩ := n.at_border pb (border_of (wire_arm al) deep) nd xx
    exact ⟨_,_,p⟩
  obtain ⟨q,pts⟩ := n.attach p (link ao).1 (link ao).2.symm act
  exact ⟨_,a,q,pts.symm ▸ mem_insert_of_mem p.path.right⟩

lemma promote (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a) (miss : (joint I L) a ∉ A) : ∃ B c, (Ready I L e r x) B c := by
  by_cases act : (core I L) ((mate I L) a) ∈ points I A
  · have ne : (joint I L) a ≠ e := n.wire_joint a ▸ n.away (n.partner_edge a)
    obtain ⟨j,ja,w,f,q,pts⟩ := n.spin p.route (n.joined a).mem miss (n.joined a).edge act ne
    obtain ⟨s,u,rfl⟩ := n.only (a:=(mate I L) a) f.left
    have eq := ((link u).2.ends n.mesh f.right).resolve_left f.ne.symm
    subst w
    by_cases cut : (isCut I L x) s
    · rw [show s.val = x from cut] at q
      apply n.from_exposed q
      intro c mc
      obtain ⟨i,h⟩ := mc
      let l : Slot I L := ⟨x,c,i,h⟩
      have m := n.double p.1.1 (s:=l) (c:=c) ⟨i,h⟩ rfl
      rw [pts]
      exact on_support m (wire_arm (s:=l) (d:=c) ⟨i,h⟩).edge.left
    have bo : BorderSite I L s.val := n.other_border u (by
      rintro rfl
      rw [n.wire_joint,n.joint_mate] at ja
      exact miss ja)
    obtain ⟨B,c,b,h,o⟩ := n.at_border q bo cut (pts.symm ▸ p.1.1.2)
    rw [pts] at h o
    exact (Scene.no_growth p.1 b.1 o h).elim
  obtain ⟨q,h⟩ := n.attach p.route (n.joined a).mem (n.joined a).edge act
  exact (Scene.no_growth p.1 (c:=(mate I L) a) q act h).elim

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! An excess of outgoing assignments produces a usable opening. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma still_joint (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a) (c : Hub I L) : (joint I L) c ∈ A ↔ (joint I L) c ∈ D := by
  have st : Stable (incidence I L) (wire I L) A D := p.2
  simpa only [owners,n.partner_edge,true_and,n.wire_joint] using
    st (a:=c) (n.single c)

lemma tip_open (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a) (use : (joint I L) a ∈ A) (f : (incidence I L) a s)
    (b : BorderSite I L s.val) : (wire I L) a s ∉ A :=
  fun w => n.joint_wire_ne f b
    (at_leaf p.route.path.last use (n.joined a).edge.left w (link f).2.left)

lemma shift (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A a) (use : (joint I L) a ∈ A) (f : Edge (incidence I L) s a c) (g : (Regular I L x) s) :
    ∃ B, (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D B c := by
  obtain ⟨b,pts⟩ := n.gate_spin p.route (n.gate f g.2) (n.tip_open p use f.left g.1)
  rw [n.revise f] at b pts
  refine ⟨_,p.move ⟨b,by rw [pts];exact p.1.1.2⟩ ?_ (n.stable f A)⟩
  unfold active
  rw [pts]

theorem start_ready : ∃ A q, (Ready I L e r x) A q := by
  obtain ⟨D,a,h⟩ := choose_launch (incidence I L) (wire I L) n.initial
  by_contra no
  let S := univ.filter fun q => ∃ A, (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A q
  have as : a ∈ S := mem_filter.mpr ⟨mem_univ _,D,h⟩
  have used {A c} (p : (Launch I L e r x (incidence I L) (core I L) (wire I L) ((fun t : Prop => t))) D A c) : (joint I L) c ∈ A :=
    by_contradiction fun z => no (n.promote p z)
  have shut : (shore I L x) S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s u
    obtain ⟨g,b,f,c,o,d⟩ := (mem_filter.mp u).2
    obtain ⟨A,p⟩ := (mem_filter.mp f).2
    exact o (mem_filter.mpr ⟨mem_univ _,n.shift p (used p) d g⟩)
  have rate : ∑ c ∈ S, (toll I L x) D c = 2 := by
    have q : ∑ c ∈ S, (toll I L x) D c = ∑ c ∈ S, (if c = a then 2 else 0 : ℤ) := by
      apply sum_congr rfl
      intro c u
      obtain ⟨A,p⟩ := (mem_filter.mp u).2
      have j := used p
      have m : ¬(Marked I L x) c := by
        rintro ⟨i,g⟩
        let s : Slot I L := ⟨x,c,i,g⟩
        have rg : (incidence I L) c s := ⟨i,g⟩
        exact n.tip_open p j rg n.is_border (n.double p.1.1 rg rfl)
      rw [n.chosen_rate h.route ((n.still_joint p c).mp j) (.inr m),if_neg m,sub_zero]
    rw [q,sum_ite_eq',if_pos as]
  rw [n.flux h.route,shut,card_empty] at rate
  omega

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Moves preserving the opening and the assignments at unaffected sites. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

def Preserved (I : P → E → Prop) (L : Finset E) (x : P) (A B : Finset E)
    (a c : Hub I L) :=
  ∀ d, d ≠ a → d ≠ c → ∀ s, incidence I L d s → Regular I L x s →
    (wire I L d s ∈ A ↔ wire I L d s ∈ B)

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma other_joint (g : (incidence I L) a s) (b : (Regular I L x) s) (d : Hub I L) : (wire I L) a s ≠ (joint I L) d := by
  intro eq
  have v := (link g).2
  rw [eq] at v
  exact ((n.joined d).edge.ends n.mesh v.right).elim
    (disjoint b.1 d).symm (disjoint b.1 ((mate I L) d)).symm

lemma unlocked (z : ¬(Locked I L x) a) (l : (Locked I L x) c) : (joint I L) c ≠ (joint I L) a := by
  intro eq
  have v := (n.joined c).edge
  rw [eq] at v
  rcases (n.joined a).edge.ends n.mesh v.left with h|h
  · exact z ((show c = a from Subtype.ext h) ▸ l)
  exact z ((n.locked_mate _).mp ((show c = (mate I L) a from Subtype.ext h) ▸ l))

lemma free_safe (p : (Ready I L e r x) A a) (j : (joint I L) a ∈ A) (z : ¬(Locked I L x) a) :
    can_trim I L A ((core I L) a) := by
  intro i t m f
  have u : Arm I L a i t := ⟨m,f⟩
  by_cases tt : DeepSite I L t
  · let c : Hub I L := ⟨t,tt⟩
    have q : t = (core I L) ((mate I L) a) := congrArg (fun u : Hub I L => (core I L) u) (n.mate_of (c:=c) u)
    exact q.symm ▸ on_support j (n.joined a).edge.right
  have tx : t ≠ x := fun h => z (.inl ⟨i,h ▸ u⟩)
  exact n.present p.1 (border_of u tt) tx

lemma toggle (p : (Ready I L e r x) A a) (z : ¬(Locked I L x) a) :
    ∃ B, (Ready I L e r x) B ((mate I L) a) ∧ A.erase ((joint I L) a) ⊆ B ∧ Preserved I L x A B a ((mate I L) a) := by
  by_cases f : (joint I L) a ∈ A
  · obtain ⟨u,pts⟩ := n.shrink p.1 (n.free_safe p f z) f (n.joined a).edge
    refine ⟨_,⟨u,?_,?_⟩,Subset.rfl,?_⟩
    · rw [pts]
      exact fun h => p.2.1 (mem_of_mem_erase h)
    · exact fun d h => mem_erase.mpr ⟨n.unlocked z h,p.2.2 d h⟩
    intro d _ _ i b h
    rw [mem_erase,and_iff_right (n.other_joint b h a)]
  have out : (core I L) ((mate I L) a) ∉ points I A := fun h =>
    f (n.joint_if p.1 p.2.1 p.1.path.right h)
  obtain ⟨u,pts⟩ := n.attach p.1 (n.joined a).mem (n.joined a).edge out
  refine ⟨_,⟨u,?_,fun d h => mem_insert_of_mem (p.2.2 d h)⟩,
    (erase_subset _ _).trans (subset_insert _ _),?_⟩
  · rw [pts,mem_insert]
    exact not_or.mpr ⟨(n.x_ne _).symm,p.2.1⟩
  intro d _ _ i b h
  rw [mem_insert,or_iff_right (n.other_joint b h a)]

lemma roll (p : (Ready I L e r x) A a) (d : Edge (incidence I L) s a c) (f : (Regular I L x) s) (no : (wire I L) a s ∉ A) :
    (Ready I L e r x) (retie (wire I L) A s a c) c ∧ Preserved I L x A (retie (wire I L) A s a c) a c := by
  obtain ⟨u,pts⟩ := n.gate_spin p.1 (n.gate d f.2) no
  rw [n.revise d] at u pts
  refine ⟨⟨u,pts ▸ p.2.1,?_⟩,?_⟩
  · exact fun j h => mem_insert_of_mem (mem_erase.mpr
      ⟨(n.other_joint d.right f j).symm,p.2.2 j h⟩)
  intro j nj mj l k _
  have g : l ≠ s := by
    rintro rfl
    exact (n.ends d k).elim nj mj
  have eq := congrFun (congrFun (n.update d A) j) l
  simpa only [Bike.assign,if_neg g,owners,k,true_and] using (Iff.of_eq eq).symm

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Tip positions reachable while retaining a given prefix. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

inductive Visit (I : P → E → Prop) (L : Finset E) (e : E) (r x : P)
    (U : Finset (Hub I L)) (D A : Finset E) (q : Hub I L) :
    Finset E → Hub I L → Prop where
  | start : Ready I L e r x A q → D ⊆ A → q ∈ U → Visit I L e r x U D A q A q
  | step {B C : Finset E} {a c : Hub I L} :
    Visit I L e r x U D A q B a → Ready I L e r x C c → D ⊆ C →
    c ∈ U → Preserved I L x B C a c → Visit I L e r x U D A q C c

def Reached (I : P → E → Prop) (L : Finset E) (e : E) (r x : P)
    (U : Finset (Hub I L)) (D A : Finset E) (q : Hub I L) :=
  univ.filter fun c => ∃ C, Visit I L e r x U D A q C c

namespace Visit
variable (h : Visit I L e r x U D A q B a)
include h

lemma live : Ready I L e r x B a ∧ D ⊆ B ∧ a ∈ U := by
  cases h with
  | start p u g => exact ⟨p,u,g⟩
  | step _ p u g _ => exact ⟨p,u,g⟩

lemma mem : a ∈ Reached I L e r x U D A q := mem_filter.mpr ⟨mem_univ _,B,h⟩

lemma fixed (away : c ∉ Reached I L e r x U D A q)
    (u : incidence I L c s) (r₁ : Regular I L x s) :
    wire I L c s ∈ A ↔ wire I L c s ∈ B := by
  induction h with
  | start => rfl
  | @step B C i j v p d z f ih =>
    have cj : c ≠ j := by
      rintro rfl
      exact away (v.step p d z f).mem
    have ci : c ≠ i := by
      rintro rfl
      exact away v.mem
    exact ih.trans (f c ci cj s u r₁)

end Visit

namespace Perfect
variable (n : Perfect I C L e r x)
include n

omit n in
lemma reach_sub : (Reached I L e r x) U D A q ⊆ U := by
  intro a u
  obtain ⟨B,h⟩ := (mem_filter.mp u).2
  exact h.live.2.2

lemma reach_closed (u : (Closed I L x) U) (blank : ∀ a ∈ U, ¬(Locked I L x) a → (joint I L) a ∉ D)
    (A : Finset E) (q : Hub I L) : (Closed I L x) ((Reached I L e r x) U D A q) := by
  intro a at' v
  obtain ⟨B,h⟩ := (mem_filter.mp at').2
  obtain ⟨p,d,g⟩ := h.live
  obtain ⟨C,c,k,m⟩ := n.toggle p v
  have b : D ⊆ C := fun _ i =>
    k (mem_erase.mpr ⟨fun eq => blank a g v (eq ▸ i),d i⟩)
  exact (h.step c b (u a g v) m).mem

lemma reach_block (u : a ∈ (Reached I L e r x) U D A q) (w : c ∈ U) (away : c ∉ (Reached I L e r x) U D A q)
    (d : Edge (incidence I L) s a c) (r₁ : (Regular I L x) s) (own : (wire I L) c s ∈ A) :
    (wire I L) c s ∈ D := by
  obtain ⟨B,h⟩ := (mem_filter.mp u).2
  obtain ⟨p,v,g⟩ := h.live
  have z := (h.fixed away d.right r₁).mp own
  have miss : (wire I L) a s ∉ B := fun i =>
    (n.split p.1 d r₁.2).mp ⟨d.left,i⟩ ⟨d.right,z⟩
  obtain ⟨c',f⟩ := n.roll p d r₁ miss
  by_contra no
  have sub : D ⊆ retie (wire I L) B s a c := fun _ k =>
    mem_insert_of_mem (mem_erase.mpr ⟨fun eq => no (eq ▸ k),v k⟩)
  exact away (h.step c' sub w f).mem

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! The component of the tip contains both places incident to x. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

structure Pocket (I : P → E → Prop) (L : Finset E) (x : P)
    (U : Finset (Hub I L)) : Prop where
  closed : Closed I L x U
  free : ∀ a ∈ U, ¬Marked I L x a
  full : ∃ a ∈ U, ¬Locked I L x a
  short : (shore I L x U).card ≤ 2

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma outer (p : (Ready I L e r x) A q) :
    let S := (Reached I L e r x) univ ∅ A q
    ((shore I L x) S).card = 0 ∧ (S.filter (Marked I L x)).card = 2 := by
  let S := (Reached I L e r x) univ ∅ A q
  have u : q ∈ S := (Visit.start p (empty_subset _) (mem_univ _)).mem
  have shut : (Closed I L x) S :=
    n.reach_closed (fun _ _ _ => mem_univ _) (fun _ _ _ => notMem_empty _) _ _
  have covered : (shore I L x) S ⊆ (enters I L x) S A := by
    intro s h
    obtain ⟨r₁,a,b,c,o,d⟩ := (mem_filter.mp h).2
    have z : (wire I L) c s ∉ A :=
      fun g => notMem_empty _ (n.reach_block b (mem_univ _) o d r₁ g)
    have w := (n.split p.1 d r₁.2).mpr fun i => z i.2
    exact mem_filter.mpr ⟨h,a,b,w⟩
  have l := card_le_card covered
  have eq := n.balance p shut
  rw [if_pos u] at eq
  have high : (S.filter (Marked I L x)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (n.mark_size.le)
  change ((shore I L x) S).card = 0 ∧ (S.filter (Marked I L x)).card = 2
  omega

lemma marked_unique (m : (Marked I L x) a) (f : (incidence I L) a s) (g : (incidence I L) a l)
    (b : (Regular I L x) s) (v : (Regular I L x) l) : s = l := by
  obtain ⟨i,u⟩ := m
  let z : Slot I L := ⟨x,a,i,u⟩
  have xz : z ≠ n.partner a :=
    fun h => n.x_ne ((mate I L) a) (congrArg Subtype.val h.symm)
  have ss : s ≠ n.partner a := fun eq => b.1.2.2 (eq.symm ▸ ((mate I L) a).property.2)
  have ll : l ≠ n.partner a := fun eq => v.1.2.2 (eq.symm ▸ ((mate I L) a).property.2)
  have sz : s ≠ z := fun eq => b.2 (congrArg Subtype.val eq)
  have lz : l ≠ z := fun eq => v.2 (congrArg Subtype.val eq)
  by_contra sl
  have sub : {s,l,z,n.partner a} ⊆ row (incidence I L) a :=
    insert_subset ((mem_row ..).mpr f) (insert_subset ((mem_row ..).mpr g)
      (insert_subset ((mem_row ..).mpr (show (incidence I L) a z from ⟨i,u⟩))
        (singleton_subset_iff.mpr ((mem_row ..).mpr (n.partner_edge a)))))
  have q := card_le_card sub
  rw [n.three,card_insert_of_notMem (by simp [ss,sz,sl]),
    card_insert_of_notMem (by simp [ll,lz]),card_pair xz] at q
  omega

lemma after_marks (c : ((shore I L x) S).card = 0) : ((shore I L x) (S.filter fun a => ¬(Marked I L x) a)).card ≤ 2 := by
  let U := S.filter fun a => ¬(Marked I L x) a
  have mark (s : Slot I L) (u : s ∈ (shore I L x) U) : ∃ a : Hub I L, (Marked I L x) a ∧ (incidence I L) a s := by
    obtain ⟨r₁,b,f,a,k,g⟩ := (mem_filter.mp u).2
    have a₁ : a ∈ S := by
      by_contra z
      have q : s ∈ (shore I L x) S := mem_filter.mpr ⟨mem_univ _,r₁,b,(mem_filter.mp f).1,a,z,g⟩
      rw [card_eq_zero.mp c] at q
      exact notMem_empty _ q
    exact ⟨a,by_contradiction fun h => k (mem_filter.mpr ⟨a₁,h⟩),g.right⟩
  let f (s : Slot I L) (u : s ∈ (shore I L x) U) := Classical.choose (mark s u)
  have good (s : Slot I L) (u : s ∈ (shore I L x) U) : (Marked I L x) (f s u) ∧ (incidence I L) (f s u) s :=
    Classical.choose_spec (mark s u)
  refine le_trans (card_le_card_of_injOn
    (fun s : Slot I L => if u : s ∈ (shore I L x) U then f s u else Classical.choose s.property) ?_ ?_)
    n.mark_size.le
  · intro s u
    simp only [dif_pos (show s ∈ (shore I L x) U from u)]
    exact mem_filter.mpr ⟨mem_univ _,(good s u).1⟩
  intro s u l v eq
  simp only [dif_pos (show s ∈ (shore I L x) U from u),dif_pos (show l ∈ (shore I L x) U from v)] at eq
  exact n.marked_unique (good s u).1 (good s u).2 (eq.symm ▸ (good l v).2)
    (mem_filter.mp u).2.1 (mem_filter.mp v).2.1

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Choosing a smallest nontrivial shore carrying the tip. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

structure Least (I : P → E → Prop) (L : Finset E) (x : P)
    (U : Finset (Hub I L)) : Prop extends Pocket I L x U where
  minimal : ∀ W ⊆ U, Pocket I L x W → U.card ≤ W.card

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma outer_pocket (p : (Ready I L e r x) A q) :
    (Pocket I L x) (((Reached I L e r x) univ ∅ A q).filter fun a => ¬(Marked I L x) a) := by
  let S := (Reached I L e r x) univ ∅ A q
  have shut : (Closed I L x) S :=
    n.reach_closed (fun _ _ _ => mem_univ _) (fun _ _ _ => notMem_empty _) _ _
  obtain ⟨z,k⟩ := n.outer p
  refine ⟨?_,fun a u => (mem_filter.mp u).2,?_,n.after_marks z⟩
  · intro a h g
    exact mem_filter.mpr ⟨shut a (mem_filter.mp h).1 g,fun y => g (.inr y)⟩
  obtain ⟨a,u⟩ := card_pos.mp (show 0 < (S.filter (Marked I L x)).card from k.symm ▸ (by decide : 0 < 2))
  obtain ⟨b,h⟩ := mem_filter.mp u
  obtain ⟨c,s,d,r₁,nk⟩ := n.ordinary_neighbor (a:=a) (.inl h)
  have f : c ∈ S := by
    by_contra no
    have e : s ∈ (shore I L x) S := mem_filter.mpr ⟨mem_univ _,r₁,a,b,c,no,d⟩
    rw [card_eq_zero.mp z] at e
    exact notMem_empty _ e
  exact ⟨c,mem_filter.mpr ⟨f,fun y => nk (.inl y)⟩,nk⟩

lemma choose_least : ∃ U, (Least I L x) U ∧ ∃ q ∈ U, ∃ A, (Ready I L e r x) A q := by
  obtain ⟨A,q,p⟩ := n.start_ready
  let S := (Reached I L e r x) univ ∅ A q
  let pool := S.powerset.filter (Pocket I L x)
  have start : pool.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),n.outer_pocket p⟩⟩
  obtain ⟨U,u,best⟩ := exists_min_image pool Finset.card start
  obtain ⟨m,y⟩ := mem_filter.mp u
  have sub := mem_powerset.mp m
  have low : (Least I L x) U := ⟨y,fun W h g =>
    best W (mem_filter.mpr ⟨mem_powerset.mpr (h.trans sub),g⟩)⟩
  obtain ⟨a,w,_⟩ := y.full
  obtain ⟨B,h⟩ := (mem_filter.mp (sub w)).2
  exact ⟨U,low,a,w,B,h.live.1⟩

lemma outgoing (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U) :
    (enters I L x) U A = ∅ := by
  have b := n.balance p m.closed
  have z : U.filter (Marked I L x) = ∅ :=
    eq_empty_of_forall_notMem fun a h => m.free a (mem_filter.mp h).1 (mem_filter.mp h).2
  rw [z,card_empty,if_pos u] at b
  have h := m.short
  exact card_eq_zero.mp (by omega)

lemma closed_diff (h : (Closed I L x) U) (j : (Closed I L x) S) : (Closed I L x) (U \ S) := by
  intro a m z
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  refine mem_sdiff.mpr ⟨h a u z,?_⟩
  intro p
  have g := j _ p (fun y => z ((n.locked_mate _).mp y))
  rw [n.mate_mate] at g
  exact v g

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! Recording the initial part of a path up to a first deep point. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

structure Entry (I : P → E → Prop) (L : Finset E) (r : P)
    (U : Finset (Hub I L)) (D : Finset E) (a : Hub I L) : Prop where
  mem : a ∈ U
  path : Stroke I D r a.val
  early : ∀ c ∈ U, c.val ∈ points I D → c = a

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma first_point (p : (Ready I L e r x) A q) (u : q ∈ U) :
    ∃ D ⊆ A, ∃ a, (Entry I L r) U D a := by
  let W := U.image (core I L)
  have nr : r ∉ W := by
    intro hr
    obtain ⟨c,_,eq⟩ := mem_image.mp hr
    exact n.r_ne c eq.symm
  have t : ∃ t ∈ W, t ∈ points I A :=
    ⟨_,mem_image.mpr ⟨q,u,rfl⟩,p.1.path.right⟩
  obtain ⟨D,s,b,hw,h,f⟩ := first_site n.mesh p.1.path W nr t
  obtain ⟨a,k,rfl⟩ := mem_image.mp hw
  exact ⟨D,s,a,k,h,fun c v z => Subtype.val_injective (f _ (mem_image.mpr ⟨c,v,rfl⟩) z)⟩

lemma blank (m : (Least I L x) U) (d : (Entry I L r) U D a) :
    ∀ c ∈ U, ¬(Locked I L x) c → (joint I L) c ∉ D := by
  intro c u z f
  have p := d.early c u (on_support f (n.joined c).edge.left)
  have q := d.early _ (m.closed c u z) (on_support f (n.joined c).edge.right)
  exact n.mate_ne c (p.trans q.symm)

lemma entry_of (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U) (d : (Entry I L r) U D a)
    (h : s ∈ (enters I L x) (U \ (Reached I L e r x) U D A q) A) : (incidence I L) a s ∧ (wire I L) a s ∈ D := by
  let W := U \ (Reached I L e r x) U D A q
  obtain ⟨b,c,v⟩ := (mem_filter.mp h).2
  obtain ⟨r₁,j,o,k,g,l⟩ := (mem_filter.mp (mem_filter.mp h).1).2
  have bU := (mem_sdiff.mp c).1
  have bk : b = j := (n.ends l v.1).resolve_right (fun eq => g (eq ▸ c))
  subst j
  have kU : k ∈ U := by
    by_contra no
    have z : s ∈ (enters I L x) U A := mem_filter.mpr
      ⟨(n.shore_edge r₁ l).mpr (.inl ⟨bU,no⟩),b,bU,v⟩
    rw [n.outgoing m p u] at z
    exact notMem_empty _ z
  have f : k ∈ (Reached I L e r x) U D A q := by_contradiction fun e => g (mem_sdiff.mpr ⟨kU,e⟩)
  have w := n.reach_block f bU (mem_sdiff.mp c).2 l.symm r₁ v.2
  have ba := d.early b bU (on_support w (link v.1).2.left)
  subst b
  exact ⟨v.1,w⟩

lemma one_in (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U) (d : (Entry I L r) U D a) :
    ((enters I L x) (U \ (Reached I L e r x) U D A q) A).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨v,w⟩ := n.entry_of m p u d hi
  obtain ⟨z,k⟩ := n.entry_of m p u d hj
  exact n.simple v z (at_leaf d.path.last k (link z).2.left w (link v).2.left)

lemma full_reached (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U) (d : (Entry I L r) U D a) (sub : D ⊆ A)
    (v : c ∈ U) (nk : ¬(Locked I L x) c) : c ∈ (Reached I L e r x) U D A q := by
  let S := (Reached I L e r x) U D A q
  let W := U \ S
  have qs : q ∈ S := (Visit.start p sub u).mem
  have qw : q ∉ W := fun g => (mem_sdiff.mp g).2 qs
  have cl : (Closed I L x) W := n.closed_diff m.closed (n.reach_closed m.closed (n.blank m d) A q)
  have fr (a : Hub I L) (g : a ∈ W) : ¬(Marked I L x) a := m.free a (mem_sdiff.mp g).1
  have f : W.filter (Marked I L x) = ∅ :=
    eq_empty_of_forall_notMem fun a h => fr a (mem_filter.mp h).1 (mem_filter.mp h).2
  have short : ((shore I L x) W).card ≤ 2 := by
    have eq := n.balance p cl
    rw [if_neg qw,f,card_empty] at eq
    have i : ((enters I L x) W A).card ≤ 1 := n.one_in m p u d
    omega
  by_contra no
  have w : (Pocket I L x) W := ⟨cl,fr,⟨c,mem_sdiff.mpr ⟨v,no⟩,nk⟩,short⟩
  have eq := eq_of_subset_of_card_le (show W ⊆ U from sdiff_subset) (m.minimal W sdiff_subset w)
  exact qw (eq.symm ▸ u)

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! An exposed endpoint cannot already be the first occupied position of the shore. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma not_mates (f : Edge (incidence I L) s a c) (b : (Regular I L x) s) : c ≠ (mate I L) a := by
  rintro rfl
  have t := (begin_track n.mesh (link f.left).2).extend n.mesh n.girth (link f.right).2.symm
    (Arm.ne (wire_arm f.right) n.mesh (wire_arm f.left) f.ne.symm)
  exact (t.extend n.mesh n.girth (n.joined a).edge.symm
    (n.other_joint f.right b a).symm).ne rfl

lemma arriving (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U) (v : a ∈ U)
    (present : (core I L) a ∈ points I A) (alt : (joint I L) a ∉ A ∨ a ≠ q) :
    ∃ c ∈ U, ∃ s, Edge (incidence I L) s a c ∧ (Regular I L x) s ∧ (wire I L) a s ∈ A := by
  obtain ⟨i,g,b,f⟩ : ∃ i ∈ A, I ((core I L) a) i ∧ i ≠ (joint I L) a := by
    rcases alt with no|ne
    · obtain ⟨i,g,h⟩ := Harbor.witness present
      exact ⟨i,g,h,fun eq => no (eq ▸ g)⟩
    have d := p.1.path.two present (n.r_ne a).symm (Subtype.val_injective.ne ne)
    obtain ⟨i,j,k,h⟩ := card_eq_two.mp (show (part I A ((core I L) a)).card = 2 from d)
    have one := mem_part.mp (show i ∈ part I A ((core I L) a) by rw [h];simp)
    have two := mem_part.mp (show j ∈ part I A ((core I L) a) by rw [h];simp)
    by_cases q : i = (joint I L) a
    · exact ⟨j,two.1,two.2,fun e => k (q.trans e.symm)⟩
    exact ⟨i,one.1,one.2,q⟩

  obtain ⟨s,o,rfl⟩ := n.only (a:=a) b
  have reg : (Regular I L x) s := by
    refine ⟨n.other_border o (by rintro rfl; exact f (n.wire_joint a)),?_⟩
    intro cut
    exact p.2.1 ((show s.val = x from cut) ▸ on_support g (link o).2.right)
  obtain ⟨c,t⟩ := another_at (n.two reg.1) o
  have ca : c ∈ U := by
    by_contra no
    have z := (n.enters_edge reg t v no).mpr g
    rw [n.outgoing m p u] at z
    exact notMem_empty _ z
  exact ⟨c,ca,s,t,reg,g⟩

lemma cannot_reach (m : (Least I L x) U) (d : (Entry I L r) U D a) : a ∉ (Reached I L e r x) U D A q := by
  intro u
  obtain ⟨B,h⟩ := (mem_filter.mp u).2
  obtain ⟨p,v,k⟩ := h.live
  have eq := d.path.unique n.mesh p.1.path v
  have only (c : Hub I L) (w : c ∈ U) (z : (core I L) c ∈ points I B) : c = a :=
    d.early c w (eq.symm ▸ z)
  have no : (joint I L) a ∉ B := by
    by_cases z : (Locked I L x) a
    · obtain ⟨c,j,b⟩ := m.full
      rcases n.one_present p.1 c with y|y
      · exact (b ((only c j y).symm ▸ z)).elim
      exact (b ((n.locked_mate _).mp ((only _ (m.closed c j b) y).symm ▸ z))).elim
    exact fun f => n.blank m d a k z (eq.symm ▸ f)
  obtain ⟨c,w,s,t,b,_⟩ := n.arriving m p k k p.1.path.right (.inl no)
  rcases n.one_present p.1 c with y|y
  · exact t.ne.symm (only c w y)
  by_cases z : (Locked I L x) c
  · exact t.ne.symm (only c w (on_support (p.2.2 c z) (n.joined c).edge.left))
  exact n.not_mates t.symm b (only _ (m.closed c w z) y).symm

end Perfect

end
end Gillibert.Line.Signal.Twin
end

section
/-! A final pivot moves the first encounter to an unrestricted deep pair. -/
namespace Gillibert.Line.Signal.Twin
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Harbor Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]
variable {I : P → E → Prop} {A B C D L : Finset E}
variable {e i j k : E} {x y z p r t w b : P}
variable {a c d h q u v : Hub I L}

variable {s l : Slot I L} {S T W U : Finset (Hub I L)}

namespace Perfect
variable (n : Perfect I C L e r x)
include n

lemma replace (d : (Entry I L r) U D a) (w : c ∈ U) (t : Edge (incidence I L) s a c) (use : (wire I L) a s ∈ D) :
    (Entry I L r) U (retie (wire I L) D s c a) c := by
  have nr : r ≠ s.val := fun f => (n.border t).2.1 (f ▸ n.sock.root)
  obtain ⟨b,h⟩ := trim n.mesh d.path use (link t.left).2 nr
  have gone (q : Hub I L) (u : q ∈ U) : q.val ∉ points I (D.erase ((wire I L) a s)) := by
    rw [h]
    intro v
    obtain ⟨k,g⟩ := mem_erase.mp v
    exact k (congrArg Subtype.val (d.early q u g))
  obtain ⟨l,g⟩ := append_tip n.mesh b (link t.right).2.symm (gone _ w)
  refine ⟨w,l,?_⟩
  intro q u v
  unfold retie at v
  rw [g,mem_insert] at v
  exact Subtype.ext (v.resolve_right (gone q u))

lemma first_locked (m : (Least I L x) U) (p : (Ready I L e r x) A q) (u : q ∈ U)
    (d : (Entry I L r) U D a) (sub : D ⊆ A) : (Locked I L x) a := by
  by_contra no
  exact n.cannot_reach m d (n.full_reached m p u d sub d.mem no)

theorem impossible : False := by
  obtain ⟨U,m,q,u,A,p⟩ := n.choose_least
  obtain ⟨D,s,a,d⟩ := n.first_point p u
  have locked := n.first_locked m p u d s
  have far : a ∉ (Reached I L e r x) U D A q := n.cannot_reach m d
  have aq : a ≠ q := by
    rintro rfl
    exact far (Visit.start p s u).mem
  have act := points_mono I s d.path.right
  obtain ⟨c,w,l,t,b,y⟩ := n.arriving m p u d.mem act (.inr aq)
  have free := n.apart t locked b
  have g := n.full_reached m p u d s w free
  have use := n.reach_block g d.mem far t.symm b y
  obtain ⟨B,h⟩ := (mem_filter.mp g).2
  obtain ⟨v,j,_⟩ := h.live
  have miss : (wire I L) c l ∉ B := fun z =>
    (n.split v.1 t b.2).mp ⟨t.left,j use⟩ ⟨t.right,z⟩
  have next := (n.roll v t.symm b miss).1
  have sub : retie (wire I L) D l c a ⊆ retie (wire I L) B l c a :=
    insert_subset_insert _ (erase_subset_erase _ j)
  exact free (n.first_locked m next d.mem (n.replace d w t use) sub)

end Perfect

theorem escape_complete (m : Mesh I) (gr : AtLeast I 8) (s : Socket I C L r)
    (u : Complete I L) (he : e ∈ C) (cut : Edge I e r x) :
    Escape I L e r := by
  by_contra no
  exact (show Perfect I C L e r x from ⟨⟨⟨m,gr,s,he,cut,no⟩,u.toShape⟩,u.pairedAt⟩).impossible

theorem answer_complete (m : Mesh I) (gr : AtLeast I 8) (s : Socket I C L r)
    (u : Complete I L) : ∃ B z, Answer I L B r z := by
  obtain ⟨i,ic,q⟩ := Harbor.witness (s.on_ring s.root)
  obtain ⟨x,d⟩ := other m q
  obtain ⟨A,z,h,_⟩ := escape_complete m gr s u ic d
  exact ⟨A,z,h⟩

end
end Gillibert.Line.Signal.Twin
end

open OMA.S_gillibert_ggraph_lovasz Gillibert Finset
open scoped Classical Pointwise

open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Gillibert.Harbor

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro G grp fin S inst
  dsimp only
  rintro J rfl
  intro three ord girth C L r link flat sub off root many shape
  let I := incident (S:=S)
  have s : Socket I C L r := by
    refine ⟨⟨link,flat⟩,sub,?_,root,?_⟩
    · intro p hp out
      exact ⟨(off p hp out).1,fun i y a => (off p hp out).2 i y ⟨a.left,a.right,a.ne⟩⟩
    have h : 1 < (terminals I L).card := lt_of_lt_of_le (by decide : 1 < 8) many
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
    by_cases q : x = r
    · exact ⟨y,hy,q ▸ ne.symm⟩
    exact ⟨x,hx,q⟩
  let D := fun a => a ∈ points I L ∧ a ∉ terminals I L ∧
    ∀ b ∈ terminals I L, ¬∃ i ∈ L, I a i ∧ I b i ∧ a ≠ b
  have lift (a : G) (ha : DeepSite I L a) : D a := by
    refine ⟨ha.1,ha.2.1,?_⟩
    rintro b hb ⟨i,hi,ia,ib,ne⟩
    exact ha.2.2 hi ⟨ia,ib,ne⟩ hb
  have drop (a : G) (ha : D a) : DeepSite I L a := by
    refine ⟨ha.1,ha.2.1,?_⟩
    intro i b hi e hb
    exact ha.2.2 b hb ⟨i,hi,e.left,e.right,e.ne⟩
  have paired : Gillibert.Line.Signal.Twin.Complete I L := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro b hb
      obtain ⟨a,⟨ha,i,hi,ia,ib,ab⟩,c,⟨hc,j,hj,jc,jb,cb⟩,ne⟩ :=
        shape.1 b ⟨hb.1,hb.2.1,fun t => hb.2.2 (drop b t).2⟩
      exact ⟨⟨a,drop a ha⟩,⟨c,drop c hc⟩,i,j,⟨hi,ia,ib,ab⟩,⟨hj,jc,jb,cb⟩,
        fun e => ne (congrArg Subtype.val e)⟩
    · intro b hb a c i j p q
      exact Subtype.ext ((shape.2 b (lift b hb)).unique
        ⟨lift a.val a.property,i,p.mem,p.edge.left,p.edge.right,p.edge.ne⟩
        ⟨lift c.val c.property,j,q.mem,q.edge.left,q.edge.right,q.edge.ne⟩)
    intro a
    obtain ⟨b,⟨hb,i,hi,ib,ia,ne⟩,_⟩ := shape.2 a.val (lift a.val a.property)
    exact ⟨i,b,⟨hi,ia,ib,ne.symm⟩,drop b hb⟩
  obtain ⟨A,z,h⟩ := Gillibert.Line.Signal.Twin.answer_complete (tagMesh three ord) girth s paired
  exact ⟨A,z,h.finish,h.sub,h.path.link,h.path.ne,h.path.first,h.path.last,h.path.mid,h.keep,h.hits⟩

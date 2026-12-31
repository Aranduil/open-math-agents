import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- The argument uses the homological version of the colorful Hall principle.
The binary chain and selection lemmas used below are proved here. -/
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
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {H A B C D : Subgroup G} {n m : ℕ}

lemma power_card {x : G} (h : x ∈ H) : x ^ Nat.card H = 1 :=
  congrArg (fun y : H => y.val) (pow_card_eq_one' (x := (⟨x,h⟩ : H)))

lemma of_power (cy : IsCyclic H) (sub : A ≤ H) {x : G} (h : x ∈ H)
    (e : x ^ Nat.card A = 1) : x ∈ A := by
  let _ := Fintype.ofFinite H
  let R := univ.filter (fun y : H => y ^ Nat.card A = 1)
  have incl (a : A) : (⟨a.val,sub a.property⟩ : H) ∈ R :=
    mem_filter.mpr ⟨mem_univ _,Subtype.ext (power_card a.property)⟩
  let f (z : A) : R := ⟨_,incl z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card A := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj := ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  obtain ⟨y,hy⟩ := surj ⟨⟨x,h⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext e⟩⟩
  have eq : y.val = x := congrArg (fun z : ↥R => z.val.val) hy
  exact eq ▸ y.property

lemma cyclic_sub (cy : IsCyclic H) (sub : A ≤ H) : IsCyclic A := by
  have f : A ≃* (A.subgroupOf H) := (subgroupOfEquivOfLe sub).symm
  exact isCyclic_of_surjective f.symm f.symm.surjective

lemma order_sub (cy : IsCyclic H) (a : A ≤ H) (b : B ≤ H)
    (e : Nat.card A ∣ Nat.card B) : A ≤ B := by
  intro x hx
  apply of_power cy b (a hx)
  obtain ⟨k,hk⟩ := e
  rw [hk,pow_mul,power_card hx,one_pow]

lemma gen_card (cy : IsCyclic H) : ∃ g ∈ H, orderOf g = Nat.card H := by
  obtain ⟨g,e⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp cy
  rw [←e]
  exact ⟨g,mem_zpowers g,(Nat.card_zpowers g).symm⟩

lemma index_power (cy : IsCyclic H) (a : A ≤ H) (size : Nat.card H = m * Nat.card A)
    {x : G} (hx : x ∈ H) : x^m ∈ A := by
  apply of_power cy a (H.pow_mem hx m)
  rw [←pow_mul,←size,power_card hx]

lemma index_dvd (cy : IsCyclic H) (a : A ≤ H) (size : Nat.card H = m * Nat.card A)
    {k : ℕ} (all : ∀ x ∈ H, x^k ∈ A) : m ∣ k := by
  obtain ⟨x,hx,e⟩ := gen_card cy
  have d := orderOf_dvd_of_pow_eq_one (show x ^ (k * Nat.card A) = 1 by
    rw [pow_mul,power_card (all x hx)])
  rw [e,size] at d
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos d

lemma factor (a : A ≤ H) : ∃ k, Nat.card H = k * Nat.card A := by
  obtain ⟨k,hk⟩ := card_dvd_of_le a
  exact ⟨k,by rw [hk,mul_comm]⟩

lemma min_factor (e : Nat.card H = m * Nat.card A) (lt : Nat.card A < Nat.card H) : 2 ≤ m := by
  by_contra! h
  interval_cases m <;> simp at e <;> omega

lemma strict_size (a : A ≤ H) (bad : ¬ H ≤ A) : Nat.card A < Nat.card H := by
  by_contra! hn
  exact bad (eq_of_le_of_card_ge a hn).ge

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {H A B C D : Subgroup G} {n m : ℕ}

lemma two_not {i j : ℕ} (a : ¬ 4 ∣ i) (b : ¬ 4 ∣ j) :
    ∃ k, i ∣ k ∧ j ∣ k ∧ ¬4 ∣ k := by
  have one (u v : ℕ) (u₁ : ¬2 ∣ u) (v₁ : ¬4 ∣ v) : ¬4 ∣ u * v := by
    intro w
    have d := (Nat.prime_two.dvd_mul.mp (show 2 ∣ u*v by omega)).resolve_left u₁
    obtain ⟨z,rfl⟩ := d
    rw [mul_left_comm] at w
    have t : 2 ∣ u*z := by omega
    have := (Nat.prime_two.dvd_mul.mp t).resolve_left u₁
    omega
  by_cases x : 2 ∣ i
  · by_cases y : 2 ∣ j
    · obtain ⟨s,rfl⟩ := x
      obtain ⟨t,rfl⟩ := y
      exact ⟨s*(2*t),⟨t,by ring⟩,dvd_mul_left _ _,one _ _ (by omega) b⟩
    exact ⟨j*i,dvd_mul_left _ _,dvd_mul_right _ _,one _ _ y a⟩
  exact ⟨i*j,dvd_mul_right _ _,dvd_mul_left _ _,one _ _ x b⟩

lemma prime_like {i j : ℕ} (lo : 2 ≤ m) (hi : m ≤ 5)
    (test : ∀ k, i ∣ k → j ∣ k → m ∣ k) : m ∣ i ∨ m ∣ j := by
  by_cases e : m = 4
  · subst m
    by_contra! no
    obtain ⟨k,u,v,bad⟩ := two_not no.1 no.2
    exact bad (test k u v)
  have p : m.Prime := by interval_cases m <;> first | decide | contradiction
  exact p.dvd_mul.mp (test (i*j) (dvd_mul_right _ _) (dvd_mul_left _ _))

lemma divide_factor {i j a b : ℕ} (q : 0 < i)
    (e : i*a = j*b) (d : i ∣ j) : b ∣ a := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_assoc] at e
  exact ⟨k,by rw [Nat.eq_of_mul_eq_mul_left q e,mul_comm]⟩

lemma bound_factor {i j a b : ℕ} (q : 0 < b)
    (e : i*a = j*b) (d : b ≤ a) : i ≤ j :=
  le_of_mul_le_mul_right ((Nat.mul_le_mul_left i d).trans e.le) q

lemma fork {X Y : Subgroup G} (cx : IsCyclic X) (cy : IsCyclic Y) (ch : IsCyclic H)
    (x : Nat.card X = m * Nat.card ↥(X ⊓ Y)) (y : Nat.card Y = m * Nat.card ↥(X ⊓ Y))
    (h : Nat.card H = m * Nat.card ↥(X ⊓ Y)) (lo : 2 ≤ m) (hi : m ≤ 5) :
    X ⊓ H ≤ X ⊓ Y ∨ Y ⊓ H ≤ X ⊓ Y := by
  obtain ⟨i,ei⟩ := factor (show X ⊓ H ≤ H from inf_le_right)
  obtain ⟨j,ej⟩ := factor (show Y ⊓ H ≤ H from inf_le_right)
  have both (k : ℕ) (u : i ∣ k) (v : j ∣ k) : m ∣ k := by
    obtain ⟨g,hg,e⟩ := gen_card ch
    have a : g^k ∈ X ⊓ H := by
      obtain ⟨t,rfl⟩ := u
      rw [pow_mul]
      exact pow_mem (index_power ch inf_le_right ei hg) _
    have b : g^k ∈ Y ⊓ H := by
      obtain ⟨t,rfl⟩ := v
      rw [pow_mul]
      exact pow_mem (index_power ch inf_le_right ej hg) _
    have p : g^k ∈ X ⊓ Y := ⟨a.1,b.1⟩
    have f := orderOf_dvd_of_pow_eq_one (show g ^ (k * Nat.card ↥(X ⊓ Y)) = 1 by
      rw [pow_mul,power_card p])
    rw [e,h] at f
    exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos f
  rcases prime_like lo hi both with q|q
  · exact Or.inl (order_sub cx inf_le_left inf_le_left (divide_factor (by omega) (h.symm.trans ei) q))
  exact Or.inr (order_sub cy inf_le_left inf_le_right (divide_factor (by omega) (h.symm.trans ej) q))

lemma meet_scale (cy : IsCyclic H) (a : A ≤ H) (c : C ≤ H)
    (e : Nat.card H = m * Nat.card A) : Nat.card C ≤ m * Nat.card ↥(C ⊓ A) := by
  obtain ⟨g,hg,h⟩ := gen_card (cyclic_sub cy c)
  have d : g^m ∈ C ⊓ A := ⟨C.pow_mem hg _,index_power cy a e (c hg)⟩
  have b := orderOf_dvd_of_pow_eq_one (show g ^ (m * Nat.card ↥(C ⊓ A)) = 1 by
    rw [pow_mul,power_card d])
  rw [h] at b
  exact Nat.le_of_dvd (by
    have := Nat.card_pos (α:=H)
    rw [e] at this
    have := Nat.pos_of_mul_pos_right this
    exact Nat.mul_pos this Nat.card_pos) b

lemma meet_half (cy : IsCyclic H) (a : A ≤ H) (c : C ≤ H)
    (e : Nat.card H = 2 * Nat.card A) (live : ¬C ≤ A) :
    Nat.card C = 2 * Nat.card ↥(C ⊓ A) := by
  have h := meet_scale cy a c e
  have l := strict_size (show C ⊓ A ≤ C from inf_le_left) (fun s => live (s.trans inf_le_right))
  obtain ⟨k,d⟩ := factor (show C ⊓ A ≤ C from inf_le_left)
  have t := min_factor d l
  exact le_antisymm h ((Nat.mul_le_mul_right _ t).trans d.ge)

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

def block (H : Subgroup G) (x : Ω) :=
  univ.filter (fun y => ∃ a ∈ H, a • x = y)

@[simp] lemma mem_block : y ∈ block A x ↔ ∃ a ∈ A, a • x = y := by simp [block]

lemma smul_block {a : G} (ha : a ∈ A) (x : Ω) : a • x ∈ block A x :=
  mem_block.mpr ⟨_,ha,rfl⟩

@[simp] lemma refl_block (A : Subgroup G) (x : Ω) : x ∈ block A x :=
  mem_block.mpr ⟨_,A.one_mem,one_smul _ _⟩

lemma back (h : y ∈ block A x) : x ∈ block A y := by
  obtain ⟨a,ha,rfl⟩ := mem_block.mp h
  exact mem_block.mpr ⟨_,A.inv_mem ha,inv_smul_smul a x⟩

lemma chain (h : y ∈ block A x) (t : z ∈ block A y) : z ∈ block A x := by
  obtain ⟨a,ha,rfl⟩ := mem_block.mp h
  obtain ⟨b,hb,rfl⟩ := mem_block.mp t
  exact mem_block.mpr ⟨_,A.mul_mem hb ha,mul_smul _ _ _⟩

lemma block_eq (h : y ∈ block A x) : block A x = block A y :=
  Subset.antisymm (fun _ hy => chain (back h) hy) (fun _ hy => chain h hy)

lemma disjoint_block (h : y ∉ block A x) : Disjoint (block A x) (block A y) :=
  disjoint_left.mpr fun _ a b => h (chain a (back b))

lemma block_mono (e : A ≤ B) (x : Ω) : block A x ⊆ block B x := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_block.mp hi
  exact smul_block (e ha) _

def Unbound (H : Subgroup G) (Ω : Type) [MulAction G Ω] :=
  ∀ (x : Ω) {a b : G}, a ∈ H → b ∈ H → a • x = b • x → a = b

lemma Unbound.sub (h : Unbound H Ω) (s : A ≤ H) : Unbound A Ω :=
  fun x _ _ a b => h x (s a) (s b)

lemma Unbound.count (h : Unbound H Ω) (x : Ω) : (block H x).card = Nat.card H := by
  let _ := Fintype.ofFinite H
  let f : H → Ω := fun g => g.val • x
  have inj : Function.Injective f := fun a b e => Subtype.ext (h x a.property b.property e)
  have he : block H x = univ.image f := by
    ext y
    rw [mem_block,mem_image]
    exact ⟨fun ⟨a,p,q⟩ => ⟨⟨a,p⟩,mem_univ _,q⟩,fun ⟨a,_,q⟩ => ⟨a.val,a.property,q⟩⟩
  rw [he,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card]

lemma Unbound.inter (h : Unbound H Ω) (a : A ≤ H) (b : B ≤ H) (x : Ω) :
    block A x ∩ block B x = block (A ⊓ B) x := by
  apply Subset.antisymm _ (subset_inter (block_mono inf_le_left _) (block_mono inf_le_right _))
  intro y hy
  obtain ⟨u,v⟩ := mem_inter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_block.mp u
  obtain ⟨j,hj,e⟩ := mem_block.mp v
  obtain rfl := h x (b hj) (a hi) e
  exact smul_block (show _ ∈ A ⊓ B from ⟨hi,hj⟩) _

lemma Unbound.two (h : Unbound H Ω) (e : Fintype.card Ω = 2 * Nat.card H)
    (n : y ∉ block H x) (z : Ω) : z ∈ block H x ∨ z ∈ block H y := by
  have eq : block H x ∪ block H y = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint (disjoint_block n),h.count,h.count,card_univ,e,two_mul]
  exact mem_union.mp (eq.symm ▸ (mem_univ z))

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

structure Wheel (H : Subgroup G) (Ω : Type) [Fintype Ω] [MulAction G Ω] : Prop where
  cy : IsCyclic H
  size : Nat.card H = Fintype.card Ω
  reg : Unbound H Ω

def Share (A C : Subgroup G) (Ω : Type) [Fintype Ω] [MulAction G Ω] :=
  ∃ H, Wheel H Ω ∧ A ≤ H ∧ C ≤ H

lemma Share.symm (p : Share A C Ω) : Share C A Ω := by
  obtain ⟨H,z,a,c⟩ := p
  exact ⟨H,z,c,a⟩

lemma Share.reg (p : Share A C Ω) : Unbound C Ω := by
  obtain ⟨H,z,_,c⟩ := p
  exact z.reg.sub c

lemma Share.cyclic (p : Share A C Ω) : IsCyclic C := by
  obtain ⟨H,z,_,c⟩ := p
  exact cyclic_sub z.cy c

lemma Share.order (p : Share A C Ω) : ∃ k, Fintype.card Ω = k * Nat.card C := by
  obtain ⟨H,z,_,c⟩ := p
  rw [←z.size]
  exact factor c

lemma Share.dvd (p : Share A C Ω) (e : Nat.card C ∣ Nat.card A) : C ≤ A := by
  obtain ⟨H,z,a,c⟩ := p
  exact order_sub z.cy c a e

lemma Share.apart (p : Share A C Ω) (eq : Fintype.card Ω = m * Nat.card A)
    (lo : 0 < m) (small : Nat.card C ≤ Nat.card A) (act : ¬C ≤ A) :
    (m+1) * Nat.card C ≤ Fintype.card Ω := by
  obtain ⟨j,hj⟩ := p.order
  have b := bound_factor Nat.card_pos (eq.symm.trans hj) small
  have e : m ≠ j := by
    rintro rfl
    exact act (p.dvd (divide_factor lo (eq.symm.trans hj) dvd_rfl))
  exact (Nat.mul_le_mul_right _ (by omega : m+1 ≤ j)).trans hj.ge

lemma Share.out_count (p : Share A C Ω) (eq : Fintype.card Ω = m * Nat.card A) (x : Ω) :
    m * (block C x \ block A x).card + Nat.card C ≤ m * Nat.card C := by
  obtain ⟨H,z,a,c⟩ := p
  have b := meet_scale z.cy a c (z.size.trans eq)
  have f := card_sdiff_add_card_inter (block C x) (block A x)
  rw [z.reg.inter c a,(z.reg.sub (inf_le_left.trans c)).count,(z.reg.sub c).count] at f
  have t := congrArg (fun y => m*y) f
  rw [mul_add] at t
  omega

lemma Share.half (p : Share A C Ω) (eq : Fintype.card Ω = 2 * Nat.card A)
    (act : ¬C ≤ A) : Nat.card C = 2 * Nat.card ↥(C ⊓ A) := by
  obtain ⟨H,z,a,c⟩ := p
  exact meet_half z.cy a c (z.size.trans eq) act

lemma Share.power_odd (p : Share A C Ω) (eq : Fintype.card Ω = 2 * Nat.card A)
    (act : ¬C ≤ A) : ∃ d, Odd d ∧ ∀ g ∈ A, g^d ∈ C ⊓ A := by
  obtain ⟨d,e⟩ := p.order
  have odd : ¬2 ∣ d := fun v => act (p.dvd (divide_factor (by decide) (eq.symm.trans e) v))
  obtain ⟨H,z,a,c⟩ := p
  exact ⟨d,Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp odd),fun g hg =>
    ⟨index_power z.cy c (z.size.trans e) (a hg),A.pow_mem hg d⟩⟩

lemma Share.shift (p : Share A C Ω) {a : G} (ha : a ∈ A)
    (x y : Ω) : a • y ∈ block C (a • x) ↔ y ∈ block C x := by
  obtain ⟨H,z,s,t⟩ := p
  have := z.cy
  have he (c : G) (hc : c ∈ C) : c • (a • x) = a • (c • x) := by
    rw [←mul_smul,←mul_smul]
    have eq : c*a = a*c := congrArg Subtype.val
      ((inferInstance : IsMulCommutative H).is_comm.comm (⟨c,t hc⟩ : H) (⟨a,s ha⟩ : H))
    rw [eq]
  rw [mem_block,mem_block]
  constructor
  · rintro ⟨c,hc,e⟩
    rw [he c hc] at e
    exact ⟨c,hc,MulAction.injective a e⟩
  rintro ⟨c,hc,rfl⟩
  exact ⟨c,hc,he _ hc⟩

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

structure Frame (A B C D : Subgroup G) (Ω : Type) [Fintype Ω] [MulAction G Ω] : Prop where
  ac : Share A C Ω
  bc : Share B C Ω
  ad : Share A D Ω
  bd : Share B D Ω
  b : Nat.card B ≤ Nat.card A
  c : Nat.card C ≤ Nat.card A
  d : Nat.card D ≤ Nat.card A
  cover : ∀ x y : Ω, y ∈ block A x ∨ y ∈ block B x ∨ y ∈ block C x ∨ y ∈ block D x

lemma Frame.flip (p : Frame A B C D Ω) : Frame A B D C Ω :=
  ⟨p.ad,p.bd,p.ac,p.bc,p.b,p.d,p.c,fun x y => by have := p.cover x y; tauto⟩

def spill (A B C : Subgroup G) (x : Ω) := block C x \ (block A x ∪ block B x)

lemma spill_pos (A B C : Subgroup G) (x : Ω) (h : 0 < (spill A B C x).card) :
    ¬ C ≤ A ∧ ¬ C ≤ B := by
  obtain ⟨y,hy⟩ := card_pos.mp h
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  exact ⟨fun s => b (mem_union_left _ (block_mono s _ a)),
    fun s => b (mem_union_right _ (block_mono s _ a))⟩

lemma spill_out (A B C : Subgroup G) (x : Ω) :
    (spill A B C x).card ≤ (block C x \ block A x).card :=
  card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)

lemma Frame.budget (p : Frame A B C D Ω) (x : Ω) :
    Fintype.card Ω ≤ Nat.card A + (block B x \ block A x).card +
      (spill A B C x).card + (spill A B D x).card := by
  have sub : univ ⊆ block A x ∪ (block B x \ block A x) ∪ spill A B C x ∪ spill A B D x := by
    intro y _
    have := p.cover x y
    simp only [spill,mem_union,mem_sdiff]
    tauto
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at a
  have := card_union_le (block A x) (block B x \ block A x)
  have := card_union_le (block A x ∪ block B x \ block A x) (spill A B C x)
  have := p.ac.symm.reg.count x
  omega

lemma Frame.b_loss (p : Frame A B C D Ω) (x : Ω) :
    (block B x \ block A x).card < Nat.card B := by
  have a := card_sdiff_add_card_inter (block B x) (block A x)
  rw [p.bc.symm.reg.count] at a
  have := card_pos.mpr (show (block B x ∩ block A x).Nonempty from
    ⟨x,mem_inter.mpr ⟨refl_block _ _,refl_block _ _⟩⟩)
  omega

lemma Frame.spill_max (p : Frame A B C D Ω) (x : Ω) : (spill A B C x).card ≤ Nat.card C :=
  (card_le_card (show spill A B C x ⊆ block C x from sdiff_subset)).trans (p.ac.reg.count _).le

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

lemma Frame.small3 (p : Frame A B C D Ω) (e : Fintype.card Ω = 3 * Nat.card A) (x : Ω) :
    6 * (spill A B C x).card ≤ Fintype.card Ω := by
  by_contra! h
  have act := (spill_pos A B C x (by omega)).1
  have := p.ac.apart e (by decide) p.c act
  have := p.ac.out_count e x
  have := spill_out A B C x
  omega

lemma Frame.two (p : Frame A B C D Ω) (x : Ω) (e : Fintype.card Ω = m * Nat.card A)
    (lo : 2 ≤ m) : Fintype.card Ω = 2 * Nat.card A := by
  have a := p.budget x
  have b := p.b_loss x
  have := p.b
  have le : m < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (Nat.card A) h
    have := p.spill_max x
    have := p.flip.spill_max x
    have := p.c
    have := p.d
    omega
  by_cases t : m = 3
  · subst m
    have := p.small3 e x
    have := p.flip.small3 e x
    omega
  rwa [show m = 2 by omega] at e

lemma Frame.small2 (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A) (x : Ω) :
    6 * (spill A B C x).card ≤ Fintype.card Ω ∧
    (6 * (spill A B C x).card = Fintype.card Ω → Fintype.card Ω = 3 * Nat.card C ∧ ¬C ≤ B) := by
  have q : 0 < Fintype.card Ω := by rw [e]; exact Nat.mul_pos (by decide) Nat.card_pos
  by_cases a : 0 < (spill A B C x).card
  · obtain ⟨act,b⟩ := spill_pos _ _ _ _ a
    have := p.ac.apart e (by decide) p.c act
    have := p.ac.out_count e x
    have := spill_out A B C x
    exact ⟨by omega,fun _ => ⟨by omega,b⟩⟩
  omega

lemma Frame.reach (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A) (x : Ω) :
    Fintype.card Ω ≤ 6 * (block B x \ block A x).card ∧
    ∃ y ∈ block B x, y ∉ block A x := by
  have a := p.budget x
  have b := (p.small2 e x).1
  have c := (p.flip.small2 e x).1
  have q := Nat.card_pos (α:=A)
  exact ⟨by omega,by
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (block B x \ block A x).card)
    exact ⟨y,mem_sdiff.mp hy⟩⟩

lemma Frame.compare (p : Frame A B C D Ω) (size : Fintype.card Ω = 2 * Nat.card A) {x y : Ω}
    (h : y ∈ block B x) (t : y ∉ block A x) :
    (block B x \ block A x).card + (block B y \ block A y).card ≤ Nat.card B := by
  have e := block_eq h
  have a := card_sdiff_add_card_inter (block B x) (block A x)
  have b := card_sdiff_add_card_inter (block B y) (block A y)
  have sub : block B x \ block A x ⊆ block B y ∩ block A y := by
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨e ▸ u,(p.ac.symm.reg.two size t z).resolve_left v⟩
  have := card_le_card sub
  have := p.bc.symm.reg.count y
  omega

lemma Frame.twoB (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A) (x : Ω) :
    Fintype.card Ω = 2 * Nat.card B := by
  obtain ⟨le,y,h,t⟩ := p.reach e x
  have b := p.compare e h t
  have z := (p.reach e y).1
  obtain ⟨k,g⟩ := p.bc.symm.order
  have u := p.b
  have v := Nat.card_pos (α:=B)
  have f : k ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_right (Nat.card B) (show 4 ≤ k by omega)
    omega
  have d := bound_factor v (e.symm.trans g) u
  by_cases eq : k = 2
  · rwa [eq] at g
  rw [show k = 3 by omega] at g
  have a := p.budget x
  obtain ⟨c,j⟩ := p.small2 e x
  have := (p.flip.small2 e x).1
  obtain ⟨s,w⟩ := j (by omega)
  exact (w (p.bc.dvd (dvd_of_eq (by omega)))).elim

lemma Frame.live (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A) (x : Ω) :
    ¬ C ≤ A ∧ ¬ C ≤ B := by
  obtain ⟨le,y,h,t⟩ := p.reach e x
  have b := p.compare e h t
  have a := p.budget x
  have z := p.budget y
  have := (p.flip.small2 e x).1
  have := (p.flip.small2 e y).1
  have v := Nat.card_pos (α:=B)
  have u := p.b
  by_cases w : 0 < (spill A B C x).card
  · exact spill_pos _ _ _ _ w
  exact spill_pos _ _ _ y (by omega)

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

lemma Frame.equal_part (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A) (x : Ω) :
    C ⊓ A = C ⊓ B := by
  obtain ⟨u,v⟩ := p.live e x
  have a := p.ac.half e u
  have b := p.bc.half (p.twoB e x) v
  exact le_antisymm (order_sub p.ac.cyclic inf_le_left inf_le_left (dvd_of_eq (by omega)))
    (order_sub p.ac.cyclic inf_le_left inf_le_left (dvd_of_eq (by omega)))

lemma Frame.inside (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A)
    (b : y ∈ block B x) (t : y ∈ block C x) : y ∈ block A x := by
  have z : y ∈ block (C ⊓ B) x := by
    obtain ⟨H,w,u,v⟩ := p.bc
    rw [←w.reg.inter v u]
    exact mem_inter.mpr ⟨t,b⟩
  rw [←p.equal_part e x] at z
  exact block_mono inf_le_right _ z

lemma Frame.out_shift (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A)
    {a : G} (ha : a ∈ A) (h : y ∈ block B x) (ne : y ∉ block A x) :
    a • y ∈ block B (a • x) := by
  rcases p.cover (a • x) (a • y) with q|q|q|q
  · have u := smul_block ha x
    have v := smul_block ha y
    exact (ne (chain (chain u q) (back v))).elim
  · exact q
  · exact (ne (p.inside e h ((p.ac.shift ha _ _).mp q))).elim
  exact (ne (p.flip.inside e h ((p.ad.shift ha _ _).mp q))).elim

lemma Frame.shift (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A)
    {a : G} (ha : a ∈ A) (h : y ∈ block B x) :
    a • y ∈ block B (a • x) := by
  by_cases q : y ∈ block A x
  · obtain ⟨z,hz,n⟩ := (p.reach e x).2
    exact chain (p.out_shift e ha hz n) (back (p.out_shift e ha (chain (back h) hz)
      (by rwa [←block_eq q])))
  exact p.out_shift e ha h q

lemma Frame.square (p : Frame A B C D Ω) (e : Fintype.card Ω = 2 * Nat.card A)
    {a : G} (ha : a ∈ A) (x : Ω) : a^2 • x ∈ block B x := by
  rw [sq,mul_smul]
  by_cases h : a • x ∈ block B x
  · exact chain h (p.shift e ha h)
  apply (p.bc.symm.reg.two (p.twoB e x) h _).resolve_right
  intro u
  have t := p.shift e (A.inv_mem ha) u
  simp only [inv_smul_smul] at t
  exact h t

lemma Frame.impossible (p : Frame A B C D Ω) (x : Ω) (size : Nat.card A < Fintype.card Ω) :
    False := by
  obtain ⟨m,hm⟩ := p.ac.symm.order
  have lo : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp at hm <;> omega
  have e := p.two x hm lo
  have h := p.twoB e x
  obtain ⟨d,hd,z⟩ := p.ac.power_odd e (p.live e x).1
  have sub : block A x ⊆ block B x := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_block.mp hy
    have ab : a^d ∈ B := by
      have u := z a ha
      rw [p.equal_part e x] at u
      exact u.2
    obtain ⟨j,rfl⟩ := hd
    have u (k : ℕ) : a^(2*k+1) • x ∈ block B (a • x) := by
      induction k with
      | zero => simpa only [mul_zero,zero_add,pow_one] using refl_block B (a • x)
      | succ k ih =>
        rw [show 2*(k+1)+1 = 2+(2*k+1) by omega,pow_add,mul_smul]
        exact chain ih (p.square e ha _)
    exact chain (smul_block ab x) (back (u j))
  have eq := eq_of_subset_of_card_le sub (by rw [p.ac.symm.reg.count,p.bc.symm.reg.count]; omega)
  obtain ⟨y,hy,ne⟩ := (p.reach e x).2
  exact ne (eq.symm ▸ hy)



end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

variable {P Q X Y : Subgroup G}

structure Six (P Q X Y : Subgroup G) (Ω : Type) [Fintype Ω] [MulAction G Ω] : Prop where
  p : Wheel P Ω
  q : Wheel Q Ω
  x : Wheel X Ω
  y : Wheel Y Ω
  ne : P ≠ Q
  opp : Nat.card ↥(X ⊓ Y) ≤ Nat.card ↥(P ⊓ Q)
  px : Nat.card ↥(P ⊓ X) ≤ Nat.card ↥(P ⊓ Q)
  py : Nat.card ↥(P ⊓ Y) ≤ Nat.card ↥(P ⊓ Q)
  qx : Nat.card ↥(Q ⊓ X) ≤ Nat.card ↥(P ⊓ Q)
  qy : Nat.card ↥(Q ⊓ Y) ≤ Nat.card ↥(P ⊓ Q)
  cover : ∀ a b : Ω, b ∈ block (P ⊓ Q) a ∨ b ∈ block (X ⊓ Y) a ∨
    b ∈ block (P ⊓ X) a ∨ b ∈ block (Q ⊓ X) a ∨
    b ∈ block (P ⊓ Y) a ∨ b ∈ block (Q ⊓ Y) a

lemma Six.less (u : Six P Q X Y Ω) : Nat.card ↥(P ⊓ Q) < Fintype.card Ω := by
  rw [←u.p.size]
  apply strict_size inf_le_left
  intro le
  exact u.ne (eq_of_le_of_card_ge (le.trans inf_le_right) (u.q.size.trans u.p.size.symm).le)

lemma Six.factor5 (u : Six P Q X Y Ω) (a : Ω) :
    ∃ m : ℕ, Fintype.card Ω = m * Nat.card ↥(P ⊓ Q) ∧ 2 ≤ m ∧ m ≤ 5 := by
  have pq := u.p.reg.sub (show P ⊓ Q ≤ P from inf_le_left)
  have xy := u.x.reg.sub (show X ⊓ Y ≤ X from inf_le_left)
  have span : univ ⊆ (block (P ⊓ Q) a ∪ block (X ⊓ Y) a) ∪
      ((block (P ⊓ X) a ∪ block (Q ⊓ X) a) ∪ (block (P ⊓ Y) a ∪ block (Q ⊓ Y) a)) := by
    intro b _
    simp only [mem_union]
    have := u.cover a b
    tauto
  have bound := (card_le_card span).trans (card_union_le _ _)
  rw [card_univ] at bound
  have first := card_union_add_card_inter (block (P ⊓ Q) a) (block (X ⊓ Y) a)
  have pos := card_pos.mpr (show (block (P ⊓ Q) a ∩ block (X ⊓ Y) a).Nonempty from
    ⟨a,mem_inter.mpr ⟨refl_block _ _,refl_block _ _⟩⟩)
  rw [pq.count,xy.count] at first
  have last := card_union_le (block (P ⊓ X) a ∪ block (Q ⊓ X) a)
    (block (P ⊓ Y) a ∪ block (Q ⊓ Y) a)
  have z (H) (w : Wheel H Ω) : (block (P ⊓ H) a ∪ block (Q ⊓ H) a).card ≤
      Nat.card ↥(P ⊓ H) + Nat.card ↥(Q ⊓ H) := by
    apply (card_union_le _ _).trans
    rw [(w.reg.sub (show P ⊓ H ≤ H from inf_le_right)).count,
      (w.reg.sub (show Q ⊓ H ≤ H from inf_le_right)).count]
  have := z X u.x
  have := z Y u.y
  have := u.opp
  have := u.px
  have := u.py
  have := u.qx
  have := u.qy
  obtain ⟨m,e⟩ := factor (show P ⊓ Q ≤ P from inf_le_left)
  have d := min_factor e (u.p.size.symm ▸ u.less)
  rw [u.p.size] at e
  refine ⟨m,e,d,?_⟩
  by_contra! h
  have := Nat.mul_le_mul_right (Nat.card ↥(P ⊓ Q)) (show 6 ≤ m from h)
  omega

lemma choose_third (p : Wheel P Ω) (q : Wheel Q Ω) (h : Wheel H Ω)
    (e : Fintype.card Ω = m * Nat.card ↥(P ⊓ Q)) (lo : 2 ≤ m) (hi : m ≤ 5)
    (a : Nat.card ↥(P ⊓ H) ≤ Nat.card ↥(P ⊓ Q))
    (b : Nat.card ↥(Q ⊓ H) ≤ Nat.card ↥(P ⊓ Q)) :
    ∃ C : Subgroup G, Share (P ⊓ Q) C Ω ∧ C ≤ H ∧ Nat.card C ≤ Nat.card ↥(P ⊓ Q) ∧
      ∀ x y : Ω, (y ∈ block (P ⊓ H) x ∨ y ∈ block (Q ⊓ H) x) →
        y ∈ block (P ⊓ Q) x ∨ y ∈ block C x := by
  rcases fork p.cy q.cy h.cy (p.size.trans e) (q.size.trans e) (h.size.trans e) lo hi with f|f
  · exact ⟨Q ⊓ H,⟨Q,q,inf_le_right,inf_le_left⟩,inf_le_right,b,
      fun x _ w => w.imp (fun y => block_mono f x y) id⟩
  exact ⟨P ⊓ H,⟨P,p,inf_le_left,inf_le_left⟩,inf_le_right,a,
      fun x _ w => w.symm.imp (fun y => block_mono f x y) id⟩

lemma Six.impossible (u : Six P Q X Y Ω) (a : Ω) : False := by
  obtain ⟨m,e,lo,hi⟩ := u.factor5 a
  obtain ⟨C,c,cs,ce,cp⟩ := choose_third u.p u.q u.x e lo hi u.px u.qx
  obtain ⟨D,d,ds,de,dp⟩ := choose_third u.p u.q u.y e lo hi u.py u.qy
  have t : Frame (P ⊓ Q) (X ⊓ Y) C D Ω := by
    refine ⟨c,⟨X,u.x,inf_le_left,cs⟩,d,⟨Y,u.y,inf_le_right,ds⟩,u.opp,ce,de,?_⟩
    intro x y
    have := cp x y
    have := dp x y
    have := u.cover x y
    tauto
  exact t.impossible a u.less

end
end Gillibert.Confluence.Cover
end

section
namespace Gillibert.Confluence.Cover
open Finset Subgroup
open scoped Classical
noncomputable section

variable {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    {H A B C D : Subgroup G} {n m : ℕ} {x y z : Ω}

lemma label4 (i j : Fin 4) (ne : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∀ a : Fin 4, a = i ∨ a = j ∨ a = k ∨ a = l := by
  revert i j
  decide +kernel

theorem uncoupled [Nonempty Ω] (t : Fin 4 → Subgroup G) (inj : Function.Injective t)
    (wheel : ∀ i, Wheel (t i) Ω) :
    ∃ a b : Ω, ∀ i j, i ≠ j → b ∉ block (t i ⊓ t j) a := by
  by_contra! h
  let L := (univ : Finset (Fin 4 × Fin 4)).filter (fun x => x.1 ≠ x.2)
  obtain ⟨⟨i,j⟩,e,best⟩ := L.exists_max_image (fun z => Nat.card ↥(t z.1 ⊓ t z.2))
    ⟨(0,1),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  have ne : i ≠ j := (mem_filter.mp e).2
  obtain ⟨k,l,ik,il,jk,jl,kl,all⟩ := label4 i j ne
  have le (x y : Fin 4) (n : x ≠ y) : Nat.card ↥(t x ⊓ t y) ≤ Nat.card ↥(t i ⊓ t j) :=
    best (x,y) (mem_filter.mpr ⟨mem_univ _,n⟩)
  have f : Six (t i) (t j) (t k) (t l) Ω := by
    refine ⟨wheel _,wheel _,wheel _,wheel _,fun b => ne (inj b),le _ _ kl,le _ _ ik,le _ _ il,
      le _ _ jk,le _ _ jl,?_⟩
    intro x y
    obtain ⟨u,v,n,m⟩ := h x y
    have swap : y ∈ block (t v ⊓ t u) x := by rw [inf_comm]; exact m
    rcases all u with rfl|rfl|rfl|rfl <;> rcases all v with rfl|rfl|rfl|rfl <;> tauto
  exact f.impossible (Classical.arbitrary Ω)



end
end Gillibert.Confluence.Cover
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
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype A]

def shades (U : Space (Signals A)) (i : Bool) (x : A) : U → Bit :=
  fun f => f.val x i

def classes {D : Type} (p : A → D) := (univ.image p).card

theorem classes_pos [Nonempty A] {D : Type} (p : A → D) : 0 < classes p :=
  card_pos.mpr (univ_nonempty.image _)

theorem classes_le {D : Type} (p : A → D) : classes p ≤ Fintype.card A :=
  card_image_le.trans (le_of_eq card_univ)

def fullShade (U : Space (Signals A)) (x : A) : Bool → U → Bit :=
  fun i => shades U i x

theorem dim_estimate {B C : Type} (U : Space (Signals A)) (p : A → B) (q : A → C)
    (hp : ∀ x y, p x = p y → shades U false x = shades U false y)
    (hq : ∀ x y, q x = q y → shades U true x = shades U true y) :
    finrank Bit U ≤ classes p + classes q := by
  let X := (univ.image p)
  let Y := (univ.image q)
  have ex (i : X) : ∃ x, p x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  have ey (i : Y) : ∃ x, q x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  choose x hx using ex
  choose y hy using ey
  let T : U →ₗ[Bit] (↥X → Bit) × (↥Y → Bit) :=
    { toFun := fun f => (fun i => f.val (x i) false,fun i => f.val (y i) true)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    funext a i
    cases i
    · let j : X := ⟨p a, mem_image_of_mem p (mem_univ _)⟩
      change shades U false a f = shades U false a g
      rw [← hp (x j) a (hx j)]
      exact congrFun (congrArg Prod.fst h) j
    · let j : Y := ⟨q a, mem_image_of_mem q (mem_univ _)⟩
      change shades U true a f = shades U true a g
      rw [← hq (y j) a (hy j)]
      exact congrFun (congrArg Prod.snd h) j
  have h := T.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] at h

theorem full_dim (U : Space (Signals A)) : finrank Bit U ≤ 2 * classes (fullShade U) := by
  rw [two_mul]
  exact dim_estimate U _ _ (fun _ _ h => congrFun h false) (fun _ _ h => congrFun h true)

variable (l r : E → A)

def offer (F : E → Prop) (e : E) : Set (ChoiceEdge A) :=
  {u | u.2.1 = l e ∧ u.2.2 = r e ∧ (F e → u.1 = true)}

omit [Fintype A] in
theorem visible [Fintype E] {U : Space (Signals A)} {e : E} (F : E → Prop) (i : Bool)
    (hi : F e → i = true) (h : shades U i (l e) ≠ shades U i (r e)) :
    e ∈ seen kernels (offer l r F) U := by
  refine (mem_seen _ _).mpr ⟨(i,l e,r e),⟨rfl,rfl,hi⟩,?_⟩
  intro sub
  exact h (funext fun f => sub f.property)

theorem split_colors [Fintype E] [Nonempty A] (F : E → Prop)
    (bd : Bound kernels (offer l r F) 2) :
    ∃ c : E → Bool, (∀ e, F e → c e = true) ∧ ∀ i, LinkedBy c l r i := by
  obtain ⟨p,hp,hd⟩ := select _ _ bd (fun e => ⟨(true,l e,r e),rfl,rfl,fun _ => rfl⟩)
  refine ⟨fun e => (p e).1,fun e => (hp e).2.2,?_⟩
  have h := linked_of_dim p hd
  rw [show (fun e => (p e).2.1) = l from funext fun e => (hp e).1,
    show (fun e => (p e).2.2) = r from funext fun e => (hp e).2.1] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def cross {B : Type} (p : A → B) : Finset E :=
  univ.filter (fun e => p (l e) ≠ p (r e))

def boundary (s : Finset A) : Finset E :=
  univ.filter (fun e => ¬(l e ∈ s ↔ r e ∈ s))

def sites (a : A) : Finset E := univ.filter (fun e => l e = a ∨ r e = a)

@[simp] theorem mem_cross {B : Type} {p : A → B} {e : E} :
    e ∈ cross l r p ↔ p (l e) ≠ p (r e) := by simp [cross]

@[simp] theorem mem_boundary {s : Finset A} {e : E} :
    e ∈ boundary l r s ↔ ¬ (l e ∈ s ↔ r e ∈ s) := by simp [boundary]

@[simp] theorem mem_sites {a : A} {e : E} :
    e ∈ sites l r a ↔ l e = a ∨ r e = a := by simp [sites]

variable [Fintype A]

def Proper (s : Finset A) := s.Nonempty ∧ sᶜ.Nonempty
def Tough (d : ℕ) := ∀ s : Finset A, Proper s → d ≤ (boundary l r s).card

theorem fiber_proper {B : Type} {p : A → B} (hp : 2 ≤ classes p) {b : B}
    (hb : b ∈ univ.image p) : Proper (univ.filter fun a => p a = b) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  refine ⟨⟨x,by simp⟩,?_⟩
  by_contra hn
  have t : univ.image p ⊆ {p x} := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_contra bad
    exact hn ⟨y,by simpa using bad⟩
  have := card_le_card t
  rw [card_singleton] at this
  unfold classes at hp
  omega

theorem total_cross {B : Type} (p : A → B) :
    ∑ i ∈ univ.image p, (boundary l r (univ.filter fun a => p a = i)).card =
    2 * (cross l r p).card := by
  let T := univ.image p
  let link (i : B) (e : E) := if ¬(p (l e) = i ↔ p (r e) = i) then 1 else 0
  have each (e : E) : ∑ i ∈ T, link i e =
      if p (l e) ≠ p (r e) then 2 else 0 := by
    by_cases h : p (l e) = p (r e)
    · simp [link,h]
    have hl := mem_image_of_mem p (mem_univ (l e))
    have hr := mem_image_of_mem p (mem_univ (r e))
    have hlink (i : B) : link i e =
        (if p (l e) = i then 1 else 0) + (if p (r e) = i then 1 else 0) := by
      unfold link
      split_ifs <;> grind
    simp_rw [hlink]
    simp [sum_add_distrib,T,h,hl,hr]
  calc
    _ = ∑ i ∈ T, ∑ e, link i e := by
      simp only [boundary,link,sum_boole,T,mem_filter,mem_univ,true_and,Nat.cast_id]
    _ = ∑ e, if p (l e) ≠ p (r e) then 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => each e
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem cross_bound {d : ℕ} (ht : Tough l r d) {B : Type} (p : A → B)
    (hp : 2 ≤ classes p) : d * classes p ≤ 2 * (cross l r p).card := by
  rw [← total_cross]
  have h := sum_le_sum (s := univ.image p) (f := fun _ => d)
    (fun _ hi => ht _ (fiber_proper hp hi))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

abbrev Four := Bool × Bool
abbrev Mask := Four → Bool

def socket (b : Bool) (x y : Bool) : Four := if b then (y,x) else (x,y)

def pairCost (p : Mask) (b x : Bool) : ℕ :=
  if p (socket b x false) = p (socket b x true) then 0 else 1

def bits (p : Mask) : ℕ :=
  (p (false,false)).toNat + (p (false,true)).toNat + (p (true,false)).toNat +
  (p (true,true)).toNat

def fee (b : Option Bool) (p : Mask) : ℕ :=
  match b with
  | none => min (bits p) (4 - bits p)
  | some i => pairCost p i false + pairCost p i true

def table (a b c d : Bool) : Mask := fun i =>
  if i.1 then (if i.2 then d else c) else (if i.2 then b else a)

theorem tabulate (p : Mask) : ∃ a b c d, p = table a b c d := by
  refine ⟨p (false,false),p (false,true),p (true,false),p (true,true),?_⟩
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> rfl

theorem fee_basic (p : Mask) (i : Bool) :
    (fee (some i) p = fee none p ∨ fee (some i) p + 2 = fee none p) ∧
    fee none p % 2 = bits p % 2 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d i
  decide

theorem fee_sub (o : Option Bool) (p q : Mask) :
    fee o (fun i => p i && q i) + fee o (fun i => p i || q i) ≤ fee o p + fee o q := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert o a b c d e f g h
  decide

theorem fee_strict (p q : Mask)
    (hp : fee (some false) p + 2 = fee none p)
    (hq : fee (some true) q + 2 = fee none q) :
    fee none (fun i => p i && q i) + fee none (fun i => p i || q i) <
      fee none p + fee none q ∧
    0 < bits (fun i => p i && q i) ∧ bits (fun i => p i || q i) < 4 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert a b c d e f g h
  decide

theorem bits_sum (p : Mask) : bits p = ∑ i, (p i).toNat := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,bits]
  omega

theorem fee_zero (p : Mask) : fee none p = 0 ↔ (∀ i, p i = p (false,false)) := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d
  decide

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} [Fintype Z] (d : Z → Four → D)

def mask (s : Finset D) (z : Z) : Mask := fun i => decide (d z i ∈ s)

def bill (o : Z → Option Bool) (s : Finset D) := ∑ z, fee (o z) (mask d s z)

omit [Fintype Z] in
theorem mask_and (s t : Finset D) (z : Z) :
    mask d (s ∩ t) z = fun i => mask d s z i && mask d t z i := by
  ext i; simp [mask]

omit [Fintype Z] in
theorem mask_or (s t : Finset D) (z : Z) :
    mask d (s ∪ t) z = fun i => mask d s z i || mask d t z i := by
  ext i; simp [mask]

theorem bill_sub (o : Z → Option Bool) (s t : Finset D) :
    bill d o (s ∩ t) + bill d o (s ∪ t) ≤ bill d o s + bill d o t := by
  unfold bill
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [mask_and, mask_or]
  exact fee_sub _ _ _

def assign (o : Z → Option Bool) (x : Z) (a : Bool) :=
  fun z => if z = x then some a else o z

theorem bill_change (o : Z → Option Bool) (x : Z) (hx : o x = none) (a : Bool) (s : Finset D) :
    bill d (assign o x a) s + fee none (mask d s x) =
    bill d o s + fee (some a) (mask d s x) := by
  let R := univ.erase x
  have he : ∑ z ∈ R, fee (assign o x a z) (mask d s z) =
      ∑ z ∈ R, fee (o z) (mask d s z) := by
    refine sum_congr rfl fun z hz => ?_
    simp [assign,(mem_erase.mp hz).1]
  unfold bill
  rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ (fun z => fee (o z) (mask d s z)) (mem_univ x)]
  simp only [R] at he
  rw [he,hx,show assign o x a x = some a by simp [assign]]
  omega

variable [Fintype D]

def Sound (k : ℕ) (o : Z → Option Bool) :=
  ∀ s : Finset D, Proper s → k ≤ bill d o s ∧ Even (bill d o s)

theorem obstruction {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) (a : Bool) (bad : ¬Sound d k (assign o x a)) :
    ∃ s : Finset D, Proper s ∧ bill d o s = k ∧
      fee (some a) (mask d s x) + 2 = fee none (mask d s x) := by
  unfold Sound at bad
  push Not at bad
  obtain ⟨s,hs,n⟩ := bad
  have h := bill_change d o x hx a s
  obtain ⟨lower,par⟩ := ok s hs
  have hh := (fee_basic (mask d s x) a).1
  refine ⟨s,hs,?_⟩
  simp only [Nat.even_iff] at par even n
  omega

theorem one_split {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) : ∃ a : Bool, Sound d k (assign o x a) := by
  by_contra! h
  obtain ⟨s,hs,se,sf⟩ := obstruction d even ok x hx false (h false)
  obtain ⟨t,ht,te,tf⟩ := obstruction d even ok x hx true (h true)
  obtain ⟨strict,nem,prt⟩ := fee_strict _ _ sf tf
  rw [← mask_and] at nem
  rw [← mask_or] at prt
  have p : Proper (s ∩ t) := by
    refine ⟨?_,hs.2.mono (compl_le_compl inter_subset_left)⟩
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad] at nem
    simp [bits,mask] at nem
  have q : Proper (s ∪ t) := by
    refine ⟨hs.1.mono subset_union_left,?_⟩
    by_contra bad
    have hu : s ∪ t = univ := by
      ext w
      exact iff_of_true (by by_contra h; exact bad ⟨w,mem_compl.mpr h⟩) (mem_univ _)
    rw [hu] at prt
    simp [bits,mask] at prt
  have lt : bill d o (s ∩ t) + bill d o (s ∪ t) < bill d o s + bill d o t := by
    unfold bill
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro z _
      rw [mask_and,mask_or]
      exact fee_sub _ _ _
    · refine ⟨x,mem_univ _,?_⟩
      rw [mask_and,mask_or,hx]
      exact strict
  have := (ok _ p).1
  have := (ok _ q).1
  omega


theorem finish_split {k : ℕ} (even : Even k) (start : Sound d k (fun _ => none)) :
    ∃ b : Z → Bool, Sound d k (fun z => some (b z)) := by
  have step (S : Finset Z) : ∃ o : Z → Option Bool, Sound d k o ∧ ∀ z ∈ S, o z ≠ none := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,start,by simp⟩
    | @insert x S hx ih =>
      obtain ⟨o,good,h⟩ := ih
      by_cases h0 : o x = none
      · obtain ⟨a,hs⟩ := one_split d even good x h0
        refine ⟨_,hs,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · simp [assign]
        · simp [assign,ne_of_mem_of_not_mem hz hx,h z hz]
      · refine ⟨o,good,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact h0
        · exact h _ hz
  obtain ⟨o,ok,h⟩ := step univ
  have e : ∀ z, ∃ b, some b = o z := by
    intro z
    cases hz : o z with
    | none => exact (h z (mem_univ _) hz).elim
    | some b => exact ⟨_,rfl⟩
  choose b hb using e
  exact ⟨b,by rwa [show (fun z => some (b z)) = o from funext hb]⟩

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A : Type} [Fintype A]

def Wide (m : ℕ) (s : Finset A) := m ≤ s.card ∧ m ≤ sᶜ.card

theorem wide_one {s : Finset A} : Wide 1 s ↔ Proper s := by
  simp [Wide, Proper, ← card_pos]

structure CutRule (w : Finset A → ℕ) : Prop where
  sym : ∀ s, w sᶜ = w s
  sub : ∀ s t, w (s ∩ t) + w (s ∪ t) ≤ w s + w t

structure Minimal (w : Finset A → ℕ) (m : ℕ) (s : Finset A) : Prop where
  good : Wide m s
  cost : ∀ t, Wide m t → w s ≤ w t
  size : ∀ t, Wide m t → w t ≤ w s → s.card ≤ t.card

variable {m : ℕ} {w : Finset A → ℕ} {s t : Finset A}

theorem minimal_exists (w : Finset A → ℕ) (h : Wide m s) : ∃ t, Minimal w m t := by
  let T := univ.filter (Wide (A := A) m)
  have he : T.Nonempty := ⟨s,by simp [T,h]⟩
  obtain ⟨u,hu,low⟩ := T.exists_min_image w he
  let W := T.filter (fun t => w t ≤ w u)
  have hh : W.Nonempty := ⟨u,by simp [W,hu]⟩
  obtain ⟨v,hv,small⟩ := W.exists_min_image card hh
  obtain ⟨vt,vu⟩ := mem_filter.mp hv
  refine ⟨v,(mem_filter.mp vt).2,fun t ht => vu.trans (low t ?_),fun t ht hh' => small t ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,ht⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hh'.trans vu⟩

theorem Minimal.half (h : Minimal w m s) (c : CutRule w) : 2*s.card ≤ Fintype.card A := by
  have he := h.size sᶜ ⟨h.good.2,by simpa using h.good.1⟩ (c.sym _).le
  rw [card_compl] at he
  omega

theorem Minimal.disjoint (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (ht : t.card = s.card) (wt : w t = w s) (ne : s ≠ t) : Disjoint s t := by
  have half := h.half c
  have ci := card_union_add_card_inter s t
  by_cases hi : m ≤ (s ∩ t).card
  · exfalso
    have wi : Wide m (s ∩ t) := ⟨hi,h.good.2.trans (card_le_card (compl_le_compl inter_subset_left))⟩
    have wu : Wide m (s ∪ t) := by
      unfold Wide
      rw [card_compl]
      have := h.good.1
      have := card_le_card (show s ⊆ s ∪ t from subset_union_left)
      omega
    have su := c.sub s t
    have lo := h.cost _ wu
    have sm := h.size _ wi (by omega)
    have hl := eq_of_subset_of_card_le inter_subset_left sm
    have hr := eq_of_subset_of_card_le inter_subset_right (ht.le.trans sm)
    exact ne (hl.symm.trans hr)
  · have cl := card_sdiff_add_card_inter s t
    have cr := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at cr
    have wl : Wide m (s \ t) := by unfold Wide; rw [card_compl]; omega
    have wr : Wide m (t \ s) := by unfold Wide; rw [card_compl]; omega
    have su := c.sub s tᶜ
    have eq : (s ∪ tᶜ)ᶜ = t \ s := by ext a; simp [and_comm]
    rw [← sdiff_eq_inter_compl,← c.sym (s ∪ tᶜ),eq,c.sym t] at su
    have lo := h.cost _ wr
    have sm := h.size _ wl (by omega)
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))


def pieces (w : Finset A → ℕ) (s : Finset A) (P : Finset A → Prop) : Finset (Finset A) :=
  univ.filter (fun t => t.card = s.card ∧ w t = w s ∧ P t)

omit [Fintype A] in
theorem wide_of_image {A' : Type} [Fintype A'] (g : Equiv.Perm A') (s' : Finset A') :
    Wide m (s'.image g) ↔ Wide m s' := by
  simp [Wide,card_compl,card_image_of_injective _ g.injective]

theorem Minimal.copy (h : Minimal w m s) (ht : t.card = s.card) (wt : w t = w s) :
    Minimal w m t where
  good := by simpa [Wide,card_compl,ht] using h.good
  cost := fun u hu => wt.le.trans (h.cost u hu)
  size := fun u hu hh => ht.le.trans (h.size u hu (hh.trans wt.le))

variable {P : Finset A → Prop}

theorem mem_pieces : t ∈ pieces w s P ↔ t.card = s.card ∧ w t = w s ∧ P t := by simp [pieces]

theorem Minimal.partition (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (P : Finset A → Prop) :
    (↑(pieces w s P) : Set (Finset A)).PairwiseDisjoint id := by
  intro t ht u hu ne
  obtain ⟨ta,tb,_⟩ := mem_pieces.mp ht
  obtain ⟨ua,ub,_⟩ := mem_pieces.mp hu
  exact (h.copy ta tb).disjoint c (by omega) (ua.trans ta.symm) (ub.trans tb.symm) ne

theorem piece_count (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (cover : ∀ a, ∃ t ∈ pieces w s P, a ∈ t) :
    (pieces w s P).card * s.card = Fintype.card A := by
  have eq : (pieces w s P).biUnion id = univ := eq_univ_of_forall (fun a =>
    mem_biUnion.mpr (cover a))
  have e := card_biUnion (h.partition c big P)
  rw [eq,card_univ] at e
  have f : ∑ t ∈ pieces w s P, (id t).card = ∑ _t ∈ pieces w s P, s.card := by
    exact sum_congr rfl fun t ht => (mem_pieces.mp ht).1
  rw [f,sum_const,smul_eq_mul] at e
  exact e.symm

omit [Fintype A] in
theorem in_image (g : Equiv.Perm A) (s : Finset A) (a : A) :
    g a ∈ s.image g ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    exact g.injective e ▸ hb
  · exact mem_image_of_mem _


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} (d : Z → Four → D)

def Moves (g : Equiv.Perm D) (v : Equiv.Perm Z) : Prop :=
  ∀ z, ∃ i : Equiv.Perm Four, ∀ j, d (v z) (i j) = g (d z j)

structure SymmetricPorts : Prop where
  blocks : ∀ a b, ∃ g v, Moves d g v ∧ g a = b
  points : ∀ x y, ∃ g v, Moves d g v ∧ v x = y
  joins : ∀ f : D → Bit, (∀ z i j, f (d z i) = f (d z j)) → ∀ a b, f a = f b

def tally (s : Finset D) (z : Z) := bits (mask d s z)
def tax (s : Finset D) (z : Z) := fee none (mask d s z)

theorem tally_sum (s : Finset D) (z : Z) :
    tally d s z = ∑ i, if d z i ∈ s then 1 else 0 := by
  rw [tally,bits_sum]
  exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [mask,h]

theorem tally_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tally d (s.image g) (v z) = tally d s z := by
  obtain ⟨i,hi⟩ := h z
  rw [tally_sum,tally_sum,← Equiv.sum_comp i (fun j => if d (v z) j ∈ s.image g then 1 else (0 : ℕ))]
  exact sum_congr rfl fun j _ => by simp only [hi,in_image]

theorem tax_tally (s : Finset D) (z : Z) :
    tax d s z = min (tally d s z) (4 - tally d s z) := rfl

theorem tax_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tax d (s.image g) (v z) = tax d s z := by
  rw [tax_tally,tax_tally,tally_move d h]

theorem tax_pos {s : Finset D} {z : Z} {i j : Four}
    (hi : d z i ∈ s) (hj : d z j ∉ s) : 1 ≤ tax d s z := by
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  have e := (fee_zero (mask d s z)).mp h
  have hh := (e i).trans (e j).symm
  simp [mask,hi,hj] at hh

variable [Fintype Z]

def total (s : Finset D) := ∑ z, tax d s z

theorem total_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) : total d (s.image g) = total d s := by
  unfold total
  rw [← Equiv.sum_comp v (tax d (s.image g))]
  exact sum_congr rfl fun z _ => tax_move d h s z

theorem constant_single (h : SymmetricPorts d) (a b : D) : total d {a} = total d {b} := by
  obtain ⟨g,v,x,rfl⟩ := h.blocks a b
  simpa using (total_move d x {a}).symm

omit [Fintype Z] in
theorem tally_expand (s : Finset D) (z : Z) :
    tally d s z = ∑ a ∈ s, tally d {a} z := by
  simp_rw [tally_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

theorem total_even (even : ∀ a, Even (∑ z, tally d {a} z)) (s : Finset D) :
    Even (total d s) := by
  have he : Even (∑ z, tally d s z) := by
    simp_rw [tally_expand d s]
    rw [sum_comm]
    exact even_sum _ (fun a _ => even a)
  rw [Nat.even_iff] at he ⊢
  unfold total
  rw [← he,Finset.sum_nat_mod,Finset.sum_nat_mod univ 2 (fun z => tally d s z)]
  congr 1
  exact sum_congr rfl fun z _ => (fee_basic (mask d s z) false).2

variable [Fintype D]

theorem single_proper (n : 2 ≤ Fintype.card D) (x : D) : Proper ({x} : Finset D) := by
  rw [← wide_one]
  simp [Wide,card_compl]
  omega

theorem total_rule : CutRule (total d) := by
  refine ⟨fun s => ?_,bill_sub d (fun _ => none)⟩
  apply sum_congr rfl
  intro z _
  have f : tally d sᶜ z + tally d s z = 4 := by
    rw [tally_sum,tally_sum,← sum_add_distrib]
    apply Eq.trans (b := ∑ _ : Four, (1:ℕ))
    · exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [h]
    · simp [Four]
  rw [tax_tally,tax_tally]
  omega

theorem single_bound (h : SymmetricPorts d) (x : D) :
    Fintype.card D * total d {x} ≤ Fintype.card Z * 4 := by
  have eq : ∑ a : D, total d {a} = Fintype.card D * total d {x} := by
    simp_rw [fun a => constant_single d h a x]
    simp
  rw [← eq]
  unfold total
  rw [sum_comm,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  have he : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  exact (sum_le_sum (s := univ) (fun a _ => min_le_left (tally d {a} z) _)).trans he.le



omit [Fintype Z] in
theorem crossing (h : SymmetricPorts d) {s : Finset D} (ok : Proper s) :
    ∃ z i j, d z i ∈ s ∧ d z j ∉ s := by
  by_contra! h0
  let f : D → Bit := fun a => if a ∈ s then 1 else 0
  have he (z : Z) (i j : Four) : f (d z i) = f (d z j) := by
    have e : d z i ∈ s ↔ d z j ∈ s := ⟨h0 z i j,h0 z j i⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.joins f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem atom_bound (h : SymmetricPorts d) {s : Finset D} (m : Minimal (total d) 1 s) :
    Fintype.card Z * 2 * s.card ≤ Fintype.card D * total d s := by
  let B := pieces (total d) s (fun _ => True)
  have ok := wide_one.mp m.good
  have big : 2*1 ≤ s.card+1 := Nat.succ_le_succ m.good.1
  have mem (g : Equiv.Perm D) (v : Equiv.Perm Z) (hg : Moves d g v) :
      s.image g ∈ B := mem_pieces.mpr ⟨card_image_of_injective _ g.injective,total_move d hg s,trivial⟩
  have cover (a : D) : ∃ t ∈ B, a ∈ t := by
    obtain ⟨x,hx⟩ := ok.1
    obtain ⟨g,v,hm,rfl⟩ := h.blocks x a
    exact ⟨_,mem g v hm,mem_image_of_mem _ hx⟩
  obtain ⟨z,i,j,hi,hj⟩ := crossing d h ok
  have two (y : Z) : 2 ≤ ∑ t ∈ B, tax d t y := by
    obtain ⟨g,v,hm,rfl⟩ := h.points z y
    obtain ⟨p,hp⟩ := hm z
    let t := s.image g
    have ti : d (v z) (p i) ∈ t := by rw [hp]; exact mem_image_of_mem _ hi
    have tj : d (v z) (p j) ∉ t := by rw [hp]; exact mt (in_image g s _).mp hj
    have ht : t ∈ B := mem g v hm
    obtain ⟨u,hu,uj⟩ := cover (d (v z) (p j))
    have nt : t ≠ u := fun e => tj (e.symm ▸ uj)
    have dis : Disjoint t u := m.partition (total_rule d) big (fun _ => True) ht hu nt
    have ui := Finset.disjoint_left.mp dis ti
    have sub : ({t,u} : Finset (Finset D)) ⊆ B := by
      intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact ht
      · exact (mem_singleton.mp e).symm ▸ hu
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_pair nt]
    exact Nat.add_le_add (tax_pos d ti tj) (tax_pos d uj ui)
  have lo : Fintype.card Z * 2 ≤ B.card * total d s := by
    have e := sum_le_sum (s := univ) (fun z _ => two z)
    rw [sum_comm,sum_const,card_univ,smul_eq_mul] at e
    refine le_trans e ?_
    have eq : ∑ t ∈ B, total d t = ∑ _t ∈ B, total d s :=
      sum_congr rfl fun t ht => (mem_pieces.mp ht).2.1
    rw [sum_const,smul_eq_mul] at eq
    exact eq.le
  have hc : B.card * s.card = Fintype.card D := piece_count m (total_rule d) big cover
  rw [← hc,mul_right_comm B.card]
  exact Nat.mul_le_mul_right _ lo



theorem enough (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    2 * Fintype.card D ≤ Fintype.card Z := by
  have he (z : Z) : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  have e := sum_le_sum (s := univ) (fun a _ => large a)
  rw [sum_comm] at e
  simp only [he,sum_const,card_univ,smul_eq_mul] at e
  omega

theorem single_minimum (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    4 ≤ total d {x} ∧ ∀ s, Proper s → total d {x} ≤ total d s := by
  have hx := wide_one.mpr (single_proper n x)
  obtain ⟨s,m⟩ := minimal_exists (total d) hx
  have lb := atom_bound d h m
  have hs := m.good.1
  have dn : 0 < Fintype.card D := by omega
  have compare : total d {x} ≤ total d s := by
    rcases Nat.eq_or_lt_of_le hs with e|e
    · obtain ⟨y,rfl⟩ := card_eq_one.mp e.symm
      exact (constant_single d h x y).le
    · apply le_of_mul_le_mul_left _ dn
      apply le_trans (single_bound d h x)
      apply le_trans _ lb
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,fun t ht => compare.trans (m.cost t (wide_one.mpr ht))⟩
  apply le_trans _ (m.cost _ hx)
  apply le_of_mul_le_mul_left _ dn
  apply le_trans _ lb
  have e := enough d large
  have := Nat.mul_le_mul_left (Fintype.card Z * 2) hs
  omega

theorem split_regular (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z)
    (even : ∀ a, Even (∑ z, tally d {a} z)) :
    ∃ (k : ℕ) (b : Z → Bool), 4 ≤ k ∧
      (∀ a, bill d (fun z => some (b z)) {a} = k) ∧
      ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s := by
  obtain ⟨ge,low⟩ := single_minimum d h x n large
  obtain ⟨b,hb⟩ := finish_split d (total_even d even {x})
    (fun s hs => ⟨low s hs,total_even d even s⟩)
  refine ⟨_,b,ge,fun a => le_antisymm ?_ (hb _ (single_proper n a)).1,fun s hs => (hb s hs).1⟩
  rw [constant_single d h x a]
  apply sum_le_sum
  intro z _
  have := (fee_basic (mask d {a} z) (b z)).1
  unfold tax
  dsimp only
  omega


end Gillibert.Relief
end
end

section
/- Tight rank inequalities and their common refinement. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}

structure Rank (ρ : Finset E → ℕ) : Prop where
  empty : ρ ∅ = 0
  single : ∀ i, ρ {i} ≤ 1
  submod : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B

structure Base (ρ : Finset E → ℕ) (x : E → ℚ) : Prop where
  pos : ∀ i, 0 ≤ x i
  bound : ∀ A, ∑ i ∈ A, x i ≤ ρ A
  full : ∑ i, x i = ρ univ

def active (x : E → ℚ) := univ.filter (fun i => 0 < x i)
def frozen (x : E → ℚ) := univ.filter (fun i => ¬0 < x i)

def exacts (ρ : Finset E → ℕ) (x : E → ℚ) :=
  univ.filter (fun A => ∑ i ∈ A, x i = (ρ A : ℚ))

def pattern (ρ : Finset E → ℕ) (x : E → ℚ) (i : E) :=
  (exacts ρ x).filter (fun A => i ∈ A)

@[simp] theorem mem_active {i : E} : i ∈ active x ↔ 0 < x i := by simp [active]
@[simp] theorem mem_frozen {i : E} : i ∈ frozen x ↔ ¬0 < x i := by simp [frozen]
@[simp] theorem mem_exacts {A : Finset E} :
    A ∈ exacts ρ x ↔ ∑ i ∈ A, x i = ρ A := by simp [exacts]

theorem Base.le_one (h : Base ρ x) (r : Rank ρ) (i : E) : x i ≤ 1 := by
  have := h.bound {i}
  rw [sum_singleton] at this
  exact this.trans (by exact_mod_cast r.single i)

theorem Base.subset (h : Base ρ x) {A B : Finset E}
    (eq : ∀ i ∈ active x, i ∈ A ↔ i ∈ B) :
    ∑ i ∈ A, x i = ∑ i ∈ B, x i := by
  have sub : ∀ C : Finset E, ∑ i ∈ C ∩ active x, x i = ∑ i ∈ C, x i := by
    intro C
    apply sum_subset inter_subset_left
    intro i hi hn
    exact le_antisymm (le_of_not_gt (fun t => hn (mem_inter.mpr ⟨hi,mem_active.mpr t⟩))) (h.pos i)
  have he : A ∩ active x = B ∩ active x := by
    ext i
    by_cases hi : i ∈ active x
    · simp only [mem_inter,hi,and_true,eq i hi]
    · simp only [mem_inter,hi,and_false]
  rw [← sub A,← sub B,he]

theorem uncross (r : Rank ρ) (h : Base ρ x) {A B : Finset E}
    (ha : A ∈ exacts ρ x) (hb : B ∈ exacts ρ x) :
    A ∪ B ∈ exacts ρ x ∧ A ∩ B ∈ exacts ρ x := by
  have sub : (ρ (A ∪ B) : ℚ) + ρ (A ∩ B) ≤ ρ A + ρ B := by exact_mod_cast r.submod A B
  have e := sum_union_inter (f := x) (s₁ := A) (s₂ := B)
  rw [mem_exacts] at ha hb
  rw [mem_exacts,mem_exacts]
  constructor <;> linarith [h.bound (A ∪ B),h.bound (A ∩ B)]

theorem class_mass (r : Rank ρ) (h : Base ρ x) (i : E) (hi : i ∈ active x) :
    1 ≤ ∑ j ∈ active x with pattern ρ x j = pattern ρ x i, x j := by
  let S := (exacts ρ x).filter (fun A => i ∈ A)
  let T := (exacts ρ x).filter (fun A => i ∉ A)
  have S₀ : univ ∈ S := mem_filter.mpr ⟨mem_exacts.mpr h.full,mem_univ i⟩
  have T₀ : ∅ ∈ T := mem_filter.mpr ⟨mem_exacts.mpr (by simp [r.empty]),notMem_empty _⟩
  obtain ⟨A,hA,hmin⟩ := S.exists_min_image card ⟨_,S₀⟩
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image card ⟨_,T₀⟩
  obtain ⟨ha,hia⟩ := mem_filter.mp hA
  obtain ⟨hb,hib⟩ := mem_filter.mp hB
  have small : ∀ C ∈ exacts ρ x, i ∈ C → A ⊆ C := by
    intro C hc hi
    have e := eq_of_subset_of_card_le inter_subset_left (hmin (A ∩ C)
      (mem_filter.mpr ⟨(uncross r h ha hc).2,mem_inter.mpr ⟨hia,hi⟩⟩))
    exact e ▸ (inter_subset_right (s₁ := A) (s₂ := C))
  have large : ∀ C ∈ exacts ρ x, i ∉ C → C ⊆ B := by
    intro C hc hi
    have e := eq_of_subset_of_card_le subset_union_left (hmax (B ∪ C)
      (mem_filter.mpr ⟨(uncross r h hb hc).1,fun t => (mem_union.mp t).elim hib hi⟩))
    exact e.symm ▸ (subset_union_right (s₁ := B) (s₂ := C))
  let D := A ∩ B
  have hd : D ∈ exacts ρ x := (uncross r h ha hb).2
  have eq : ∀ j ∈ active x,
      j ∈ (active x).filter (fun t => pattern ρ x t = pattern ρ x i) ↔ j ∈ A \ D := by
    intro j hj
    rw [mem_filter,and_iff_right hj,mem_sdiff]
    constructor
    · intro he
      have ha' : A ∈ pattern ρ x j := he.symm ▸ mem_filter.mpr ⟨ha,hia⟩
      have hb' : B ∉ pattern ρ x j := by
        rw [he]
        exact fun t => hib (mem_filter.mp t).2
      exact ⟨(mem_filter.mp ha').2,fun t => hb' (mem_filter.mpr ⟨hb,(mem_inter.mp t).2⟩)⟩
    · rintro ⟨hjA,hjD⟩
      ext C
      simp only [pattern,mem_filter]
      constructor
      · rintro ⟨hc,hjc⟩
        exact ⟨hc,by_contra fun hn => hjD (mem_inter.mpr ⟨hjA,large C hc hn hjc⟩)⟩
      · exact fun ⟨hc,hic⟩ => ⟨hc,small C hc hic hjA⟩
  have pos : 0 < ∑ j ∈ A \ D, x j :=
    sum_pos' (fun j _ => h.pos j)
      ⟨i,mem_sdiff.mpr ⟨hia,fun t => hib (mem_inter.mp t).2⟩,mem_active.mp hi⟩
  have ht := sum_sdiff (f := x) (show D ⊆ A from inter_subset_left)
  rw [mem_exacts.mp hd,mem_exacts.mp ha] at ht
  have lt : ρ D < ρ A := by
    have t : (ρ D : ℚ) < ρ A := by linarith
    exact_mod_cast t
  have t : (ρ D : ℚ) + 1 ≤ ρ A := by exact_mod_cast lt
  rw [h.subset eq]
  linarith

theorem classes_le_mass (r : Rank ρ) (h : Base ρ x) :
    (((active x).image (pattern ρ x)).card : ℚ) ≤ ∑ i ∈ active x, x i := by
  have maps : ∀ i ∈ active x, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps x]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := (active x).image (pattern ρ x)) (f := fun _ => (1 : ℚ))
      (g := fun j => ∑ i ∈ active x with pattern ρ x i = j, x i)
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact class_mass r h i hi)

end
end Gillibert.Clique.Round
end

section
/- A dimension count for iterative rounding with degree constraints.
The upper bounds are strictly less than four, so the token count is strict. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem count_free (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ((active x).image (pattern ρ x)).card + U.card + (frozen x).card < Fintype.card E := by
  have pos : (0 : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    obtain ⟨i,hi,lt⟩ := frac
    exact sum_pos' (fun j _ => sub_nonneg.mpr (h.le_one r j)) ⟨i,hi,sub_pos.mpr lt⟩
  have div : (U.card : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    rcases U.eq_empty_or_nonempty with hu|hu
    · simpa [hu] using pos
    have low : ∀ v ∈ U, (2 : ℚ) < ∑ i ∈ active x ∩ D v, (1 - x i) := by
      intro v hv
      have l : (6 : ℚ) ≤ (active x ∩ D v).card := by exact_mod_cast large v hv
      have f := h.subset (A := active x ∩ D v) (B := D v) (by
        intro i hi
        rw [mem_inter,and_iff_right hi])
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,f]
      linarith [cap v hv]
    have lower := sum_lt_sum_of_nonempty hu low
    have high : ∑ v ∈ U, ∑ i ∈ active x ∩ D v, (1 - x i) ≤
        2 * ∑ i ∈ active x, (1 - x i) := by
      simp only [← filter_mem_eq_inter,sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i)
        (sub_nonneg.mpr (h.le_one r i))
    rw [sum_const,nsmul_eq_mul] at lower
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at div
  have t := classes_le_mass r h
  have l : (((active x).image (pattern ρ x)).card : ℚ) + U.card < (active x).card := by
    linarith
  have l' : ((active x).image (pattern ρ x)).card + U.card < (active x).card := by
    exact_mod_cast l
  have add : (active x).card + (frozen x).card = Fintype.card E := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => 0 < x i)
  omega

theorem vanish_on_exacts {d : E → ℚ}
    (hz : ∀ i ∈ frozen x, d i = 0)
    (hf : ∀ p ∈ (active x).image (pattern ρ x),
      ∑ i ∈ active x with pattern ρ x i = p, d i = 0) :
    ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  intro A hA
  have sub : ∑ i ∈ active x ∩ A, d i = ∑ i ∈ A, d i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    exact hz i (mem_frozen.mpr (fun hp => hn (mem_inter.mpr ⟨mem_active.mpr hp,hi⟩)))
  rw [← sub]
  have maps : ∀ i ∈ active x ∩ A, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ (mem_inter.mp hi).1
  rw [← sum_fiberwise_of_maps_to maps d]
  apply sum_eq_zero
  intro p hp
  by_cases hm : A ∈ p
  · have eq : (active x ∩ A).filter (fun i => pattern ρ x i = p) =
        (active x).filter (fun i => pattern ρ x i = p) := by
      ext i
      by_cases hi : pattern ρ x i = p
      · have hai : i ∈ A := (mem_filter.mp (show A ∈ pattern ρ x i by rw [hi]; exact hm)).2
        simp only [mem_filter,mem_inter,hai,and_true]
      · simp only [mem_filter,hi,and_false]
    rw [eq]
    exact hf p hp
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha : A ∈ pattern ρ x i := mem_filter.mpr ⟨hA,(mem_inter.mp hi).2⟩
    exact (hm (he ▸ ha)).elim

theorem direction (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ d : E → ℚ, (∃ i, d i < 0) ∧ (∀ i ∈ frozen x, d i = 0) ∧
      (∀ v ∈ U, ∑ i ∈ D v, d i = 0) ∧ ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  let K := (active x).image (pattern ρ x)
  let F : (E → ℚ) →ₗ[ℚ] ((↥K → ℚ) × (↥U → ℚ) × (↥(frozen x) → ℚ)) :=
    { toFun := fun d =>
        (fun p => ∑ i ∈ active x with pattern ρ x i = p.val, d i,
         fun v => ∑ i ∈ D v.val, d i, fun i => d i.val)
      map_add' := by intro a b; ext <;> simp [sum_add_distrib]
      map_smul' := by intro c a; ext <;> simp [mul_sum] }
  have ne : ¬Function.Injective F := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,K,← Nat.add_assoc] at le
    exact (not_le_of_gt (count_free r h frac few cap large)) le
  have diff : ∃ a b : E → ℚ, F a = F b ∧ ∃ i, a i < b i := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,he,hne⟩ := ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact ⟨a,b,he,i,hlt⟩
    · exact ⟨b,a,he.symm,i,hlt⟩
  obtain ⟨a,b,he,i,lt⟩ := diff
  have zero : F (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hz : ∀ j ∈ frozen x, (a-b) j = 0 :=
    fun j hj => congrFun (congrArg (fun z => z.2.2) zero) ⟨j,hj⟩
  exact ⟨a-b,⟨i,sub_neg.mpr lt⟩,hz,
    fun v hv => congrFun (congrArg (fun z => z.2.1) zero) ⟨v,hv⟩,
    vanish_on_exacts hz (fun p hp => congrFun (congrArg Prod.fst zero) ⟨p,hp⟩)⟩

end
end Gillibert.Clique.Round
end

section
/- Degree-bounded rounding in the case of two incidences and a strict bound.
This uses the iterative relaxation argument of Király, Lau and Singh. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

theorem reach {I : Type} [Fintype I] (s d : I → ℚ) (pos : ∀ i, 0 ≤ s i)
    (fix : ∀ i, s i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℚ, (∀ i, 0 ≤ s i + t * d i) ∧ ∃ i, s i ≠ 0 ∧ s i + t * d i = 0 := by
  let A := univ.filter (fun i => d i < 0)
  obtain ⟨i,hi⟩ := neg
  obtain ⟨j,hj,hmin⟩ := A.exists_min_image (fun k => s k / -d k)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have dj := (mem_filter.mp hj).2
  have z : 0 < -d j := neg_pos.mpr dj
  refine ⟨s j / -d j,?_,j,fun e => (ne_of_lt dj) (fix j e),?_⟩
  · intro k
    by_cases hk : d k < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      linarith
    · exact add_nonneg (pos k) (mul_nonneg (div_nonneg (pos j) z.le) (le_of_not_gt hk))
  · have e := div_mul_cancel₀ (s j) z.ne'
    linarith

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem improve (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ y : E → ℚ, Base ρ y ∧ (∀ v ∈ U, ∑ i ∈ D v, y i < 4) ∧ active y ⊆ active x ∧
      (frozen x).card + (exacts ρ x).card < (frozen y).card + (exacts ρ y).card := by
  obtain ⟨d,⟨j,hj⟩,hz,hc,he⟩ := direction r h frac few cap large
  let s : E ⊕ Finset E → ℚ := Sum.elim x (fun A => ρ A - ∑ i ∈ A, x i)
  let a : E ⊕ Finset E → ℚ := Sum.elim d (fun A => - ∑ i ∈ A, d i)
  have ps : ∀ i, 0 ≤ s i := by
    rintro (i|A)
    · exact h.pos i
    · exact sub_nonneg.mpr (h.bound A)
  have fix : ∀ i, s i = 0 → a i = 0 := by
    rintro (i|A) hi
    · exact hz i (mem_frozen.mpr (not_lt.mpr (le_of_eq hi)))
    · have ha := he A (mem_exacts.mpr (sub_eq_zero.mp hi).symm)
      exact neg_eq_zero.mpr ha
  obtain ⟨t,hp,i,hi,ht⟩ := reach s a ps fix ⟨.inl j,hj⟩
  let y := fun j => x j + t * d j
  have eq : ∀ A : Finset E, ∑ j ∈ A, y j =
      (∑ j ∈ A, x j) + t * ∑ j ∈ A, d j := by
    intro A
    simp [y,sum_add_distrib,mul_sum]
  have sub : frozen x ⊆ frozen y := by
    intro j hj
    have := hz j hj
    simpa [y,this] using (mem_frozen.mp hj)
  have sub' : exacts ρ x ⊆ exacts ρ y := by
    intro A hA
    rw [mem_exacts,eq,he A hA,mul_zero,add_zero]
    exact mem_exacts.mp hA
  have base : Base ρ y := by
    refine ⟨fun j => hp (.inl j),?_,mem_exacts.mp (sub' (mem_exacts.mpr h.full))⟩
    intro A
    have hA := hp (.inr A)
    change 0 ≤ (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) at hA
    rw [eq]
    linarith
  refine ⟨y,base,?_,?_,?_⟩
  · intro v hv
    rw [eq,hc v hv,mul_zero,add_zero]
    exact cap v hv
  · intro j hj
    by_contra hn
    exact (mem_frozen.mp (sub (mem_frozen.mpr (fun k => hn (mem_active.mpr k))))) (mem_active.mp hj)
  · rcases i with i|A
    · have ne : i ∉ frozen x := by
        intro h'
        change x i ≠ 0 at hi
        exact hi (le_antisymm (le_of_not_gt (mem_frozen.mp h')) (h.pos i))
      have lt := card_lt_card (show frozen x ⊂ frozen y from
        ⟨sub,fun hn => ne (hn (mem_frozen.mpr (not_lt.mpr (le_of_eq ht))))⟩)
      exact Nat.add_lt_add_of_lt_of_le lt (card_le_card sub')
    · have ne : A ∉ exacts ρ x := fun h' => hi (sub_eq_zero.mpr (mem_exacts.mp h').symm)
      have done : A ∈ exacts ρ y := by
        change (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) = 0 at ht
        rw [mem_exacts,eq]
        linarith
      have lt := card_lt_card (show exacts ρ x ⊂ exacts ρ y from ⟨sub',fun hn => ne (hn done)⟩)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card sub) lt

/-- Two occurrences per column, strict fractional degrees below four.
The selected columns span and have degree at most five. -/
theorem round [Fintype V] (r : Rank ρ) (h : Base ρ x)
    (few : ∀ i, (univ.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v, ∑ i ∈ D v, x i < 4) :
    ∃ S : Finset E, ρ univ ≤ ρ S ∧ ∀ v, (S ∩ D v).card ≤ 5 := by
  let ok (y : E → ℚ) := Base ρ y ∧ ∀ v, 5 < (active y ∩ D v).card → ∑ i ∈ D v, y i < 4
  let P := {p : Finset E × Finset (Finset E) // ∃ y, ok y ∧ frozen y = p.1 ∧ exacts ρ y = p.2}
  have : Nonempty P := ⟨⟨(frozen x, exacts ρ x),x,⟨h,fun v _ => cap v⟩,rfl,rfl⟩⟩
  obtain ⟨p,hmax⟩ := Finite.exists_max (fun p : P => p.val.1.card + p.val.2.card)
  obtain ⟨y,⟨base,hw⟩,hy,hz⟩ := p.property
  refine ⟨active y,?_,?_⟩
  · have e : ∑ i ∈ active y, y i = ∑ i, y i :=
      base.subset (fun i hi => iff_of_true hi (mem_univ _))
    have l := base.bound (active y)
    rw [e,base.full] at l
    exact_mod_cast l
  · by_contra hn
    push Not at hn
    obtain ⟨v,hv⟩ := hn
    let U := univ.filter (fun w => 5 < (active y ∩ D w).card)
    have bound : ∀ w ∈ U, ∑ i ∈ D w, y i < 4 := fun w h' => hw w (mem_filter.mp h').2
    have few' : ∀ i, (U.filter (fun w => i ∈ D w)).card ≤ 2 :=
      fun i => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few i)
    have frac : ∃ i ∈ active y, y i < 1 := by
      by_contra ht
      push Not at ht
      have l : ((active y ∩ D v).card : ℚ) ≤ ∑ i ∈ D v, y i := by
        have eq := base.subset (A := active y ∩ D v) (B := D v) (by
          intro i hi
          rw [mem_inter,and_iff_right hi])
        rw [← eq]
        simpa using sum_le_sum (s := active y ∩ D v) (f := fun _ => (1 : ℚ))
          (g := y) (fun i hi => ht i (mem_inter.mp hi).1)
      have t : (5 : ℚ) < (active y ∩ D v).card := by exact_mod_cast hv
      linarith [hw v hv]
    obtain ⟨z,hz',cap',sub,lt⟩ := improve r base frac few' bound (fun _ hw => (mem_filter.mp hw).2)
    have ho : ok z := by
      refine ⟨hz',fun w lt => cap' w (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      exact lt_of_lt_of_le lt (card_le_card (inter_subset_inter sub (Subset.refl _)))
    rw [hy,hz] at lt
    exact (not_le_of_gt lt) (hmax ⟨(frozen z,exacts ρ z),z,ho,rfl,rfl⟩)


end
end Gillibert.Clique.Round
end

section
/- Rank of a family of permitted linear constraints. -/
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V] [Finite V]
  (κ : E → I → Space V) (P : E → Set I)

def score (S : Finset E) (U : Space V) :=
  finrank Bit V - finrank Bit U + (S ∩ seen κ P U).card

def capacity (S : Finset E) :=
  score κ P S (Finite.exists_min (score κ P S)).choose

theorem capacity_le (S : Finset E) (U : Space V) :
    capacity κ P S ≤ score κ P S U :=
  (Finite.exists_min (score κ P S)).choose_spec U

theorem capacity_realized (S : Finset E) :
    ∃ U, capacity κ P S = score κ P S U :=
  ⟨_,rfl⟩

theorem capacity_rank : Round.Rank (capacity κ P) := by
  have sm (S : Finset E) : capacity κ P S ≤ S.card := by
    refine (capacity_le κ P S ⊤).trans ?_
    simpa [score] using card_le_card (inter_subset_left (s₁ := S)
      (s₂ := seen κ P ⊤))
  refine ⟨Nat.eq_zero_of_le_zero (sm ∅),fun i => (sm {i}).trans (by simp),?_⟩
  intro A B
  obtain ⟨U,hu⟩ := capacity_realized κ P A
  obtain ⟨W,hw⟩ := capacity_realized κ P B
  rw [hu,hw]
  refine (Nat.add_le_add (capacity_le κ P _ (U ⊓ W))
    (capacity_le κ P _ (U ⊔ W))).trans ?_
  have hi : (A ∪ B) ∩ seen κ P (U ⊓ W) ⊆
      (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_left h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_right h'⟩)
  have both : (A ∪ B) ∩ seen κ P (U ⊓ W) ∩ (A ∩ B ∩ seen κ P (U ⊔ W)) ⊆
      (A ∩ seen κ P U) ∩ (B ∩ seen κ P W) := by
    intro e he
    have hu := (mem_inter.mp (mem_inter.mp he).1).2
    have hv := mem_inter.mp (mem_inter.mp (mem_inter.mp he).2).1
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hv.1,seen_mono κ P inf_le_left hu⟩,
      mem_inter.mpr ⟨hv.2,seen_mono κ P inf_le_right hu⟩⟩
  have hsup : A ∩ B ∩ seen κ P (U ⊔ W) ⊆ (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    rw [seen_sup]
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    exact mem_union.mpr ((mem_union.mp h').imp (fun hu => mem_inter.mpr ⟨(mem_inter.mp h).1,hu⟩)
      (fun hw => mem_inter.mpr ⟨(mem_inter.mp h).2,hw⟩))
  have hle := Nat.add_le_add (card_le_card (union_subset hi hsup)) (card_le_card both)
  rw [card_union_add_card_inter, card_union_add_card_inter] at hle
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have := (U ⊔ W : Space V).finrank_le
  have := (U ⊓ W : Space V).finrank_le
  unfold score
  omega


theorem full_capacity (m : ℕ) (h : Bound κ P m) :
    finrank Bit V ≤ capacity κ P univ + m := by
  obtain ⟨U,hu⟩ := capacity_realized κ P univ
  rw [hu,score,univ_inter]
  have := h U
  omega

theorem upper_capacity (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    ∀ U : Space V, finrank Bit U ≤ (S ∩ seen κ P U).card + m := by
  intro U
  have hh := capacity_le κ P S U
  rw [score] at hh
  have := U.finrank_le
  omega

theorem on_subset (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    Bound (fun e : ↥S => κ e.val) (fun e => P e.val) m := by
  intro U
  have e : S ∩ seen κ P U =
      (seen (fun e : ↥S => κ e.val) (fun e => P e.val) U).image Subtype.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,h1⟩,(mem_seen _ _).mpr ((mem_seen _ _).mp h2),rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨i.property,(mem_seen _ _).mpr ((mem_seen (fun e : ↥S => κ e.val) (fun e => P e.val)).mp hi)⟩
  have hh := upper_capacity κ P m S h U
  rw [e,card_image_of_injective _ Subtype.val_injective] at hh
  exact hh


theorem weighted_base (x : E → ℚ) (pos : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ 1) (m : ℕ)
    (equal : ∑ i, x i + m = (finrank Bit V : ℚ))
    (cost : ∀ U : Space V, (finrank Bit U : ℚ) ≤ ∑ i ∈ seen κ P U, x i + m)
    (kernel : ∃ U : Space V, finrank Bit U = m ∧ seen κ P U = ∅) :
    Round.Base (capacity κ P) x := by
  have bound (S : Finset E) : ∑ i ∈ S, x i ≤ (capacity κ P S : ℚ) := by
    obtain ⟨U,hu⟩ := capacity_realized κ P S
    rw [hu,score,Nat.cast_add,Nat.cast_sub U.finrank_le]
    have hl := sum_le_univ_sum_of_nonneg (s := S ∪ seen κ P U) (f := x) (fun _ => pos _)
    have ht : ∑ i ∈ S ∪ seen κ P U, x i + ∑ i ∈ S ∩ seen κ P U, x i =
        ∑ i ∈ S, x i + ∑ i ∈ seen κ P U, x i := sum_union_inter
    have hi : ∑ i ∈ S ∩ seen κ P U, x i ≤ ((S ∩ seen κ P U).card : ℚ) := by
      simpa using sum_le_sum (s := S ∩ seen κ P U) (f := x) (g := fun _ => (1 : ℚ))
        (fun i _ => le i)
    linarith [cost U]
  refine ⟨pos,bound,le_antisymm (bound _) ?_⟩
  obtain ⟨U,dim,none⟩ := kernel
  have hl := capacity_le κ P univ U
  rw [score,none,inter_empty,card_empty,add_zero] at hl
  have hl' : (capacity κ P univ : ℚ) ≤ ((finrank Bit V - finrank Bit U : ℕ) : ℚ) := by
    exact_mod_cast hl
  rw [Nat.cast_sub U.finrank_le,dim] at hl'
  linarith

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

theorem double_total {d : ℕ} (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) : Fintype.card A * d = 2 * Fintype.card E := by
  have h := total_cross l r (id : A → A)
  have he (a : A) : boundary l r (univ.filter fun x => id x = a) = sites l r a := by
    ext i
    simp only [mem_boundary,mem_filter,mem_univ,true_and,id,mem_sites]
    have := distinct i
    grind
  have all : cross l r (id : A → A) = univ := by ext i; simp [distinct i]
  simpa only [he,degree,image_id,sum_const,nsmul_eq_mul,card_univ,all,Nat.cast_id] using h

def quota (n d : ℕ) : ℚ := 4 * (n - (1:ℚ)) / ((n:ℚ) * d)

theorem numbers {n d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hm : n * d = 2 * m) :
    0 ≤ quota n d ∧ quota n d ≤ 1 ∧
    (m:ℚ) * quota n d + 2 = (n:ℚ) * 2 ∧
    (d:ℚ) * quota n d < 4 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hm' : (n:ℚ) * d = 2 * m := by exact_mod_cast hm
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  refine ⟨div_nonneg (by linarith) (by positivity),?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc,← eq_sub_iff_add_eq,div_eq_iff (by positivity)]
    linear_combination (-2 * (n:ℚ) + 2) * hm'
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith

theorem quota_bound {n p d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hp : p ≤ n) (hle : d * p ≤ 2 * m) :
    2 * (p:ℚ) ≤ (m:ℚ) * quota n d + 2 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hle' : (d:ℚ) * p ≤ 2 * m := by exact_mod_cast hle
  have hp' : (p:ℚ) ≤ n := by exact_mod_cast hp
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have pos : 0 ≤ (n:ℚ)-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hle' pos, mul_le_mul_of_nonneg_left hp' hd0.le]

theorem price {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (U : Space (Signals A)) :
    (finrank Bit U : ℚ) ≤
      ∑ _ ∈ seen kernels (offer l r (fun _ => False)) U, quota (Fintype.card A) d + 2 := by
  let p := fullShade U
  have bound : (finrank Bit U : ℚ) ≤ 2 * (classes p : ℚ) := by
    exact_mod_cast full_dim U
  apply bound.trans
  rw [sum_const,nsmul_eq_mul]
  by_cases hp : 2 ≤ classes p
  · have sub : cross l r p ⊆ seen kernels (offer l r (fun _ => False)) U := by
      intro i hi
      have h := (mem_cross _ _).mp hi
      have ne : ∃ b, shades U b (l i) ≠ shades U b (r i) := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨b,hb⟩ := ne
      exact visible l r _ b (fun h => h.elim) hb
    exact quota_bound hn hd (classes_le p)
      ((cross_bound l r ht p hp).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
  have nc : (classes p:ℚ) ≤ 1 := by exact_mod_cast (show classes p ≤ 1 by omega)
  have hn' : 2 ≤ (Fintype.card A:ℚ) := by exact_mod_cast hn
  have q : 0 ≤ quota (Fintype.card A) d := div_nonneg (by linarith) (by positivity)
  exact (show 2 * (classes p:ℚ) ≤ 2 by linarith).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) q))

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] [Nonempty A] (l r : E → A)

omit [Fintype A] in
theorem silent : ∃ U : Space (Signals A), finrank Bit U = 2 ∧
    seen kernels (offer l r (fun _ => False)) U = ∅ := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  refine ⟨k.range,?_,eq_empty_iff_forall_notMem.mpr ?_⟩
  · rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  intro i hi
  obtain ⟨x,_,hx⟩ := (mem_seen _ _).mp hi
  apply hx
  rintro f ⟨g,rfl⟩
  exact rfl

theorem rounded {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, (∀ a, (S ∩ sites l r a).card ≤ 5) ∧
      ∃ c : ↥S → Bool, ∀ b, LinkedBy c (fun e => l e.val) (fun e => r e.val) b := by
  have hm := double_total l r distinct degree
  let n := Fintype.card A
  let w := quota n d
  let P := offer l r (fun _ => False)
  have dim : finrank Bit (Signals A) = n * 2 := by simp [Signals,n,finrank_pi_fintype]
  obtain ⟨pos,le,hfull,hcap⟩ := numbers hn hd hm
  have total : ∑ _ : E, w + (2:ℕ) = (finrank Bit (Signals A) : ℚ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,dim,Nat.cast_mul]
    simpa only [Nat.cast_ofNat] using hfull
  have hbase := weighted_base kernels P (fun _ => w) (fun _ => pos) (fun _ => le)
    2 total (price l r hn hd ht) (silent l r)
  have few (i : E) : (univ.filter fun a => i ∈ sites l r a).card ≤ 2 := by
    have sub : (univ.filter fun a => i ∈ sites l r a) ⊆ {l i,r i} := by
      intro a ha
      simpa only [mem_insert,mem_singleton,eq_comm] using (mem_sites _ _).mp (mem_filter.mp ha).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have cap (a : A) : ∑ _ ∈ sites l r a, w < (4:ℚ) := by
    rw [sum_const,nsmul_eq_mul,degree]
    exact hcap
  obtain ⟨S,hS,lim⟩ := Round.round (capacity_rank kernels P) hbase few cap
  have full : capacity kernels P univ + 2 = finrank Bit (Signals A) := by
    rw [hbase.full] at total
    exact_mod_cast total
  have hb := on_subset kernels P 2 S (by omega)
  obtain ⟨c,_,hc⟩ := split_colors (fun e : ↥S => l e.val) (fun e => r e.val)
    (fun _ => False) hb
  exact ⟨S,lim,c,hc⟩


def BoundDegree (l r : E → A) (S : Finset E) (k : ℕ) :=
  ∀ a, (S ∩ sites l r a).card ≤ k

def ConnectedOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, (∀ e ∈ S, f (l e) = f (r e)) → ∀ x y, f x = f y

def EvenOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, ∑ e ∈ S, (f (l e) + f (r e)) = 0

omit [Fintype A] [Nonempty A] in
theorem even_degree {S : Finset E} (distinct : ∀ i, l i ≠ r i)
    (ev : EvenOn l r S) (a : A) : Even (S ∩ sites l r a).card := by
  let f := fun x => if x = a then (1:Bit) else 0
  have t := ev f
  have each (e : E) : f (l e) + f (r e) =
      if e ∈ sites l r a then 1 else 0 := by
    have := distinct e
    unfold f
    simp only [mem_sites]
    split_ifs <;> first | solve | simp | grind
  simp_rw [each] at t
  rw [sum_boole,filter_mem_eq_inter] at t
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp t)

theorem eulerian_subset {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, ConnectedOn l r S ∧ EvenOn l r S ∧ BoundDegree l r S 4 := by
  obtain ⟨T,small,c,hc⟩ := rounded l r hn hd ht distinct degree
  obtain ⟨w,link,bal,hs⟩ := corrected c _ _ (hc false) (hc true)
  let F : E → Prop := fun e => ∃ h : e ∈ T, w ⟨e,h⟩ = r e
  let S := T.filter F
  have fe (e : ↥T) : F e.val ↔ w e = r e.val := by
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · exact fun h => ⟨e.property,h⟩
  have ev : EvenOn l r S := by
    intro f
    rw [show S = T.filter F from rfl,sum_filter,sum_subtype T (fun i => Iff.rfl)]
    refine Eq.trans ?_ (bal f)
    apply sum_congr rfl
    intro i _
    by_cases h : F i.val
    · rw [if_pos h,(fe i).mp h]
    · have h' := (hs i).resolve_right (mt (fe i).mpr h)
      rw [if_neg h,h',bit_add]
  refine ⟨S,?_,ev,?_⟩
  · intro f hf
    apply link f
    intro e
    rcases hs e with h|h
    · rw [h]
    · rw [h]
      exact hf _ (mem_filter.mpr ⟨e.property,(fe e).mpr h⟩)
  · intro a
    obtain ⟨k,hk⟩ := even_degree l r distinct ev a
    have le := (card_le_card (inter_subset_inter (filter_subset F T) (Subset.refl _))).trans (small a)
    change (S ∩ sites l r a).card ≤ 5 at le
    omega



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Room (F : Finset E) :=
  ∀ (B C : Type) (p : A → B) (q : A → C),
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2

theorem split_of_room [Nonempty A] {F : Finset E} (h : Room l r F) :
    ∃ c : E → Bool, (∀ e ∈ F, c e = true) ∧ ∀ i, LinkedBy c l r i := by
  apply split_colors l r (fun e => e ∈ F)
  intro U
  have b := h _ _ (shades U false) (shades U true)
  have d := dim_estimate U (shades U false) (shades U true)
    (fun _ _ h => h) (fun _ _ h => h)
  refine (d.trans b).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro e he
  rcases mem_union.mp he with he | he
  · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact visible l r _ false (fun hi => (h₂ hi).elim) ((mem_cross _ _).mp h₁)
  · exact visible l r _ true (fun _ => rfl) ((mem_cross _ _).mp he)

theorem room_of_packing {F : Finset E}
    (h : ∀ (B : Type) (p : A → B), 2 * classes p ≤ (cross l r p \ F).card + 2) :
    Room l r F := by
  intro B C p q
  have h₁ := (h B p).trans (Nat.add_le_add_right (card_le_card
    (subset_union_left (s₂ := cross l r q))) _)
  have h₂ := (h C q).trans (Nat.add_le_add_right (card_le_card
    (sdiff_subset.trans (subset_union_right (s₁ := cross l r p \ F)))) _)
  omega

theorem room_of_four {F : Finset E} (t : Tough l r 4) (hf : F.card ≤ 4)
    (keep : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    Room l r F := by
  intro B C p q
  let L := (cross l r p \ F) ∪ cross l r q
  have hq : 2 ≤ classes q → 2 * classes q ≤ L.card := by
    intro hq
    have := cross_bound l r t q hq
    exact (show 2 * classes q ≤ (cross l r q).card by omega).trans
      (card_le_card subset_union_right)
  have hp : 2 ≤ classes p → 2 * classes p ≤ L.card + 4 := by
    intro hp
    have := cross_bound l r t p hp
    have sz : (cross l r p \ F).card ≤ L.card := card_le_card subset_union_left
    have he := card_le_card (show cross l r p ⊆ (cross l r p \ F) ∪ F by
      intro i hi
      by_cases h : i ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
    have := he.trans (card_union_le _ _)
    omega
  have small : 2 ≤ classes p → 0 < L.card := by
    intro hp
    have pos : 0 < (univ.image p).card := (by change 0 < classes p; omega)
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨i,hi,hf⟩ := not_subset.mp (keep _ (fiber_proper hp hb))
    refine card_pos.mpr ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨?_,hf⟩)⟩
    rw [mem_cross]
    intro eq
    exact (mem_boundary _ _).mp hi (by simp [eq])
  change classes p + classes q ≤ L.card + 2
  omega

end Gillibert.Relief
end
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
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def Local (F : Finset E) (x y : E → A) : Prop :=
  (∀ i, Touch l r i (x i) ∧ Touch l r i (y i)) ∧
  (∀ i ∈ F, x i = y i) ∧
  (∀ f : A → Bit, ∑ i, (if i ∈ F then f (x i) else f (x i) + f (y i)) = 0) ∧
  (∀ f : A → Bit, (∀ i, f (x i) = f (y i)) → ∀ i j, f (x i) = f (x j))

theorem even_bit {m : ℕ} (hm : Even m) (b : Bit) : m • b = 0 := by
  obtain ⟨k,rfl⟩ := hm
  rw [add_smul,bit_add]

/-- Add the prescribed incidences as temporary edges to one common vertex.
Their number is even. Each of these labels can still choose its attachment. -/
theorem adjust [Nonempty A] {F : Finset E} (hf : Even F.card)
    (c : E → Bool) (hc : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ f : A → Bit,
      ∑ i, (((if c i then 0 else f (l i) + f (r i)) +
        a i * (if c i then f (l i) + f (r i) else 0)) +
        (if i ∈ F then f (l i) else 0)) = 0 := by
  let z := Classical.arbitrary A
  let u := Sum.elim l (fun i : ↥F => l i.val)
  let v := Sum.elim r (fun _ : ↥F => z)
  let t := Sum.elim c (fun _ : ↥F => false)
  have link : LinkedBy t u v true := by
    intro f h
    exact hc f fun e he => h (.inl e) he
  obtain ⟨a,ha⟩ := parity_correction t u v link
  refine ⟨fun i => a (.inl i),fun f => ?_⟩
  have hh := ha f
  rw [Fintype.sum_sum_type] at hh
  simp only [t,u,v,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,mul_zero,
    add_zero] at hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_subtype F (fun _ => Iff.rfl)]
  have he : ∑ i : ↥F, (f (l i.val) + f z) = ∑ i : ↥F, f (l i.val) := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,even_bit hf,add_zero]
  rwa [he] at hh

theorem local_of_room [Fintype A] [Nonempty A] (F : Finset E)
    (hf : Even F.card) (h : Room l r F) : ∃ x y, Local l r F x y := by
  obtain ⟨c,force,span⟩ := split_of_room l r h
  obtain ⟨a,adj⟩ := adjust l r hf c (span true)
  let x (i : E) := if i ∈ F ∧ a i ≠ 0 then r i else l i
  let y (i : E) := if i ∈ F then x i else if c i ∧ a i = 0 then l i else r i
  refine ⟨x,y,?_,?_,?_,?_⟩
  · intro i
    unfold Touch
    simp only [x,y]
    split_ifs <;> simp
  · intro i hi
    simp [y,hi]
  · intro f
    rw [← adj f]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ F
    · by_cases ha : a i = 0
      · simp [x,h,force i h,ha]
      · simp [x,h,force i h,bit_nonzero _ ha,add_comm]
        rw [← add_assoc,bit_add,zero_add]
    · by_cases hc : c i = true
      · by_cases ha : a i = 0
        · simp [x,y,h,hc,ha,bit_add]
        · simp [x,y,h,hc,bit_nonzero _ ha]
      · simp [x,y,h,hc]
  · intro f h
    have hh := span false f (by
      intro i hi
      have hn : i ∉ F := fun hf => by simpa [hi] using force i hf
      simpa [x,y,hi,hn] using h i)
    exact fun i j => hh _ _

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Super : Prop :=
  Tough l r 4 ∧ ∀ s : Finset A, 2 ≤ s.card → 2 ≤ sᶜ.card → 5 ≤ (boundary l r s).card

omit [Fintype A] in
theorem single_site (ne : ∀ i, l i ≠ r i) (x : A) :
    boundary l r {x} = sites l r x := by
  ext i
  simp only [mem_boundary,mem_singleton,mem_sites]
  have := ne i
  grind

theorem bad_site {F : Finset E} (s : Super l r)
    (ne : ∀ i, l i ≠ r i) (size : F.card ≤ 4)
    (bad : ¬∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    ∃ z, F = sites l r z := by
  push Not at bad
  obtain ⟨p,hp,sub⟩ := bad
  have large := s.1 p hp
  have small := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (size.trans large)
  rw [← eq]
  have hl := card_pos.mpr hp.1
  have hr := card_pos.mpr hp.2
  by_cases h : 2 ≤ p.card
  · have := s.2 p h
    obtain ⟨z,hz⟩ := card_eq_one.mp (show pᶜ.card = 1 by omega)
    have hc : boundary l r p = boundary l r pᶜ := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    exact ⟨z,hc.trans (hz ▸ single_site l r ne z)⟩
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show p.card = 1 by omega)
  exact ⟨z,single_site l r ne z⟩

theorem extension_classes {B : Type} (z : A) (p : {x : A // x ≠ z} → B)
    (q : A → Option B) (hoz : q z = none)
    (hq : ∀ x : {x : A // x ≠ z}, q x.val = some (p x)) :
    classes p + 1 ≤ classes q := by
  let : DecidableEq (Option B) := fun a b => Classical.propDecidable (a = b)
  let T := (univ.image p).image (some : B → Option B)
  have no : none ∉ T := by simp [T]
  have eq : T.card = classes p := card_image_of_injective _ (Option.some_injective _)
  have sub : insert none T ⊆ univ.image q := by
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact mem_image.mpr ⟨z,mem_univ _,hoz⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x.val,mem_univ _,hq x⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem no,eq] at h
  exact h

theorem trimmed (t : Tough l r 4) (F : Finset E) (small : F.card ≤ 4)
    (z : A) (L R : E → {x : A // x ≠ z})
    (reg : ∀ i ∉ F, (L i).val = l i ∧ (R i).val = r i) :
    Room L R F := by
  apply room_of_packing
  intro B p
  by_cases h : classes p = 0
  · omega
  let q : A → Option B := fun a => if ha : a ≠ z then some (p ⟨a,ha⟩) else none
  have hq (a : {x : A // x ≠ z}) : q a.val = some (p a) := by simp [q,a.property]
  have big := extension_classes z p q (by simp [q]) hq
  have h1 := cross_bound l r t q (by omega)
  have sub : cross l r q ⊆ (cross L R p \ F) ∪ F := by
    intro i hi
    by_cases h : i ∈ F
    · exact mem_union_right _ h
    obtain ⟨a,b⟩ := reg i h
    refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_cross _ _).mpr ?_,h⟩)
    intro eq
    exact (mem_cross _ _).mp hi (by rw [← a,← b,hq,hq,eq])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega


theorem local_of_super [Nonempty A] [Nonempty E]
    (s : Super l r) (ne : ∀ i, l i ≠ r i)
    (F : Finset E) (small : F.card ≤ 4) (hf : Even F.card) :
    ∃ x y, Local l r F x y := by
  by_cases h : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F
  · exact local_of_room l r F hf (room_of_four l r s.1 small h)
  obtain ⟨z,hz⟩ := bad_site l r s ne small h
  let L : E → {a : A // a ≠ z} := fun i =>
    if h : l i = z then ⟨r i,fun eq => ne i (h.trans eq.symm)⟩ else ⟨l i,h⟩
  let R : E → {a : A // a ≠ z} := fun i =>
    if h : r i = z then ⟨l i,fun eq => ne i (eq.trans h.symm)⟩ else ⟨r i,h⟩
  have reg (i : E) (hi : i ∉ F) : (L i).val = l i ∧ (R i).val = r i := by
    rw [hz,mem_sites,not_or] at hi
    simp [L,R,hi.1,hi.2]
  have sub (i : E) (a : {x : A // x ≠ z}) (ha : Touch L R i a) :
      Touch l r i a.val := by
    rcases ha with rfl|rfl
    · unfold Touch L
      split <;> simp
    · unfold Touch R
      split <;> simp
  have : Nonempty {a : A // a ≠ z} := ⟨L (Classical.arbitrary E)⟩
  obtain ⟨x,y,h,fx,bal,conn⟩ :=
    local_of_room L R F hf (trimmed l r s.1 F small z L R reg)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun a => f a.val),
    fun f => conn (fun a => f a.val)⟩



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type}

structure Links (h : E → D) (w : E → Z) (F : Finset E) : Prop where
  few : ∀ a, (F.filter fun e => h e = a).card ≤ 4
  par : ∀ a, Even (F.filter fun e => h e = a).card
  bal : ∀ f : Z → Bit, ∑ e ∈ F, f (w e) = 0
  conn : ∀ g : D → Bit,
    (∀ i ∈ F, ∀ j ∈ F, w i = w j → g (h i) = g (h j)) → ∀ a b, g a = g b

def pin (b : Z → Bool) (x : Z × Bool) (j : Bool) : Z × Four :=
  (x.1,socket (b x.1) x.2 j)

theorem pin_inj (b : Z → Bool) {x y : Z × Bool} {i j : Bool}
    (eq : pin b x i = pin b y j) : x = y ∧ i = j := by
  rcases x with ⟨z,u⟩
  rcases y with ⟨t,v⟩
  obtain rfl : z = t := congrArg Prod.fst eq
  cases h : b z <;> simp [pin,socket,h,and_comm] at * <;> tauto

variable (d : Z → Four → D) (b : Z → Bool)

def way (x : Z × Bool) (i : Bool) := d (pin b x i).1 (pin b x i).2

abbrev Joining := {x : Z × Bool // way d b x false ≠ way d b x true}

def endAt (i : Bool) (x : Joining d b) := way d b x.val i

variable [Fintype Z]

theorem split_cut (s : Finset D) :
    (boundary (endAt d b false) (endAt d b true) s).card = bill d (fun z => some (b z)) s := by
  let C := fun x => ¬(way d b x false ∈ s ↔ way d b x true ∈ s)
  let P := fun x => way d b x false ≠ way d b x true
  let f := fun x => if C x then (1:ℕ) else 0
  have he : (boundary (endAt d b false) (endAt d b true) s).card = ∑ x : Joining d b, f x.val := by
    dsimp only [f]
    rw [sum_boole (R := ℕ) (fun x : Joining d b => C x.val),Nat.cast_id]
    congr 1
  have sub : ∑ x : Joining d b, f x.val = ∑ x, f x := by
    have e : ∑ x ∈ univ.filter P, f x = ∑ x : Joining d b, f x.val :=
      sum_subtype _ (fun x => by simp [P]) _
    rw [← e,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : P x
    · rw [if_pos h]
    · have eq : way d b x false = way d b x true := of_not_not h
      rw [if_neg h]
      simp [f,C,eq]
  have cost (z : Z) (i : Bool) :
      f (z,i) = pairCost (mask d s z) (b z) i := by
    simp [f,C,way,pin,pairCost,mask]
    grind
  rw [he,sub,Fintype.sum_prod_type]
  unfold bill
  apply sum_congr rfl
  intro z _
  simp only [Fintype.sum_bool,cost,fee]
  omega

variable [Fintype D] [Nonempty D]

theorem choose_joins {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ S : Finset (Joining d b), ConnectedOn (endAt d b false) (endAt d b true) S ∧
      ∀ a, (S ∩ sites (endAt d b false) (endAt d b true) a).card ≤ 4 ∧
        Even (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
  have ne (i : Joining d b) : endAt d b false i ≠ endAt d b true i := i.property
  have de (a : D) : (sites (endAt d b false) (endAt d b true) a).card = k := by
    rw [← single_site _ _ ne,split_cut,deg]
  have ht : Tough (endAt d b false) (endAt d b true) k := by
    intro s hs
    rw [split_cut]
    exact ok _ hs
  obtain ⟨S,hc,he,hl⟩ := eulerian_subset _ _ n ge ht ne de
  refine ⟨S,hc,fun a => ?_⟩
  have heq : S ∩ sites (endAt d b false) (endAt d b true) a =
      @Inter.inter (Finset (Joining d b)) (@Finset.instInter _ (fun x y => Classical.propDecidable (x = y)))
        S (sites (endAt d b false) (endAt d b true) a) := by
    congr 2
    exact Subsingleton.elim _ _
  rw [heq]
  exact ⟨hl a,even_degree _ _ ne he a⟩



theorem connected_pins (h : E → D) (w : E → Z) (p : Z × Four → E)
    (inj : Function.Injective p) (hz : ∀ z i, w (p (z,i)) = z) (hd : ∀ z i, h (p (z,i)) = d z i)
    {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ F, Links h w F := by
  obtain ⟨S,hc,small⟩ := choose_joins d b ge n deg ok
  let L : Joining d b × Bool → E := fun x => p (pin b x.1.val x.2)
  have li : Function.Injective L := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨a,rfl⟩ := pin_inj b (inj e)
    exact Prod.ext (Subtype.ext a) rfl
  have lp (x : Joining d b) (i : Bool) : w (L (x,i)) = x.val.1 :=
    hz x.val.1 (socket (b x.val.1) x.val.2 i)
  have le (x : Joining d b) (i : Bool) : h (L (x,i)) = endAt d b i x :=
    hd x.val.1 (socket (b x.val.1) x.val.2 i)
  let F := (S ×ˢ univ).image L
  have mem (x : Joining d b) (hx : x ∈ S) (i : Bool) : L (x,i) ∈ F :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_univ i⟩)
  have cnt (a : D) : (F.filter fun e => h e = a).card =
      (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
    let T := sites (endAt d b false) (endAt d b true) a
    have e (x : Joining d b) :
        (if h (L (x,true)) = a then 1 else (0:ℕ)) + (if h (L (x,false)) = a then 1 else 0)
          = if x ∈ T then 1 else 0 := by
      have ne : endAt d b false x ≠ endAt d b true x := x.property
      simp only [le,T,mem_sites]
      split_ifs <;> grind
    rw [← Nat.cast_id (F.filter fun i => h i = a).card,← sum_boole (R := ℕ) (fun i => h i = a)]
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,e]
    rw [sum_boole,filter_mem_eq_inter,Nat.cast_id]
  refine ⟨F,fun a => (cnt a).le.trans (small a).1,
    fun a => by rw [cnt]; exact (small a).2,?_,?_⟩
  · intro f
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,lp,bit_add,sum_const_zero]
  · intro g hg
    apply hc g
    intro x hx
    rw [← le,← le]
    exact hg _ (mem x hx false) _ (mem x hx true) (by rw [lp,lp])


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type} (h : E → D) (w : E → Z)

structure Motion (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E) : Prop where
  group : ∀ i, h (u i) = g (h i)
  point : ∀ i, w (u i) = v (w i)

structure Action : Prop where
  blocks : ∀ a b, ∃ g v u, Motion h w g v u ∧ g a = b
  points : ∀ x y, ∃ g v u, Motion h w g v u ∧ v x = y
  joins : ∀ f : D → Bit, (∀ i j, w i = w j → f (h i) = f (h j)) → ∀ a b, f a = f b

theorem relabel (p : Z × Four ≃ E) (hp : ∀ z i, w (p (z,i)) = z)
    (act : Action h w) :
    SymmetricPorts (fun z i => h (p (z,i))) := by
  let d := fun z i => h (p (z,i))
  have move (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E)
      (hm : Motion h w g v u) : Moves d g v := by
    intro z
    let m : Four → Four := fun i => (p.symm (u (p (z,i)))).2
    have e (i : Four) : p (v z,m i) = u (p (z,i)) := by
      have hv : w (u (p (z,i))) = v z := by rw [hm.point,hp]
      generalize hu : u (p (z,i)) = j at hv ⊢
      unfold m
      rw [hu,← hv]
      obtain ⟨⟨t,a⟩,rfl⟩ := p.surjective j
      simp [hp]
    have hi : Function.Injective m := by
      intro i j he
      have a : u (p (z,i)) = u (p (z,j)) := by rw [← e,← e,he]
      exact congrArg Prod.snd (p.injective (u.injective a))
    refine ⟨Equiv.ofBijective m (Finite.injective_iff_bijective.mp hi),fun i => ?_⟩
    change h (p (v z,m i)) = g (h (p (z,i)))
    rw [e,hm.group]
  constructor
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.blocks a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.points a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro f hf
    apply act.joins f
    intro i j he
    obtain ⟨⟨z,k⟩,rfl⟩ := p.surjective i
    obtain ⟨⟨y,l⟩,rfl⟩ := p.surjective j
    rw [hp,hp] at he
    subst y
    exact hf z k l

variable [Fintype E]

theorem number_ports (four : ∀ z, (univ.filter fun i => w i = z).card = 4) :
    ∃ p : Z × Four ≃ E, ∀ z i, w (p (z,i)) = z := by
  have eq (z : Z) : Fintype.card Four = Fintype.card {i // w i = z} := by
    rw [Fintype.card_subtype,four]
    simp [Four]
  let q := fun z => Fintype.equivOfCardEq (eq z)
  let p : Z × Four → E := fun x => (q x.1 x.2).val
  have hp (z i) : w (p (z,i)) = z := (q z i).property
  have hi : Function.Injective p := by
    rintro ⟨z,i⟩ ⟨y,j⟩ e
    have t : z = y := by rw [← hp z i,e,hp]
    subst y
    exact Prod.ext rfl ((q z).injective (Subtype.ext e))
  have hs : Function.Surjective p := by
    intro i
    obtain ⟨j,hj⟩ := (q (w i)).surjective ⟨i,rfl⟩
    exact ⟨(w i,j),congrArg Subtype.val hj⟩
  exact ⟨Equiv.ofBijective p ⟨hi,hs⟩,hp⟩

variable [Fintype Z] [Fintype D] [Nonempty D]

theorem external_ports (act : Action h w) (four : ∀ z, (univ.filter fun i => w i = z).card = 4)
    (cnt : ∀ a, 8 ≤ (univ.filter fun i => h i = a).card ∧ Even (univ.filter fun i => h i = a).card) :
    ∃ F, Links h w F := by
  by_cases n : 2 ≤ Fintype.card D
  · obtain ⟨p,hp⟩ := number_ports w four
    let d := fun z i => h (p (z,i))
    have act' : SymmetricPorts d := relabel h w p hp act
    have e (a : D) : ∑ z, tally d {a} z = (univ.filter fun i => h i = a).card := by
      have hh := Equiv.sum_comp p (fun i => if h i = a then 1 else (0 : ℕ))
      rw [Fintype.sum_prod_type,sum_boole,Nat.cast_id] at hh
      simp only [tally_sum,mem_singleton,d]
      exact hh
    obtain ⟨k,b,ge,deg,ok⟩ := split_regular d act' (Classical.arbitrary D) n
      (fun a => by rw [e]; exact (cnt a).1) (fun a => by rw [e]; exact (cnt a).2)
    exact connected_pins d b h w p p.injective hp (fun _ _ => rfl) ge n deg ok
  · have : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp,fun _ _ a b => by rw [Subsingleton.elim a b]⟩




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

structure Respects (g : Equiv.Perm A) (u : Equiv.Perm E) : Prop where
  left : ∀ i, l (u i) = g (l i)
  right : ∀ i, r (u i) = g (r i)

structure Region : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  con : ConnectedOn l r univ
  move : ∀ i x, ∃ g u, Respects l r g u ∧ (l (u i) = x ∨ r (u i) = x)

omit [Fintype E] in
theorem separated (c : A → Bool) (a : ∀ i, c (l i) = false) (b : ∀ i, c (r i) = true) :
    ∀ i, l i ≠ r i := by
  intro i e
  have := a i
  rw [e,b] at this
  contradiction

theorem Region.ne (h : Region l r) : ∀ i, l i ≠ r i := by
  obtain ⟨c,a,b⟩ := h.sep
  exact separated l r c a b

def cuts (s : Finset A) := (boundary l r s).card
def inside (s : Finset A) := univ.filter (fun i => l i ∈ s ∧ r i ∈ s)

theorem cuts_count (s : Finset A) :
    cuts l r s = ∑ i, if ¬(l i ∈ s ↔ r i ∈ s) then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  rfl

theorem cuts_move (s : Finset A) {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) :
    cuts l r (s.image g) = cuts l r s := by
  rw [cuts_count,cuts_count,← Equiv.sum_comp u (fun i => if ¬(l i ∈ s.image g ↔ r i ∈ s.image g)
    then 1 else (0 : ℕ))]
  exact sum_congr rfl fun i _ => by simp only [h.left,h.right,in_image]

theorem cut_volume (h : Region l r) (s : Finset A) :
    cuts l r s + 2 * (inside l r s).card = s.card * 4 := by
  have eq : ∑ x ∈ s, (sites l r x).card = s.card * 4 := by simp [h.deg]
  have se (x : A) : (sites l r x).card = ∑ i, if l i = x ∨ r i = x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have each (i : E) (x : A) :
      (if l i = x ∨ r i = x then 1 else (0:ℕ)) =
      (if l i = x then 1 else 0) + (if r i = x then 1 else 0) := by
    have := Region.ne l r h i
    split_ifs <;> grind
  have ie : (inside l r s).card = ∑ i, if l i ∈ s ∧ r i ∈ s then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [se] at eq
  rw [sum_comm] at eq
  rw [← eq,cuts_count,ie,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [each i]
  rw [sum_add_distrib]
  by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;> simp [a,b,eq_comm]

theorem small_inside (h : Region l r) (s : Finset A) :
    4 * (inside l r s).card ≤ s.card * s.card := by
  obtain ⟨c,cl,cr⟩ := h.sep
  let L := s.filter (fun x => c x = false)
  let R := s.filter (fun x => ¬c x = false)
  have size : L.card + R.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun x => c x = false)
  have ub : (inside l r s).card ≤ L.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun i => (l i,r i))
    · intro i hi
      obtain ⟨a,b⟩ := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,cl i⟩,mem_filter.mpr ⟨b,by simp [cr]⟩⟩
    · exact fun i _ j _ e => h.unique i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← size]
  nlinarith [sq_nonneg ((L.card:ℤ)-R.card)]

theorem nonsmall (h : Region l r) {s : Finset A} (large : 2 ≤ s.card) (low : cuts l r s ≤ 4) :
    5 ≤ s.card := by
  have e := cut_volume l r h s
  have u := small_inside l r h s
  by_contra! h'
  interval_cases s.card <;> omega



variable [Fintype A]

theorem cut_rule : CutRule (cuts l r) := by
  constructor
  · intro s
    unfold cuts
    have e : boundary l r sᶜ = boundary l r s := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    rw [e]
  · intro s t
    simp_rw [cuts_count]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;>
      by_cases c : l i ∈ t <;> by_cases f : r i ∈ t <;> simp [a,b,c,f]

theorem positive_cut (h : Region l r) {s : Finset A} (ok : Proper s) :
    (boundary l r s).Nonempty := by
  by_contra bad
  let f : A → Bit := fun x => if x ∈ s then 1 else 0
  have he (i : E) (_ : i ∈ (univ : Finset E)) : f (l i) = f (r i) := by
    have e : l i ∈ s ↔ r i ∈ s := by
      by_contra n
      exact bad ⟨i,(mem_boundary _ _).mpr n⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.con f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem exit_everywhere (h : Region l r) {s : Finset A} (m : Minimal (cuts l r) 2 s)
    (big : 5 ≤ s.card) : s.card ≤ cuts l r s := by
  have ok : Proper s := wide_one.mp ⟨le_trans (by decide) m.good.1,le_trans (by decide) m.good.2⟩
  obtain ⟨i,hi⟩ := positive_cut l r h ok
  have edge := (mem_boundary l r).mp hi
  let pt := fun j => if l j ∈ s then l j else r j
  have cover : s ⊆ (boundary l r s).image pt := by
    intro x hx
    obtain ⟨g,u,hu,hit⟩ := h.move i x
    have dis : s = s.image g ∨ Disjoint s (s.image g) := by
      exact or_iff_not_imp_left.mpr (m.disjoint (cut_rule l r) (by omega)
        (card_image_of_injective _ g.injective) (cuts_move _ _ s hu))
    have no : ¬(l (u i) ∈ s ∧ r (u i) ∈ s) := by
      rintro ⟨a,b⟩
      rw [hu.left] at a
      rw [hu.right] at b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      · exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
          (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    refine mem_image.mpr ⟨u i,(mem_boundary _ _).mpr ?_,?_⟩
    · grind
    · unfold pt
      split_ifs <;> grind
  exact (card_le_card cover).trans card_image_le

theorem strict_cut (h : Region l r) {t : Finset A} (ht : Wide 2 t) :
    5 ≤ cuts l r t := by
  obtain ⟨s,m⟩ := minimal_exists (cuts l r) ht
  apply le_trans _ (m.cost _ ht)
  by_contra! low
  have big := nonsmall l r h m.good.1 (by omega)
  exact (not_le_of_gt low) (big.trans (exit_everywhere l r h m big))

theorem super_of_region (h : Region l r) : Super l r := by
  refine ⟨fun s hs => ?_,fun _ a b => strict_cut _ _ h ⟨a,b⟩⟩
  have hl := (wide_one.mpr hs).1
  have hr := (wide_one.mpr hs).2
  rcases Nat.eq_or_lt_of_le hl with e|a
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e.symm
    rw [single_site _ _ (Region.ne _ _ h),h.deg]
  rcases Nat.eq_or_lt_of_le hr with e|b
  · obtain ⟨x,hx⟩ := card_eq_one.mp e.symm
    change 4 ≤ cuts l r s
    rw [← (cut_rule l r).sym s,hx,cuts,single_site _ _ (Region.ne _ _ h),h.deg]
  exact le_trans (by decide) (strict_cut _ _ h ⟨a,b⟩)




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E D Z : Type} [Fintype E] [Nonempty E]

theorem supported_path [DecidableEq E] (l r : E → A) (b : Balanced l r)
    (link : ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → ∀ i j, f (l i) = f (l j))
    (Γ : SimpleGraph E) (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let P := fun x => ∃ i, Touch l r i x
  let L : E → Subtype P := fun i => ⟨l i,i,.inl rfl⟩
  let R : E → Subtype P := fun i => ⟨r i,i,.inr rfl⟩
  have extend (f : Subtype P → Bit) : ∃ g : A → Bit, ∀ x : Subtype P, g x.val = f x :=
    ⟨Function.extend Subtype.val f (fun _ => 0),Subtype.val_injective.extend_apply _ _⟩
  have bal : Balanced L R := by
    intro f
    obtain ⟨g,hg⟩ := extend f
    have le (i : E) : f (L i) = g (l i) := (hg (L i)).symm
    have re (i : E) : f (R i) = g (r i) := (hg (R i)).symm
    simp_rw [le,re]
    exact b g
  have con : Linked L R := by
    intro f he
    obtain ⟨g,hg⟩ := extend f
    have e (i : E) : g (l i) = g (r i) := (hg (L i)).trans ((he i).trans (hg (R i)).symm)
    have rep (x : Subtype P) : ∃ i, f x = g (l i) := by
      obtain ⟨i,hi⟩ := x.property
      refine ⟨i,(hg x).symm.trans ?_⟩
      rcases hi with a|a
      · rw [← a]
      · rw [← a,e]
    intro x y
    obtain ⟨i,hi⟩ := rep x
    obtain ⟨j,hj⟩ := rep y
    exact hi.trans ((link g e i j).trans hj.symm)
  obtain ⟨x,s,hs,hn,hc⟩ := euler con bal
  have pt (i : E) (a : Subtype P) (h : Touch L R i a) : Touch l r i a.val := by
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  exact path_of_order s (List.ne_nil_of_mem (hc (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a.val i j (pt i a hi) (pt j a hj)) hn) hn hc

def triple (l r : E → A) (w : E → Z) (i : E) : A ⊕ Z → Prop :=
  Sum.elim (Touch l r i) (fun z => w i = z)

abbrev Fiber {X : Type} (q : X → D) (a : D) := {i : X // q i = a}
def restrictTo {X : Type} (h : E → D) (a : D) (f : E → X) : Fiber h a → X := fun i => f i.val

variable [Fintype D] (l r : E → A) (h : E → D) (w : E → Z)

theorem glue_path [DecidableEq E] {F : Finset E} (links : Links h w F)
    (surj : Function.Surjective h)
    (loc : ∀ a, ∃ x y, Local (restrictTo h a l) (restrictTo h a r)
      (F.subtype (fun i => h i = a)) x y)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  choose x y good using loc
  let X := fun i => x (h i) ⟨i,rfl⟩
  let Y := fun i => y (h i) ⟨i,rfl⟩
  have ex (a : D) (i : Fiber h a) : X i.val = x a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have ey (a : D) (i : Fiber h a) : Y i.val = y a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have hit (i : E) : Touch l r i (X i) ∧ Touch l r i (Y i) :=
    (good (h i)).1 ⟨i,rfl⟩
  have eq (i : E) (hi : i ∈ F) : X i = Y i :=
    (good (h i)).2.1 ⟨i,rfl⟩ (by simpa)
  let L : E → A ⊕ Z := fun i => .inl (X i)
  let R : E → A ⊕ Z := fun i => if i ∈ F then .inr (w i) else .inl (Y i)
  have bal : Balanced L R := by
    intro f
    let u := fun a => f (.inl a)
    let v := fun z => f (.inr z)
    let cost := fun i => if i ∈ F then u (X i) else u (X i) + u (Y i)
    have each (i) : f (L i) + f (R i) = cost i + (if i ∈ F then v (w i) else 0) := by
      by_cases hh : i ∈ F <;> simp [L,R,cost,u,v,hh]
    have zero (a : D) : ∑ i : Fiber h a, cost i.val = 0 := by
      simpa only [cost,ex,ey,mem_subtype] using (good a).2.2.1 u
    simp_rw [each]
    rw [sum_add_distrib,← Fintype.sum_fiberwise h cost,← sum_filter]
    simp only [zero,sum_const_zero,filter_mem_eq_inter,univ_inter,links.bal,add_zero]
  have con : ∀ f : A ⊕ Z → Bit, (∀ i, f (L i) = f (R i)) → ∀ i j, f (L i) = f (L j) := by
    intro f hf
    let u := fun a => f (.inl a)
    have e (i : E) : u (X i) = u (Y i) := by
      by_cases hi : i ∈ F
      · rw [eq i hi]
      · simpa only [L,R,if_neg hi] using hf i
    choose t ht using surj
    let g : D → Bit := fun a => f (L (t a))
    have same (i : E) : f (L i) = g (h i) := by
      have hh (a : D) (j : Fiber h a) : u (x a j) = u (y a j) := by rw [← ex,← ey,e]
      have he := (good (h i)).2.2.2 u (hh _) ⟨i,rfl⟩ ⟨t (h i),ht _⟩
      rw [← ex,← ex] at he
      exact he
    have gx (i : E) (hi : i ∈ F) : g (h i) = f (.inr (w i)) := by
      rw [← same,hf]
      simp only [R,if_pos hi]
    have a := links.conn g (fun i hi j hj hw => by rw [gx i hi,gx j hj,hw])
    exact fun i j => (same i).trans ((a _ _).trans (same j).symm)
  have touch (p : A ⊕ Z) (i : E) (ht : Touch L R i p) : triple l r w i p := by
    rcases ht with e|e
    · rw [← e]
      exact (hit _).1
    rw [← e]
    unfold R
    split
    · exact rfl
    · exact (hit _).2
  exact supported_path L R bal con Γ (fun p i j hi hj => adj p i j (touch _ _ hi) (touch _ _ hj))


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E Z : Type} (l r : E → A)

def coincide : Setoid A where
  r x y := ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h j f hf => (h f hf).trans (j f hf)⟩

abbrev Zone := Quotient (coincide l r)

local instance (priority := high) : DecidableEq (Zone l r) := fun _ _ => Classical.propDecidable _

def q : A → Zone l r := Quotient.mk _
def mark (i : E) := q l r (l i)

theorem q_eq {x y : A} :
    q l r x = q l r y ↔ ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y :=
  Quotient.eq

theorem q_mark (i : E) : q l r (r i) = mark l r i :=
  (q_eq l r).mpr fun _ e => (e i).symm

theorem incident {i : E} {x : A} (h : Touch l r i x) : q l r x = mark l r i := by
  rcases h with rfl|rfl
  · rfl
  exact q_mark l r _

def induce {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) : Equiv.Perm (Zone l r) :=
  Quotient.congr g (by
    intro x y
    constructor
    · intro he f hf
      apply he (fun z => f (g z))
      intro i
      rw [← h.left,← h.right]
      exact hf _
    · intro he f hf
      have hh (i : E) : f (g.symm (l i)) = f (g.symm (r i)) := by
        obtain ⟨j,rfl⟩ := u.surjective i
        simp only [h.left,h.right,Equiv.symm_apply_apply,hf]
      have ht := he (fun z => f (g.symm z)) hh
      simpa using ht)

theorem mark_move {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) (i : E) :
    mark l r (u i) = induce l r h (mark l r i) := by
  unfold mark
  rw [h.left]
  rfl

variable (a : Zone l r)

abbrev members := Fiber (q l r) a
abbrev indices := Fiber (mark l r) a

def leftIn (i : indices l r a) : members l r a := ⟨l i.val,i.property⟩
def rightIn (i : indices l r a) : members l r a := ⟨r i.val,(q_mark _ _ _).trans i.property⟩

theorem inside_con (f : members l r a → Bit)
    (hf : ∀ i, f (leftIn l r a i) = f (rightIn l r a i)) :
    ∀ x y, f x = f y := by
  let g : A → Bit := fun x => if h : q l r x = a then f ⟨x,h⟩ else 0
  have e (i : E) : g (l i) = g (r i) := by
    by_cases h : mark l r i = a
    · have h1 : q l r (l i) = a := h
      have h2 := (q_mark l r i).trans h
      simp only [g,dif_pos h1,dif_pos h2]
      exact hf ⟨i,h⟩
    · have h1 : ¬q l r (l i) = a := h
      have h2 : ¬q l r (r i) = a := by rw [q_mark]; exact h
      simp only [g,dif_neg h1,dif_neg h2]
  intro x y
  have eq := (q_eq _ _).mp (x.property.trans y.property.symm) g e
  simpa only [g,dif_pos x.property,dif_pos y.property] using eq


theorem inside_move
    (move : ∀ i x, ∃ g u, Respects l r g u ∧ Touch l r (u i) x) (i : indices l r a) (x : members l r a) :
    ∃ g u, Respects (leftIn l r a) (rightIn l r a) g u ∧
      (leftIn l r a (u i) = x ∨ rightIn l r a (u i) = x) := by
  obtain ⟨g,u,hu,hit⟩ := move i.val x.val
  let v := induce l r hu
  have fixed : v a = a := by
    calc
      _ = v (mark l r i.val) := congrArg v i.property.symm
      _ = _ := ((mark_move l r hu _).symm.trans (incident _ _ hit).symm).trans x.property
  have fix (y) : y = a ↔ v y = a :=
    ⟨fun e => (congrArg v e).trans fixed,fun e => v.injective (e.trans fixed.symm)⟩
  have ga (x : A) : q l r x = a ↔ q l r (g x) = a := fix _
  have ua (j : E) : mark l r j = a ↔ mark l r (u j) = a := by
    rw [mark_move l r hu]
    exact fix _
  refine ⟨g.subtypeEquiv ga,u.subtypeEquiv ua,
    ⟨fun j => Subtype.ext (hu.left j.val),fun j => Subtype.ext (hu.right j.val)⟩,?_⟩
  exact hit.imp Subtype.ext Subtype.ext

variable [Fintype E]

theorem inside_deg (deg : ∀ x, (sites l r x).card = 4) (x : members l r a) :
    (sites (leftIn l r a) (rightIn l r a) x).card = 4 := by
  have he : sites (leftIn l r a) (rightIn l r a) x =
      (sites l r x.val).subtype (fun i => mark l r i = a) := by
    ext i
    simp only [mem_sites,mem_subtype,Subtype.ext_iff,leftIn,rightIn]
  rw [he,card_subtype,filter_eq_self.mpr,deg]
  exact fun i hi => (incident l r ((mem_sites l r).mp hi)).symm.trans x.property



variable (w : E → Z)

structure Layers : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  four : ∀ z, (univ.filter fun i => w i = z).card = 4
  move : ∀ i x, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ Touch l r (u i) x
  transit : ∀ x y, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ v x = y
  con : ∀ f : E → Bit, (∀ i j p, triple l r w i p → triple l r w j p → f i = f j) →
    ∀ i j, f i = f j

theorem zone_region (lay : Layers l r w) :
    Region (leftIn l r a) (rightIn l r a) := by
  obtain ⟨c,cl,cr⟩ := lay.sep
  refine ⟨⟨fun x => c x.val,fun i => cl _,fun i => cr _⟩,?_,inside_deg l r a lay.deg,
    fun f hf => inside_con l r a f (fun i => hf i (mem_univ i)),?_⟩
  · intro i j e f
    exact Subtype.ext (lay.unique i.val j.val (congrArg Subtype.val e) (congrArg Subtype.val f))
  · apply inside_move l r a
    intro i x
    obtain ⟨g,u,v,hu,_,he⟩ := lay.move i x
    exact ⟨g,u,hu,he⟩

theorem mark_onto (deg : ∀ x, (sites l r x).card = 4) :
    Function.Surjective (mark l r) := by
  intro b
  obtain ⟨x,hx⟩ := Quotient.exists_rep b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sites l r x).card by rw [deg]; decide)
  exact ⟨i,(incident l r ((mem_sites l r).mp hi)).symm.trans hx⟩

theorem zone_action (lay : Layers l r w) : Action (mark l r) w := by
  have surj := mark_onto l r lay.deg
  constructor
  · intro b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep c
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.move i x
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,(mark_move l r hu i).symm.trans (incident l r ht).symm⟩
  · intro x y
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.transit x y
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,ht⟩
  · intro f he b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨j,rfl⟩ := surj c
    refine lay.con (fun u => f (mark l r u)) ?_ i j
    rintro u v (x|z) hu hv
    · exact congrArg f ((incident l r hu).symm.trans (incident l r hv))
    · exact he _ _ (Eq.trans hu (Eq.symm hv))



theorem enough_indices [Fintype A] [Nonempty A] (h : Region l r) :
    8 ≤ Fintype.card E ∧ Even (Fintype.card E) := by
  have eq := double_total l r (Region.ne l r h) h.deg
  have ub := small_inside l r h univ
  have all : inside l r univ = univ := by ext; simp [inside]
  rw [all,card_univ,card_univ] at ub
  have pos := Fintype.card_pos (α := A)
  have size : 8 ≤ Fintype.card A := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_comm]
    omega
  exact ⟨by omega,Fintype.card A,by omega⟩

theorem zone_count [Fintype A] (lay : Layers l r w) :
    8 ≤ (univ.filter fun i => mark l r i = a).card ∧ Even (univ.filter fun i => mark l r i = a).card := by
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have e := enough_indices _ _ (zone_region l r a w lay)
  rw [Fintype.card_subtype] at e
  exact e

theorem zone_pick [Fintype A] (lay : Layers l r w) {F : Finset E} (links : Links (mark l r) w F) :
    ∃ x y, Local (restrictTo (mark l r) a l) (restrictTo (mark l r) a r)
      (F.subtype (fun i => mark l r i = a)) x y := by
  have reg := zone_region l r a w lay
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have : Nonempty (indices l r a) := nonempty_subtype.mpr (mark_onto l r lay.deg a)
  let T := F.subtype fun i => mark l r i = a
  obtain ⟨x,y,h,fx,bal,conn⟩ := local_of_super _ _ (super_of_region _ _ reg) (Region.ne _ _ reg) T
    (by unfold T; rw [card_subtype]; exact links.few a)
    (by unfold T; rw [card_subtype]; exact links.par a)
  have sub (i : indices l r a) (z : members l r a)
      (hz : Touch (leftIn l r a) (rightIn l r a) i z) :
      Touch (restrictTo (mark l r) a l) (restrictTo (mark l r) a r) i z.val :=
    hz.imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun z => f z.val),
    fun f => conn (fun z => f z.val)⟩

theorem three_layers [Fintype A] [Fintype Z] [Nonempty E] [DecidableEq E] (lay : Layers l r w)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ : Fintype (Zone l r) := Fintype.ofFinite _
  have : Nonempty (Zone l r) := ⟨mark l r (Classical.arbitrary E)⟩
  obtain ⟨F,links⟩ := external_ports _ _ (zone_action l r w lay) lay.four (fun a => zone_count l r a w lay)
  exact glue_path l r _ w links (mark_onto _ _ lay.deg) (fun a => zone_pick l r a w lay links) Γ adj




end Gillibert.Relief
end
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
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

open OMA.S_gillibert_ggraph_lovasz Gillibert.Core
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

variable (tr : Transversal S K)

include tr in
theorem any_layer (x : G) (v : Vertex G S) :
    ∃! k : K, hit v (x*k) := by
  obtain ⟨h,hh,y,hy,hx⟩ := transversal_mul tr v.1 x
  obtain ⟨a,ha⟩ := pt_covers v
  obtain ⟨b,hb,eq⟩ := tr.cover v.1 a
  have rel (k : K) : point v.1 (y*k) = point v.1 (x*k) := by
    rw [pt_eq,← hx,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hh
  refine ⟨⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩,?_,?_⟩
  · unfold hit
    dsimp only
    have r' := rel ⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩
    dsimp only at r'
    rw [← r',mul_inv_cancel_left,eq,ha]
  · intro j hj
    have e : y*j = b := tr.unique v.1 (K.mul_mem hy j.property) hb
      ((rel j).trans (Eq.trans hj (eq.trans ha).symm))
    exact Subtype.ext (show (j : G) = y⁻¹*b by rw [← e,inv_mul_cancel_left])

def slot (tr : Transversal S K) (x : G) (v : Vertex G S) : K := (any_layer tr x v).choose

theorem slot_hit (x : G) (v : Vertex G S) : hit v (x * slot tr x v) :=
  (any_layer tr x v).choose_spec.1

theorem slot_eq (x : G) (v : Vertex G S) (k : K) :
    slot tr x v = k ↔ hit v (x*k) := by
  constructor
  · rintro rfl
    exact slot_hit tr _ _
  · exact fun h => ((any_layer tr x v).choose_spec.2 k h).symm

theorem slot_translate (x : G) (v : Vertex G S) (j : K) :
    slot tr x (translate j v) = slot tr x v * j := by
  rw [slot_eq,Subgroup.coe_mul,← mul_assoc]
  exact translate_hit _ (slot_hit tr x v)

theorem slot_degree [Finite G] [Fintype (Vertex G S)] (count : Nat.card S = 4) (x : G) (k : K) :
    (univ.filter fun i => slot tr x i = k).card = 4 := by
  let _ := Fintype.ofFinite S
  let f : S → Vertex G S := fun s => point s (x*k)
  have hi : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
  have e : (univ.filter fun i => slot tr x i = k) = univ.image f := by
    ext v
    rw [mem_filter,mem_image,slot_eq]
    constructor
    · exact fun h => ⟨v.1,mem_univ _,h.2⟩
    · rintro ⟨s,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
  rw [e,card_image_of_injective _ hi,card_univ,← Nat.card_eq_fintype_card,count]



theorem three_disjoint [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) (s t : S) (ne : s ≠ t)
    {g : G} (hs : g ∈ Subgroup.zpowers (s:G)) (ht : g ∈ Subgroup.zpowers (t:G)) : g = 1 := by
  by_contra ng
  have gen (a : S) (ha : g ∈ Subgroup.zpowers (a:G)) :
      Subgroup.zpowers g = Subgroup.zpowers (a:G) := by
    have ne1 : orderOf g ≠ 1 := fun e => ng (orderOf_eq_one_iff.mp e)
    have div : orderOf g ∣ 3 := (ord a) ▸ orderOf_dvd_of_mem_zpowers ha
    have o := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).resolve_left ne1
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,o,ord])
  exact ne (inj ((gen s hs).symm.trans (gen t ht)))

theorem hit_twice [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G)))
    {i j : Vertex G S} {x y : G} (ne : x ≠ y) (a : hit i x) (b : hit j x)
    (c : hit i y) (d : hit j y) : i = j := by
  by_cases h : i.1 = j.1
  · exact Eq.trans (Eq.symm a) ((congrArg (fun s : S => point s x) h).trans b)
  have he := three_disjoint ord inj _ _ h ((pt_eq _ _ _).mp (Eq.trans a (Eq.symm c)))
    ((pt_eq _ _ _).mp (Eq.trans b (Eq.symm d)))
  exact (ne (mul_inv_eq_one.mp he).symm).elim



include tr in
theorem layers_exist (s : S) (ord : orderOf (s : G) = 3) :
    (∀ k j : K, (1:G)*k ≠ (s:G)*j) ∧
    ∀ g : G, ∃ k : K, g = (1:G)*k ∨ g = (s:G)*k ∨ g = (s:G)⁻¹*k := by
  constructor
  · intro k j eq
    rw [one_mul] at eq
    have e : point s (j : G) = point s (k : G) := by
      rw [pt_eq,eq,mul_inv_cancel_right]
      exact Subgroup.mem_zpowers _
    have same := tr.unique _ j.property k.property e
    rw [same] at eq
    have : (1:G) = (s:G) := mul_right_cancel ((one_mul _).trans eq)
    have no : (s:G) ≠ 1 := fun h => by rw [h,orderOf_one] at ord; omega
    exact no this.symm
  · intro g
    obtain ⟨h,hh,k,hk,e⟩ := transversal_mul tr s g
    refine ⟨⟨k,hk⟩,?_⟩
    have pow : (s:G)^3 = 1 := by rw [← ord]; exact pow_orderOf_eq_one _
    rcases Two.mem_three pow hh with rfl|rfl|rfl
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    · exact .inr (.inr e.symm)


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

open OMA.S_gillibert_ggraph_lovasz Gillibert.Core
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

variable (tr : Transversal S K) (x y z : G)

def lane (tr : Transversal S K) (x : G) (a : Bool) (v : Vertex G S) : Bool × K := (a,slot tr x v)

theorem triple_hit (p : (Bool × K) ⊕ K) (i : Vertex G S)
    (hi : triple (lane tr x false) (lane tr y true) (slot tr z) i p) :
    hit i (p.elim (fun a => if a.1 then y*a.2 else x*a.2) (fun k => z*k)) := by
  rcases p with p|k
  · rcases hi with rfl|rfl
    · exact slot_hit tr x _
    · exact slot_hit tr y _
  · exact (slot_eq _ _ _ _).mp hi

theorem triple_con (hc : (gGraph G S).Connected)
    (all : ∀ g : G, ∃ k : K, g = x*k ∨ g = y*k ∨ g = z*k)
    (f : Vertex G S → Bit)
    (hf : ∀ i j p, triple (lane tr x false) (lane tr y true) (slot tr z) i p →
      triple (lane tr x false) (lane tr y true) (slot tr z) j p → f i = f j) (i j : Vertex G S) :
    f i = f j := by
  have e (u v : Vertex G S) (ad : (gGraph G S).Adj u v) : f u = f v := by
    obtain ⟨_,g,a,b⟩ := ad
    obtain ⟨k,d|d|d⟩ := all g
    · subst g
      exact hf u v (.inl (false,k))
        (.inl (Prod.ext rfl ((slot_eq tr x u k).mpr (hit_iff.mpr a))))
        (.inl (Prod.ext rfl ((slot_eq tr x v k).mpr (hit_iff.mpr b))))
    · subst g
      exact hf u v (.inl (true,k))
        (.inr (Prod.ext rfl ((slot_eq tr y u k).mpr (hit_iff.mpr a))))
        (.inr (Prod.ext rfl ((slot_eq tr y v k).mpr (hit_iff.mpr b))))
    · subst g
      exact hf u v (.inr k) ((slot_eq tr _ _ _).mpr (hit_iff.mpr a)) ((slot_eq tr _ _ _).mpr (hit_iff.mpr b))
  have p := hc.preconnected i j
  rw [SimpleGraph.reachable_eq_reflTransGen] at p
  induction p with
  | refl => rfl
  | tail _ a ih => exact ih.trans (e _ _ a)

variable [Finite G] [Fintype (Vertex G S)]

theorem lane_degree (count : Nat.card S = 4) (a : Bool × K) :
    (sites (lane tr x false) (lane tr y true) a).card = 4 := by
  rcases a with ⟨_|_,k⟩
  · have eq : sites (lane tr x false) (lane tr y true) (false,k) =
        univ.filter (fun v => slot tr x v = k) := by ext; simp [lane]
    rw [eq,slot_degree tr count]
  · have eq : sites (lane tr x false) (lane tr y true) (true,k) =
        univ.filter (fun v => slot tr y v = k) := by ext; simp [lane]
    rw [eq,slot_degree tr count]

theorem coset_layers (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 3) (count : Nat.card S = 4)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G)))
    (ne : ∀ k j : K, x*k ≠ y*j)
    (all : ∀ g : G, ∃ k : K, g = x*k ∨ g = y*k ∨ g = z*k) :
    Layers (lane tr x false) (lane tr y true) (slot tr z) := by
  let U := fun k : K => Equiv.ofBijective (translate (k:G) (S := S))
    (Finite.injective_iff_bijective.mp (translate_injective (k:G)))
  let V := fun k : K => Equiv.mulRight k
  let T := fun k : K => Equiv.prodCongr (Equiv.refl Bool) (V k)
  have pres (k : K) : Respects (lane tr x false) (lane tr y true) (T k) (U k) :=
    ⟨fun i => Prod.ext rfl (slot_translate tr x i k),fun i => Prod.ext rfl (slot_translate tr y i k)⟩
  have third (k : K) (i : Vertex G S) : slot tr z (U k i) = V k (slot tr z i) :=
    slot_translate tr z i k
  refine ⟨⟨Prod.fst,fun _ => rfl,fun _ => rfl⟩,?_,lane_degree tr x y count,?_,?_,?_,
    triple_con tr x y z hc all⟩
  · intro i j hl hr
    have le : slot tr x i = slot tr x j := congrArg Prod.snd hl
    have re : slot tr y i = slot tr y j := congrArg Prod.snd hr
    exact hit_twice ord inj (ne _ _) (slot_hit tr x i) ((slot_eq _ _ _ _).mp le.symm)
      (slot_hit tr y i) ((slot_eq _ _ _ _).mp re.symm)
  · intro u
    convert! slot_degree tr count z u using 2
    ext i
    simp
  · rintro i ⟨_|_,k⟩
    · let j := (slot tr x i)⁻¹*k
      exact ⟨T j,U j,V j,pres j,third j,.inl (Prod.ext rfl
        ((slot_translate tr x i j).trans (mul_inv_cancel_left _ _)))⟩
    · let j := (slot tr y i)⁻¹*k
      exact ⟨T j,U j,V j,pres j,third j,.inr (Prod.ext rfl
        ((slot_translate tr y i j).trans (mul_inv_cancel_left _ _)))⟩
  · intro i j
    let k := i⁻¹*j
    exact ⟨T k,U k,V k,pres k,third k,mul_inv_cancel_left _ _⟩



omit [Fintype (Vertex G S)] in
include tr in
theorem path_of_four_cubes (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 3) (count : Nat.card S = 4)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Nonempty (Vertex G S) := hc.nonempty
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite K
  let s := (Classical.arbitrary (Vertex G S)).1
  obtain ⟨ne,all⟩ := layers_exist tr s (ord _)
  have lay := coset_layers tr 1 (s : G) (s : G)⁻¹ hc ord count inj ne all
  apply three_layers _ _ _ lay
  intro p i j hi hj d
  exact hit_adj _ i j (triple_hit _ _ _ _ p i hi) (triple_hit _ _ _ _ p j hj) d




end Gillibert.Relief
end
end

section
/- Any three cosets of a common subgroup transversal that generate the layer
differences suffice. The order of the four generators is unrestricted. -/
open scoped Classical
open Gillibert.Clique Gillibert.Core Gillibert.Relief Finset
open OMA.S_gillibert_ggraph_lovasz
noncomputable section
namespace Gillibert.Confluence

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y z : G)

/-- From the label of tag s at the base point x, read its position in layer y. -/
def offset (s : S) : K := slot tr y (point s x)

def span : Subgroup K := Subgroup.closure
  {d | ∃ s t : S, (offset tr x y s)⁻¹ * offset tr x y t = d}

theorem coord (s : S) (k : K) :
    slot tr y (point s (x*k)) = offset tr x y s * k := by
  have eq : point s (x*k) = Clique.translate (k:G) (point s x) :=
    translate_hit (k:G) (v := point s x) (x := x) rfl
  rw [eq,slot_translate]
  rfl

theorem read (v : Vertex G S) :
    slot tr y v = offset tr x y v.1 * slot tr x v := by
  have h := coord tr x y v.1 (slot tr x v)
  exact (congrArg (slot tr y) (show point v.1 (x * slot tr x v) = v from
    slot_hit tr x v)).symm.trans h

theorem read_diff (v u : Vertex G S) (h : slot tr y v = slot tr y u) :
    slot tr x v * (slot tr x u)⁻¹ ∈ span tr x y := by
  rw [read tr x y v,read tr x y u] at h
  refine Subgroup.subset_closure ⟨v.1,u.1,?_⟩
  have e := (mul_inv_eq_iff_eq_mul.mpr h : _)
  rw [← e]
  group

def stable (f : K → Bit) : Subgroup K where
  carrier := {d | ∀ k, f (d*k) = f k}
  one_mem' := fun k => by rw [one_mul]
  mul_mem' := fun {a b} ha hb k => by rw [mul_assoc,ha _,hb _]
  inv_mem' := fun {a} h k => by simpa using (h (a⁻¹*k)).symm

theorem stable_span (a : S) {f : Vertex G S → Bit}
    (hx : ∀ i j, slot tr x i = slot tr x j → f i = f j)
    (hy : ∀ i j, slot tr y i = slot tr y j → f i = f j) :
    span tr x y ≤ stable (fun k : K => f (point a (x*k))) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro d ⟨s,t,rfl⟩ k
  have cc (v w : S) (i : K) : f (point v (x*i)) = f (point w (x*i)) :=
    hx _ _ (((slot_eq _ _ _ _).mpr (show hit (point v (x*i)) (x*i) from rfl)).trans
      ((slot_eq tr x _ i).mpr (show hit (point w (x*i)) (x*i) from rfl)).symm)
  refine (cc a s _).trans (Eq.trans (hy _ _ ?_) (cc t a _))
  rw [coord,coord,← mul_assoc,mul_inv_cancel_left]

theorem con_of_span (joint : span tr x y ⊔ span tr x z = ⊤)
    (f : Vertex G S → Bit)
    (hf : ∀ i j p, triple (lane tr x false) (lane tr y true) (slot tr z) i p →
      triple (lane tr x false) (lane tr y true) (slot tr z) j p → f i = f j)
    (i j : Vertex G S) : f i = f j := by
  have hx (u v) (e : slot tr x u = slot tr x v) : f u = f v :=
    hf u v (.inl (lane tr x false v)) (.inl (Prod.ext rfl e)) (.inl rfl)
  have hy (u v) (e : slot tr y u = slot tr y v) : f u = f v :=
    hf u v (.inl (lane tr y true v)) (.inr (Prod.ext rfl e)) (.inr rfl)
  have hz (u v) (e : slot tr z u = slot tr z v) : f u = f v :=
    hf u v (.inr (slot tr z v)) e rfl
  have h := sup_le (stable_span tr x y i.1 hx hy) (stable_span tr x z i.1 hx hz)
  rw [joint] at h
  have e (u : Vertex G S) : f u = f (point i.1 (x * slot tr x u)) :=
    hx _ _ ((slot_eq tr x (point i.1 (x * slot tr x u)) (slot tr x u)).mpr rfl).symm
  have w := h (show slot tr x i * (slot tr x j)⁻¹ ∈ (⊤ : Subgroup K) from trivial)
  exact (e i).trans ((by simpa using w (slot tr x j) :
    f (point i.1 (x * slot tr x i)) = f (point i.1 (x * slot tr x j))).trans (e j).symm)

end Gillibert.Confluence
end
end

section
open scoped Classical
open Gillibert.Clique Gillibert.Core Gillibert.Relief Finset
open OMA.S_gillibert_ggraph_lovasz
noncomputable section
namespace Gillibert.Confluence

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y z : G)

theorem full_span (hc : (gGraph G S).Connected)
    (H : Subgroup K) (h : ∀ a : G, span tr x a ≤ H) : H = ⊤ := by
  have adj (u v : Vertex G S) (e : (gGraph G S).Adj u v) :
      slot tr x v * (slot tr x u)⁻¹ ∈ H := by
    obtain ⟨_,a,ha,hb⟩ := e
    apply h a
    apply read_diff
    have hu := (slot_eq tr a u 1).mpr (by simpa using hit_iff.mpr ha)
    have hv := (slot_eq tr a v 1).mpr (by simpa using hit_iff.mpr hb)
    exact hv.trans hu.symm
  have pair (u v : Vertex G S) : slot tr x v * (slot tr x u)⁻¹ ∈ H := by
    have p := hc.preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at p
    induction p with
    | refl => simp
    | tail _ e ih =>
      simpa only [← mul_assoc,inv_mul_cancel_right] using H.mul_mem (adj _ _ e) ih
  obtain ⟨a⟩ := hc.nonempty
  have left (k : K) : slot tr x (point a.1 (x*k)) = k := (slot_eq _ _ _ _).mpr rfl
  apply top_unique
  intro k _
  simpa only [left,inv_one,mul_one] using pair (point a.1 (x*(1:K))) (point a.1 (x*k))

theorem second_layer (hc : (gGraph G S).Connected)
    (large : ∀ H : Subgroup K, span tr x y < H → H = ⊤) :
    ∃ z, span tr x y ⊔ span tr x z = ⊤ := by
  by_cases h : ∀ a, span tr x a ≤ span tr x y
  · have e := full_span tr x hc _ h
    exact ⟨y,by simp [e]⟩
  obtain ⟨z,hz⟩ := Classical.not_forall.mp h
  exact ⟨z,large _ (lt_of_le_of_ne le_sup_left
    (fun e => hz (le_sup_right.trans e.ge)))⟩

theorem coordinates_unique (one : Function.Injective (offset tr x y)) (i j : Vertex G S)
    (hl : lane tr x false i = lane tr x false j)
    (hr : lane tr y true i = lane tr y true j) : i = j := by
  have le : slot tr x i = slot tr x j := congrArg Prod.snd hl
  have re : slot tr y i = slot tr y j := congrArg Prod.snd hr
  rw [read tr x y i,read tr x y j,le] at re
  have d := one (mul_right_cancel re)
  calc
    i = point i.1 (x*slot tr x i) := (slot_hit tr x i).symm
    _ = point j.1 (x*slot tr x j) := by rw [le,d]
    _ = j := slot_hit tr x j

variable [Finite G]

theorem coupled [Fintype (Vertex G S)] (count : Nat.card S = 4)
    (one : Function.Injective (offset tr x y))
    (joint : span tr x y ⊔ span tr x z = ⊤) :
    Layers (lane tr x false) (lane tr y true) (slot tr z) := by
  let U := fun k : K => Equiv.ofBijective (translate (k:G) (S := S))
    (Finite.injective_iff_bijective.mp (translate_injective (k:G)))
  let V := fun k : K => Equiv.mulRight k
  let T := fun k : K => Equiv.prodCongr (Equiv.refl Bool) (V k)
  have pres (k : K) : Respects (lane tr x false) (lane tr y true) (T k) (U k) :=
    ⟨fun i => Prod.ext rfl (slot_translate tr x i k),fun i => Prod.ext rfl (slot_translate tr y i k)⟩
  have third (k : K) (i : Vertex G S) : slot tr z (U k i) = V k (slot tr z i) :=
    slot_translate tr z i k
  refine ⟨⟨Prod.fst,fun _ => rfl,fun _ => rfl⟩,?_,lane_degree tr x y count,?_,?_,?_,
    con_of_span tr x y z joint⟩
  · exact coordinates_unique tr x y one
  · intro u
    convert! slot_degree tr count z u using 2
    ext i
    simp
  · rintro i ⟨_|_,k⟩
    · let j := (slot tr x i)⁻¹*k
      exact ⟨T j,U j,V j,pres j,third j,.inl (Prod.ext rfl
        ((slot_translate tr x i j).trans (mul_inv_cancel_left _ _)))⟩
    · let j := (slot tr y i)⁻¹*k
      exact ⟨T j,U j,V j,pres j,third j,.inr (Prod.ext rfl
        ((slot_translate tr y i j).trans (mul_inv_cancel_left _ _)))⟩
  · intro i j
    let k := i⁻¹*j
    exact ⟨T k,U k,V k,pres k,third k,mul_inv_cancel_left _ _⟩

theorem path_of_pair (count : Nat.card S = 4)
    (one : Function.Injective (offset tr x y))
    (joint : span tr x y ⊔ span tr x z = ⊤) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have h : 0 < Nat.card S := by omega
  obtain ⟨a⟩ := Nat.card_pos_iff.mp h |>.1
  have : Nonempty (Vertex G S) := ⟨point a 1⟩
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite K
  apply three_layers _ _ _ (coupled tr x y z count one joint)
  intro p i j hi hj d
  exact hit_adj _ i j (triple_hit _ _ _ _ p i hi) (triple_hit _ _ _ _ p j hj) d

theorem path_of_maximal (hc : (gGraph G S).Connected) (count : Nat.card S = 4)
    (one : Function.Injective (offset tr x y))
    (large : ∀ H : Subgroup K, span tr x y < H → H = ⊤) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨z,hz⟩ := second_layer tr x y hc large
  exact path_of_pair tr x y z count one hz




end Gillibert.Confluence
end
end

section
namespace Gillibert.Confluence
open Finset Gillibert.Relief
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] {w : Finset A → ℕ} {S T : Finset A}

structure Fragment (w : Finset A → ℕ) (S : Finset A) : Prop where
  pos : 0 < w S
  min : ∀ T, 0 < w T → w S ≤ w T
  small : ∀ T, 0 < w T → w T ≤ w S → S.card ≤ T.card

lemma frag_exists (pos : 0 < w S) : ∃ T, Fragment w T := by
  let L := univ.filter (fun t => 0 < w t)
  obtain ⟨a,ha,low⟩ := L.exists_min_image w ⟨S,mem_filter.mpr ⟨mem_univ _,pos⟩⟩
  let M := L.filter (fun x => w x = w a)
  obtain ⟨b,hb,short⟩ := M.exists_min_image card ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨h,e⟩ := mem_filter.mp hb
  refine ⟨b,(mem_filter.mp h).2,fun t ht => e.le.trans (low _ ?_),?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,ht⟩
  intro t ht le
  have tL : t ∈ L := mem_filter.mpr ⟨mem_univ _,ht⟩
  exact short t (mem_filter.mpr ⟨tL,le_antisymm (le.trans e.le) (low _ tL)⟩)

lemma posimod (h : CutRule w) (S T : Finset A) :
    w (S \ T) + w (T \ S) ≤ w S + w T := by
  have u := h.sub S Tᶜ
  rw [← sdiff_eq_inter_compl,←h.sym (S ∪ Tᶜ),
    show (S ∪ Tᶜ)ᶜ = T \ S by ext; simp [and_comm],h.sym T] at u
  exact u

lemma Fragment.lt (m : Fragment w S) (h : CutRule w)
    (sub : T ⊂ S) (ne : T.Nonempty) : w S < w T := by
  have lo : 0 < w T := by
    by_contra! no
    have le := posimod h S T
    have su := h.sub (S \ T) T
    rw [union_comm,union_sdiff_of_subset sub.1] at su
    have e : 0 < w (S \ T) := by have := m.pos; omega
    have a := m.small _ e (by omega)
    rw [card_sdiff_of_subset sub.1] at a
    have := card_pos.mpr ne
    have := card_lt_card sub
    omega
  by_contra! bad
  exact (not_le_of_gt (card_lt_card sub)) (m.small _ lo bad)

lemma Fragment.disjoint (m : Fragment w S) (h : CutRule w)
    (n : Fragment w T) (c : T.card = S.card) (e : S ≠ T) :
    Disjoint S T := by
  by_contra bad
  have st : ¬ S ⊆ T := fun s => e (eq_of_subset_of_card_le s c.le)
  have ts : ¬ T ⊆ S := fun s => e (eq_of_subset_of_card_le s c.ge).symm
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp bad
  have a : T \ S ⊂ T := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hj)).2 hi⟩
  have b : S \ T ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hj⟩
  have lt := m.lt h b (sdiff_nonempty.mpr st)
  have gt := n.lt h a (sdiff_nonempty.mpr ts)
  have := posimod h S T
  omega

end
end Gillibert.Confluence
end

section
/-! Normalized finite matroid ranks for a two-matroid packing argument. -/
namespace Gillibert.Confluence
open Finset
open scoped Classical
noncomputable section

variable {E : Type}

structure Rank (r : Finset E → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  sub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B
  unit : ∀ e, r {e} ≤ 1

variable {r s : Finset E → ℕ} {U T : Finset E}

def Free (r : Finset E → ℕ) (T : Finset E) := r T = T.card

def shrink (r : Finset E → ℕ) (U T : Finset E) := r (U ∪ T) - r U

lemma Rank.lip (h : Rank r) (U T : Finset E) : r (U ∪ T) ≤ r U + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have e : U ∪ insert x T = {x} ∪ (U ∪ T) := by ext; simp
    rw [e,card_insert_of_notMem hx]
    have := h.sub {x} (U ∪ T)
    have := h.unit x
    omega

lemma Rank.le (h : Rank r) (T : Finset E) : r T ≤ T.card := by
  simpa [h.empty] using h.lip ∅ T

lemma Rank.free (h : Rank r) (hT : Free r T) (sub : U ⊆ T) : Free r U := by
  have a := h.lip U (T \ U)
  rw [union_sdiff_of_subset sub,card_sdiff_of_subset sub] at a
  unfold Free at *
  have := h.le U
  have := card_le_card sub
  omega

lemma Rank.shrunk (h : Rank r) (U : Finset E) : Rank (shrink r U) := by
  constructor
  · simp [Confluence.shrink]
  · intro A B sub
    exact Nat.sub_le_sub_right (h.mono (union_subset_union_right sub)) _
  · intro A B
    have := h.sub (U ∪ A) (U ∪ B)
    rw [show (U ∪ A) ∩ (U ∪ B) = U ∪ (A ∩ B) by ext; simp; tauto,show U ∪ A ∪ (U ∪ B) = U ∪ (A ∪ B) by ext; simp; tauto] at this
    unfold Confluence.shrink
    have h₁ := h.mono (subset_union_left (s₁:=U) (s₂:=A))
    have h₂ := h.mono (subset_union_left (s₁:=U) (s₂:=B))
    have h₃ := h.mono (subset_union_left (s₁:=U) (s₂:=A∩B))
    have h₄ := h.mono (subset_union_left (s₁:=U) (s₂:=A∪B))
    omega
  · intro e
    unfold Confluence.shrink
    have a := h.lip U {e}
    rw [card_singleton] at a
    omega

lemma Rank.transfer (h : Rank r) (tf : Free (shrink r U) T)
    {B : Finset E} (bf : Free r B) (sub : B ⊆ U) : Free r (B ∪ T) := by
  have g : r (U ∪ T) + r B ≤ r U + r (B ∪ T) := calc
    _ ≤ r (U ∪ (B ∪ T)) + r (U ∩ (B ∪ T)) := by
      exact Nat.add_le_add (h.mono (union_subset_union_right subset_union_right))
        (h.mono (subset_inter sub subset_union_left))
    _ ≤ _ := h.sub _ _
  unfold Free at *
  unfold shrink at tf
  have := h.le (B ∪ T)
  have := card_union_le B T
  have := h.mono (subset_union_left (s₁:=U) (s₂:=T))
  omega

lemma Rank.base (h : Rank r) (U : Finset E) : ∃ T ⊆ U, Free r T ∧ r U = T.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,h.empty,h.empty⟩
  | @insert x U hx ih =>
    obtain ⟨T,ts,f,eq⟩ := ih
    by_cases q : r (insert x U) = r U
    · exact ⟨T,ts.trans (subset_insert _ _),f,q.trans eq⟩
    have g : Free (shrink r U) {x} := by
      have l := h.mono (subset_insert x U)
      have u := h.lip U {x}
      unfold Free shrink
      simp only [union_singleton,card_singleton] at u ⊢
      omega
    refine ⟨T ∪ {x},union_subset (ts.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self _ _)),h.transfer g f ts,?_⟩
    unfold Free shrink at g
    simp only [union_singleton,card_singleton,card_insert_of_notMem
      (show x ∉ T from fun e => hx (ts e))] at g ⊢
    omega

end
end Gillibert.Confluence
end

section
/-! An elementary rank proof of the two-matroid intersection theorem. -/
namespace Gillibert.Confluence
open Finset
open scoped Classical
noncomputable section

variable {E : Type} {r s : Finset E → ℕ} {U T : Finset E}

def Budget (r s : Finset E → ℕ) (U : Finset E) (m : ℕ) :=
  ∀ A ⊆ U, m ≤ r A + s (U \ A)

lemma Budget.flip {m : ℕ} (b : Budget r s U m) : Budget s r U m := by
  intro A h
  have := b (U \ A) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h,add_comm] at this
  exact this

lemma Budget.part {m : ℕ} (b : Budget r s U m) (t : T ⊆ U)
    (e : r T + s (U \ T) = m) : Budget r (shrink s (U \ T)) T (r T) := by
  intro A h
  have := b A (h.trans t)
  unfold shrink
  rw [show (U \ T) ∪ (T \ A) = U \ A by
    ext x; simp only [mem_union,mem_sdiff]
    specialize @t x
    specialize @h x
    tauto]
  omega

lemma Budget.step {m : ℕ} (h : Rank r) (k : Rank s)
    (b : Budget r s U (m+1)) (loose : ∀ A ⊆ U, A.Nonempty → A ≠ U →
      m+1 < r A + s (U \ A)) {e : E} (he : e ∈ U) :
    Budget (shrink r {e}) (shrink s {e}) (U.erase e) m := by
  intro A ha
  have l := h.unit e
  have j := k.unit e
  have sub := ha.trans (erase_subset _ _)
  have no : e ∉ A := fun q => (mem_erase.mp (ha q)).1 rfl
  have ne : A ≠ U := by rintro rfl; exact no he
  unfold shrink
  rw [show {e} ∪ (U.erase e \ A) = U \ A by
    ext x; by_cases z : x = e <;> simp [z,no,he]]
  obtain eq|pos := eq_empty_or_nonempty A
  · subst A
    have := b ∅ (empty_subset _)
    rw [h.empty] at this
    omega
  have a := loose A sub pos ne
  have c := h.mono (show A ⊆ {e} ∪ A from subset_union_right)
  omega


lemma Rank.loopless_some (h : Rank r) (T : Finset E) (b : 0 < r T) :
    ∃ e ∈ T, Free r {e} := by
  obtain ⟨A,asub,f,eq⟩ := h.base T
  obtain ⟨e,he⟩ := card_pos.mp (show A.card > 0 by omega)
  exact ⟨e,asub he,h.free f (singleton_subset_iff.mpr he)⟩

lemma Budget.nonloop {m : ℕ} (h : Rank r) (k : Rank s) (b : Budget r s U (m+1)) :
    ∃ e ∈ U, Free r {e} ∧ Free s {e} := by
  let L := U.filter fun i => ¬ Free r {i}
  have z : r L = 0 := by
    by_contra! no
    obtain ⟨e,he,f⟩ := h.loopless_some L (Nat.pos_of_ne_zero no)
    exact (mem_filter.mp he).2 f
  have le := b L (filter_subset _ _)
  obtain ⟨i,hi,fi⟩ := k.loopless_some (U \ L) (by omega)
  obtain ⟨q,a⟩ := mem_sdiff.mp hi
  exact ⟨i,q,by_contra fun no => a (mem_filter.mpr ⟨q,no⟩),fi⟩

lemma meet (h : Rank r) (k : Rank s) (U : Finset E) (m : ℕ) (b : Budget r s U m) :
    ∃ T ⊆ U, Free r T ∧ Free s T ∧ T.card = m := by
  induction U using Finset.strongInductionOn generalizing r s m with
  | _ U ih =>
    by_cases tight : ∃ A ⊆ U, A.Nonempty ∧ A ≠ U ∧ r A + s (U \ A) = m
    · obtain ⟨A,t,pos,ne,eq⟩ := tight
      let B := U \ A
      have sub : B ⊆ U := sdiff_subset
      have dn : U \ B = A := Finset.sdiff_sdiff_eq_self t
      have db : B ⊂ U := by
        obtain ⟨i,hi⟩ := pos
        exact ⟨sub,fun l => (mem_sdiff.mp (l (t hi))).2 hi⟩
      obtain ⟨L,lt,l,lc,le⟩ :=
        ih A (Finset.ssubset_iff_subset_ne.mpr ⟨t,ne⟩) h (k.shrunk B) _ (b.part t eq)
      obtain ⟨R,rt,a,rc,re⟩ := ih B db k (h.shrunk (U \ B)) _
        (b.flip.part sub (by rw [dn,add_comm]; exact eq))
      rw [dn] at rc
      have dis : Disjoint L R := disjoint_sdiff.mono lt rt
      refine ⟨L ∪ R,union_subset (lt.trans t) (rt.trans sub),h.transfer rc l lt,?_,?_⟩
      · rw [union_comm]
        exact k.transfer lc a rt
      rw [card_union_of_disjoint dis,le,re]
      exact eq
    cases m with
    | zero => exact ⟨∅,empty_subset _,h.empty,k.empty,rfl⟩
    | succ m =>
      have loose : ∀ A ⊆ U, A.Nonempty → A ≠ U → m+1 < r A + s (U \ A) := by
        intro A t pos ne
        exact lt_of_le_of_ne (b A t) (fun e => tight ⟨A,t,pos,ne,e.symm⟩)
      obtain ⟨e,he,fr,fs⟩ := b.nonloop h k
      obtain ⟨L,lt,l,a,le⟩ := ih (U.erase e) (erase_ssubset he) (h.shrunk {e})
        (k.shrunk {e}) _ (b.step h k loose he)
      refine ⟨{e} ∪ L,union_subset (singleton_subset_iff.mpr he)
        (lt.trans (erase_subset _ _)),h.transfer l fr Subset.rfl,k.transfer a fs Subset.rfl,?_⟩
      rw [singleton_union,card_insert_of_notMem (show e ∉ L from
        fun z => (mem_erase.mp (lt z)).1 rfl),le]


end
end Gillibert.Confluence
end

section
/-! Finite augmented chains over the field of two elements. A chain acts linearly
on tests on all finite faces, including the empty face. The weighted boundary
operators are useful for summing the flag certificates of topological Hall. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

abbrev Test (A : Type) := Finset A → Bit
abbrev Ch (A : Type) := Test A →ₗ[Bit] Bit
abbrev Family (A : Type) := Finset A → Prop

variable {A : Type}

def At (P : Family A) (z : Ch A) : Prop :=
  ∀ f : Test A, (∀ a, P a → f a = 0) → z f = 0

def Grade (C : Family A) (k : ℕ) (a : Finset A) : Prop := C a ∧ a.card = k

def Fills (C : Family A) (d : Ch A → Ch A) (n : ℕ) : Prop :=
  ∀ k < n, ∀ z, At (Grade C k) z → d z = 0 → ∃ w, At (Grade C (k+1)) w ∧ d w = z

theorem At.mono {P Q : Family A} {z : Ch A} (hz : At P z) (le : ∀ a, P a → Q a) : At Q z :=
  fun f hf => hz f (fun a ha => hf a (le a ha))

theorem At.congr {P : Family A} {z : Ch A} (hz : At P z) {f g : Test A}
    (hfg : ∀ a, P a → f a = g a) : z f = z g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hz _ (fun a ha => sub_eq_zero.mpr (hfg a ha))

theorem At.add {P : Family A} {z w : Ch A} (hz : At P z) (hw : At P w) : At P (z+w) :=
  fun f hf => by simp [hz f hf,hw f hf]

theorem At.zero (P : Family A) : At P 0 := fun _ _ => rfl

theorem At.empty {P : Family A} {z : Ch A} (hz : At P z) (h : ∀ a, ¬ P a) : z = 0 := by
  apply LinearMap.ext
  exact fun f => hz f (fun a ha => (h a ha).elim)

def cobd (p : A → Bit) : Test A →ₗ[Bit] Test A where
  toFun f a := ∑ x ∈ a, p x * f (a.erase x)
  map_add' f g := by ext a; simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    ext a
    simp [mul_sum,mul_left_comm]

theorem cobd_apply (p : A → Bit) (f : Test A) (a : Finset A) :
    cobd p f a = ∑ x ∈ a, p x * f (a.erase x) := rfl

def del (p : A → Bit) : Ch A →ₗ[Bit] Ch A where
  toFun z := z.comp (cobd p)
  map_add' z w := by ext f; rfl
  map_smul' c z := by ext f; rfl

theorem del_apply (p : A → Bit) (z : Ch A) (f : Test A) :
    del p z f = z (cobd p f) := rfl

abbrev bd (A : Type) := del (A := A) (fun _ => 1)
abbrev Eta (C : Family A) (n : ℕ) := Fills C (bd A) n

theorem del_add (p q : A → Bit) (z : Ch A) :
    del (p+q) z = del p z + del q z := by
  apply LinearMap.ext
  intro f
  change z _ = z _ + z _
  rw [← map_add]
  congr 1
  funext a
  simp [cobd_apply,add_mul,sum_add_distrib]

theorem del_sum {B : Type} (s : Finset B) (p : B → A → Bit) (z : Ch A) :
    del (∑ i ∈ s, p i) z = ∑ i ∈ s, del (p i) z := by
  apply LinearMap.ext
  intro f
  rw [del_apply,LinearMap.sum_apply]
  simp only [del_apply,← map_sum]
  congr 1
  funext a
  simp only [cobd_apply,Finset.sum_apply,sum_mul]
  exact sum_comm

theorem del_comm (p q : A → Bit) (z : Ch A) : del p (del q z) = del q (del p z) := by
  apply LinearMap.ext
  intro f
  simp only [del_apply]
  congr 1
  funext a
  simp only [cobd_apply,mul_sum]
  rw [sum_comm' (s' := a.erase) (t' := a) (by intro x y; simp [mem_erase]; grind)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [erase_right_comm,mul_left_comm]

theorem del_self (p : A → Bit) (z : Ch A) : del p (del p z) = 0 := by
  apply LinearMap.ext
  intro f
  simp only [del_apply]
  suffices h : cobd p (cobd p f) = 0 by rw [h,map_zero]; rfl
  funext a
  simp only [cobd_apply,mul_sum]
  rw [sum_sigma']
  refine sum_involution (fun ⟨x,y⟩ _ => ⟨y,x⟩) ?_ ?_ ?_ (by intro i _; rfl)
  · rintro ⟨x,y⟩ _
    dsimp
    rw [erase_right_comm,mul_left_comm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x,y⟩ h _ he
    have hne := (mem_erase.mp (mem_sigma.mp h).2).1
    exact hne (congrArg Sigma.fst he)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact mem_sigma.mpr ⟨hy,mem_erase.mpr ⟨hne.symm,hx⟩⟩

theorem del_congr {P : Family A} {z : Ch A} (hz : At P z) {p q : A → Bit}
    (eq : ∀ a, P a → ∀ i ∈ a, p i = q i) : del p z = del q z := by
  apply LinearMap.ext
  intro f
  apply hz.congr
  intro a ha
  exact sum_congr rfl (fun i hi => by rw [eq a ha i hi])

theorem At.del_of {P Q : Family A} {z : Ch A} (hz : At P z) (p : A → Bit)
    (h : ∀ a, P a → ∀ i ∈ a, p i ≠ 0 → Q (a.erase i)) : At Q (del p z) := by
  intro f hf
  apply hz
  intro a ha
  apply sum_eq_zero
  intro i hi
  by_cases hp : p i = 0
  · rw [hp,zero_mul]
  · rw [hf _ (h a ha i hi hp),mul_zero]

def emptyPoint (A : Type) : Ch A where
  toFun f := f ∅
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bd_emptyPoint : bd A (emptyPoint A) = 0 := by
  apply LinearMap.ext
  intro f
  change cobd (fun _ => 1) f ∅ = 0
  simp [cobd_apply]

theorem emptyPoint_ne_zero : emptyPoint A ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:Bit) = 0 from DFunLike.congr_fun h (fun _ => 1))

end
end Gillibert.Mosaic
end

section
/-! Localization of a chain to a link and the reverse operation. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

def link (C : Family A) (T : Finset A) : Family A :=
  fun s => Disjoint T s ∧ C (T ∪ s)

def avoid (C : Family A) (T : Finset A) : Family A :=
  fun s => C s ∧ ¬ T ⊆ s

def Hered (C : Family A) := ∀ s, C s → ∀ t ⊆ s, C t

def localizeTest (T : Finset A) : Test A →ₗ[Bit] Test A where
  toFun f s := if T ⊆ s then f (s \ T) else 0
  map_add' f g := by ext s; by_cases h : T ⊆ s <;> simp [h]
  map_smul' c f := by ext s; by_cases h : T ⊆ s <;> simp [h]

def localize (T : Finset A) : Ch A →ₗ[Bit] Ch A where
  toFun z := z.comp (localizeTest T)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem localizeTest_apply (T s : Finset A) (f : Test A) :
    localizeTest T f s = if T ⊆ s then f (s \ T) else 0 := rfl
theorem localize_apply (T : Finset A) (z : Ch A) (f : Test A) :
    localize T z f = z (localizeTest T f) := rfl

theorem localize_bd (T : Finset A) (z : Ch A) :
    localize T (bd A z) = bd A (localize T z) := by
  apply LinearMap.ext
  intro f
  simp only [bd,del_apply,localize_apply]
  congr 1
  funext s
  rw [localizeTest_apply,cobd_apply]
  by_cases h : T ⊆ s
  · rw [if_pos h,cobd_apply,← sum_sdiff h]
    have zero : ∑ x ∈ T, (1:Bit) * localizeTest T f (s.erase x) = 0 := by
      exact sum_eq_zero fun x hx => by simp [localizeTest_apply,subset_erase,hx]
    rw [zero,add_zero]
    apply sum_congr rfl
    intro x hx
    have eq : s.erase x \ T = (s \ T).erase x := by ext; simp; tauto
    simp [localizeTest_apply,subset_erase,h,(mem_sdiff.mp hx).2,eq]
  rw [if_neg h]
  exact sum_eq_zero fun x _ => by simp [localizeTest_apply,subset_erase,h]

def thickenTest (T : Finset A) : Test A →ₗ[Bit] Test A where
  toFun f s := f (T ∪ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def thicken (T : Finset A) (z : Ch A) := z.comp (thickenTest T)

theorem localize_thicken {P : Family A} {T : Finset A} {z : Ch A} (hz : At P z)
    (h : ∀ s, P s → Disjoint T s) : localize T (thicken T z) = z := by
  apply LinearMap.ext
  intro f
  apply hz.congr
  intro s hs
  change localizeTest T f (T ∪ s) = f s
  rw [localizeTest_apply,if_pos subset_union_left,union_sdiff_cancel_left (h _ hs)]

theorem localize_zero {P : Family A} {T : Finset A} {z : Ch A}
    (hz : At P z) (h : ∀ s, P s → ¬ T ⊆ s) : localize T z = 0 := by
  apply LinearMap.ext
  intro f
  apply hz
  intro s hs
  exact if_neg (h s hs)

theorem At.localize_link {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade C k) z) :
    At (Grade (link C T) (k - T.card)) (localize T z) := by
  intro f hf
  apply hz
  intro s hs
  rw [localizeTest_apply]
  split
  · next le =>
      exact hf _ ⟨⟨disjoint_sdiff,by rw [union_sdiff_of_subset le]; exact hs.1⟩,
        by rw [card_sdiff_of_subset le,hs.2]⟩
  rfl

theorem At.thicken_link {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade (link C T) k) z) :
    At (Grade C (T.card+k)) (thicken T z) := by
  intro f hf
  apply hz
  intro s hs
  exact hf _ ⟨hs.1.2,by rw [card_union_of_disjoint hs.1.1,hs.2]⟩

theorem At.of_localize_zero {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade C k) z) (zero : localize T z = 0) : At (Grade (avoid C T) k) z := by
  intro f hf
  have equ : z f = localize T z (thickenTest T f) := by
    apply hz.congr
    intro s hs
    rw [localizeTest_apply]
    split
    · next le => change f s = f (T ∪ s \ T); rw [union_sdiff_of_subset le]
    · next no => exact hf s ⟨⟨hs.1,no⟩,hs.2⟩
  rw [equ,zero]
  rfl

end
end Gillibert.Mosaic
end

section
/-! An elementary Mayer–Vietoris step and the cone case for the
deletion–explosion game. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

theorem At.sub {P : Family A} {z w : Ch A} (hz : At P z) (hw : At P w) : At P (z-w) :=
  fun f hf => by simp [hz f hf,hw f hf]

theorem At.bd_grade {C : Family A} {k : ℕ} {z : Ch A}
    (hc : Hered C) (hz : At (Grade C (k+1)) z) : At (Grade C k) (bd A z) := by
  refine hz.del_of _ ?_
  intro s hs i hi _
  exact ⟨hc _ hs.1 _ (erase_subset _ _),by rw [card_erase_of_mem hi,hs.2]; rfl⟩

theorem Eta.mono {C : Family A} {m n : ℕ} (h : Eta C n) (le : m ≤ n) : Eta C m :=
  fun k hk => h k (hk.trans_le le)

theorem Eta.zero (C : Family A) : Eta C 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Eta.step {C : Family A} {T : Finset A} {n : ℕ}
    (hc : Hered C) (drop : Eta C n) (explode : Eta (link C T) (n+1-T.card)) :
    Eta (avoid C T) n := by
  intro k hk z hz cyc
  obtain ⟨w,hw,fill⟩ := drop _ hk _ (hz.mono (fun _ hs => ⟨hs.1.1,hs.2⟩)) cyc
  by_cases le : T.card ≤ k+1
  · have c : bd A (localize T w) = 0 := by
      rw [← localize_bd,fill]
      exact localize_zero hz (fun _ hs => hs.1.2)
    obtain ⟨y,hy,fy⟩ := explode (k+1-T.card) (by omega) _ hw.localize_link c
    have supp := hy.thicken_link
    rw [show T.card + (k+1-T.card+1) = k+1+1 by omega] at supp
    refine ⟨w - bd A (thicken T y),(hw.sub (supp.bd_grade hc)).of_localize_zero ?_,?_⟩
    · rw [map_sub,localize_bd,localize_thicken hy (fun _ hs => hs.1.1),fy,sub_self]
    rw [map_sub,fill,bd,del_self,sub_zero]
  · refine ⟨w,hw.mono (fun s hs => ⟨⟨hs.1,?_⟩,hs.2⟩),fill⟩
    exact fun h => le ((card_le_card h).trans hs.2.le)

def coneTest (x : A) : Test A →ₗ[Bit] Test A where
  toFun f s := if x ∈ s then 0 else f (insert x s)
  map_add' f g := by ext s; by_cases h : x ∈ s <;> simp [h]
  map_smul' c f := by ext s; by_cases h : x ∈ s <;> simp [h]

theorem coneTest_apply (x : A) (f : Test A) (s : Finset A) :
    coneTest x f s = if x ∈ s then 0 else f (insert x s) := rfl

theorem cone_cobd (x : A) (f : Test A) :
    coneTest x (cobd (fun _ => 1) f) + cobd (fun _ => 1) (coneTest x f) = f := by
  funext s
  rw [Pi.add_apply,coneTest_apply]
  simp only [cobd_apply]
  by_cases hx : x ∈ s
  · rw [if_pos hx,zero_add,sum_eq_single x]
    · simp [coneTest_apply,insert_erase hx]
    · intro y _ hne
      simp [coneTest_apply,hne.symm,hx]
    · exact fun hn => (hn hx).elim
  rw [if_neg hx,sum_insert hx,erase_insert hx,one_mul,add_assoc]
  have eq : ∑ y ∈ s, (1:Bit) * coneTest x f (s.erase y) =
      ∑ y ∈ s, (1:Bit) * f ((insert x s).erase y) := by
    apply sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun h => hx (h ▸ hy)
    simp [coneTest_apply,hx,erase_insert_of_ne ne]
  rw [eq,CharTwo.add_self_eq_zero,add_zero]

theorem Eta.cone {C : Family A} (x : A) (cone : ∀ s, C s → C (insert x s)) (n : ℕ) :
    Eta C n := by
  intro k _ z hz cyc
  refine ⟨z.comp (coneTest x),?_,?_⟩
  · intro f hf
    apply hz
    intro s hs
    rw [coneTest_apply]
    split
    · rfl
    · next no => exact hf _ ⟨cone s hs.1,by rw [card_insert_of_notMem no,hs.2]⟩
  apply LinearMap.ext
  intro f
  change z (coneTest x (cobd (fun _ => 1) f)) = z f
  have eq := congrArg z (cone_cobd x f)
  rw [map_add,show z (cobd (fun _ => 1) (coneTest x f)) = 0 from
    DFunLike.congr_fun cyc (coneTest x f),add_zero] at eq
  exact eq

end
end Gillibert.Mosaic
end

section
/-! A parity count in the binary subspace lattice. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

abbrev Space (A : Type) := Submodule Bit (A → Bit)
variable {A : Type}

def lit (U : Space A) (a : A) := ∃ x ∈ U, x a ≠ 0
def lamp (U : Space A) (a : A) : Bit := if lit U a then 1 else 0
def detects (U : Space A) (s : Finset A) :=
  ∀ x ∈ U, (∀ a ∈ s, x a = 0) → x = 0

theorem lit_mono {U V : Space A} (le : U ≤ V) {a : A} (h : lit U a) : lit V a := by
  obtain ⟨x,hx,nz⟩ := h
  exact ⟨x,le hx,nz⟩

@[simp] theorem lamp_bot : lamp (⊥ : Space A) = 0 := by
  funext a
  simp [lamp,lit]

variable [Fintype A]
abbrev dim (U : Space A) := finrank Bit U
def down (U : Space A) : Finset (Space A) :=
  univ.filter (fun V => V ≤ U ∧ dim V + 1 = dim U)
def planes (U W : Space A) := (down U).filter (W ≤ ·)

@[simp] theorem mem_down {U V : Space A} :
    V ∈ down U ↔ V ≤ U ∧ dim V + 1 = dim U := by simp [down]

@[simp] theorem mem_planes {U W V : Space A} :
    V ∈ planes U W ↔ (V ≤ U ∧ dim V + 1 = dim U) ∧ W ≤ V := by
  simp [planes]

theorem smaller {U V : Space A} (hv : V ∈ down U) : V < U := by
  obtain ⟨le,dim⟩ := mem_down.mp hv
  refine lt_of_le_of_ne le ?_
  rintro rfl
  omega

theorem down_gen {U V : Space A} (hv : V ∈ down U) {x : A → Bit} (hx : x ∈ U) (hn : x ∉ V) :
    V ⊔ Submodule.span Bit {x} = U := by
  have le : V ⊔ Submodule.span Bit {x} ≤ U :=
    sup_le (mem_down.mp hv).1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have s : V < V ⊔ Submodule.span Bit {x} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    exact hn ((eq ▸ (show x ∈ V ⊔ Submodule.span Bit {x} from
      le_sup_right (α := Space A) (a := V) (b := Submodule.span Bit {x})
        (Submodule.mem_span_singleton_self x))) : x ∈ V)
  by_contra he
  have h1 := Submodule.finrank_lt_finrank_of_lt s
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le he)
  have := (mem_down.mp hv).2
  unfold dim at this
  omega

theorem dim_join {W : Space A} {x : A → Bit} (hn : x ∉ W) :
    dim (W ⊔ Submodule.span Bit {x}) = dim W + 1 := by
  have ne : x ≠ 0 := fun h => hn (h ▸ W.zero_mem)
  have d : Disjoint W (Submodule.span Bit {x}) :=
    Submodule.disjoint_span_singleton.mpr (fun h => (hn h).elim)
  have s := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span Bit {x})
  rw [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton ne] at s
  exact s

def elts (U : Space A) : Finset (A → Bit) := univ.filter (· ∈ U)
@[simp] theorem mem_elts {U : Space A} {x : A → Bit} : x ∈ elts U ↔ x ∈ U := by
  simp [elts]

theorem card_elts (U : Space A) : (elts U).card = 2 ^ dim U := by
  have c := Module.card_eq_pow_finrank (K := Bit) (V := ↥U)
  rw [show Fintype.card Bit = 2 from ZMod.card 2] at c
  rw [← show Fintype.card ↥U = 2 ^ dim U from c,← card_univ]
  exact card_bij (fun x hx => (⟨x,mem_elts.mp hx⟩ : ↥U))
    (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨_,mem_elts.mpr x.property,rfl⟩)

theorem card_elts_diff {W U : Space A} (h : W ≤ U) :
    (elts U \ elts W).card = 2 ^ dim U - 2 ^ dim W := by
  rw [card_sdiff_of_subset,card_elts,card_elts]
  exact fun _ hx => mem_elts.mpr (h (mem_elts.mp hx))

theorem planes_count (U W : Space A) (h : W < U) :
    (planes U W).card = 2 ^ (dim U - dim W) - 1 := by
  have lt : dim W < dim U := Submodule.finrank_lt_finrank_of_lt h
  by_cases base : dim W + 1 = dim U
  · have eq : planes U W = {W} := by
      ext V
      simp only [mem_planes,mem_singleton]
      constructor
      · rintro ⟨⟨_,he⟩,le⟩
        by_contra hv
        have hlt : dim W < dim V := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le (Ne.symm hv))
        omega
      · rintro rfl
        exact ⟨⟨h.le,base⟩,le_rfl⟩
    rw [eq,card_singleton,show dim U - dim W = 1 by omega]
    decide
  have count : (planes U W).card * (2 ^ (dim U - 1) - 2 ^ dim W) =
      (2 ^ dim U - 2 ^ dim W) * (2 ^ (dim U - 1 - dim W) - 1) := by
    calc
      _ = ∑ V ∈ planes U W, ∑ _x ∈ elts V \ elts W, (1:ℕ) := by
        rw [← smul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro V hV
        obtain ⟨⟨_,eq⟩,le⟩ := mem_planes.mp hV
        rw [sum_const,nsmul_eq_mul,Nat.mul_one,card_elts_diff le,show dim U - 1 = dim V by omega]
        rfl
      _ = ∑ x ∈ elts U \ elts W, ∑ V ∈ planes U (W ⊔ Submodule.span Bit {x}), (1:ℕ) := by
        refine sum_comm' ?_
        intro V x
        simp only [mem_planes,mem_sdiff,mem_elts,sup_le_iff,Submodule.span_le,Set.singleton_subset_iff]
        constructor
        · rintro ⟨⟨⟨le,eq⟩,wv⟩,inV,no⟩
          exact ⟨⟨⟨le,eq⟩,wv,inV⟩,le inV,no⟩
        · rintro ⟨⟨⟨le,eq⟩,wv,inV⟩,_,no⟩
          exact ⟨⟨⟨le,eq⟩,wv⟩,inV,no⟩
      _ = _ := by
        rw [← card_elts_diff h.le,← smul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro x hx
        obtain ⟨hu,hw⟩ := mem_sdiff.mp hx
        have ne : x ∉ W := fun he => hw (mem_elts.mpr he)
        have eq := dim_join ne
        have sub : W ⊔ Submodule.span Bit {x} < U := by
          refine lt_of_le_of_ne (sup_le h.le ?_) ?_
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elts.mp hu))
          · intro he
            rw [he] at eq
            omega
        rw [sum_const,nsmul_eq_mul,Nat.mul_one,planes_count _ _ sub,eq]
        rw [show dim U - (dim W + 1) = dim U - 1 - dim W by omega]
        rfl
  have pos : 0 < 2 ^ (dim U - 1) - 2 ^ dim W :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [count]
  have hpow (d : ℕ) (hd : dim W ≤ d) :
      2 ^ d - 2 ^ dim W = (2 ^ (d - dim W) - 1)*2 ^ dim W := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.pow_sub_mul_pow _ hd]
  rw [hpow (dim U) (by omega),hpow (dim U - 1) (by omega)]
  ac_rfl
termination_by dim U - dim W
decreasing_by omega

theorem planes_odd (U W : Space A) (h : W < U) : ((planes U W).card : Bit) = 1 := by
  have lt : dim W < dim U := Submodule.finrank_lt_finrank_of_lt h
  have c : (planes U W).card + 1 = 2 ^ (dim U - dim W) := by
    rw [planes_count U W h,Nat.sub_add_cancel]
    exact Nat.one_le_pow _ _ (by decide)
  have d := congrArg (Nat.cast : ℕ → Bit) c
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    show (↑(2:ℕ) : Bit) = 0 by decide,zero_pow (by omega : dim U - dim W ≠ 0)] at d
  exact add_right_cancel (d.trans (CharTwo.add_self_eq_zero _).symm)

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

def dark (U : Space A) (a : A) :=
  U ⊓ LinearMap.ker (LinearMap.proj a : (A → Bit) →ₗ[Bit] Bit)

@[simp] theorem mem_dark {U : Space A} {a : A} {x : A → Bit} :
    x ∈ dark U a ↔ x ∈ U ∧ x a = 0 := by
  simp [dark]

theorem dark_iff {U V : Space A} (le : V ≤ U) {a : A} :
    V ≤ dark U a ↔ ¬ lit V a := by
  constructor
  · rintro h ⟨x,hx,nz⟩
    exact nz (mem_dark.mp (h hx)).2
  · intro hn x hx
    exact mem_dark.mpr ⟨le hx,by_contra (fun he => hn ⟨x,hx,he⟩)⟩

theorem mem_down_dark {U : Space A} {a : A} (ha : lit U a) : dark U a ∈ down U := by
  obtain ⟨x,hx,ne⟩ := ha
  have eq : dark U a ⊔ Submodule.span Bit {x} = U := by
    refine le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_
    intro y hy
    let b := y a / x a
    refine Submodule.mem_sup.mpr ⟨y-b•x,mem_dark.mpr ⟨U.sub_mem hy (U.smul_mem b hx),?_⟩,
      b•x,Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,sub_add_cancel _ _⟩
    simp [b,div_mul_cancel₀ _ ne]
  have no : x ∉ dark U a := fun h => ne (mem_dark.mp h).2
  exact mem_down.mpr ⟨inf_le_left,(dim_join no).symm.trans (congrArg dim eq)⟩

theorem down_dark_unique {U V : Space A} (hv : V ∈ down U) {a : A}
    (hu : lit U a) (hn : ¬ lit V a) : V = dark U a := by
  have le := (dark_iff (mem_down.mp hv).1).mpr hn
  by_contra he
  have lt : dim V < dim (dark U a) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le he)
  have := (mem_down.mp hv).2
  have := (mem_down.mp (mem_down_dark hu)).2
  omega

theorem planes_lamp_sum {U W : Space A} (hw : W < U) :
    ∑ V ∈ planes U W, lamp V = lamp W := by
  funext a
  rw [Finset.sum_apply]
  by_cases lw : lit W a
  · have eq : ∀ V ∈ planes U W, lamp V a = 1 :=
      fun V hv => if_pos (lit_mono (mem_planes.mp hv).2 lw)
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,planes_odd U W hw,mul_one]
    exact (if_pos lw).symm
  rw [lamp,if_neg lw]
  by_cases lu : lit U a
  · have key : dark U a ∈ planes U W :=
      mem_filter.mpr ⟨mem_down_dark lu,(dark_iff hw.le).mpr lw⟩
    have eq : ∀ V ∈ (planes U W).erase (dark U a), lamp V a = 1 := by
      intro V hv
      obtain ⟨ne,mem⟩ := mem_erase.mp hv
      apply if_pos
      exact by_contra (fun hn => ne (down_dark_unique (mem_filter.mp mem).1 lu hn))
    have no : ¬ lit (dark U a) a := by
      rintro ⟨x,hx,nz⟩
      exact nz (mem_dark.mp hx).2
    rw [← sum_erase_add _ _ key,sum_congr rfl eq,lamp,if_neg no,add_zero,sum_const,nsmul_eq_mul,mul_one]
    have c := congrArg (Nat.cast : ℕ → Bit) (card_erase_add_one key)
    rw [Nat.cast_add,Nat.cast_one,planes_odd _ _ hw] at c
    exact add_right_cancel (c.trans (zero_add _).symm)
  exact sum_eq_zero fun V hv => if_neg (fun h => lu (lit_mono (mem_planes.mp hv).1.1 h))

theorem down_odd {U : Space A} (hu : U ≠ ⊥) : ((down U).card : Bit) = 1 := by
  simpa [planes] using planes_odd U ⊥ (bot_lt_iff_ne_bot.mpr hu)

theorem hidden_del {U V : Space A} (hv : V ∈ down U) {z : Ch A}
    (hz : At (fun s => ¬ detects U s) z) :
    At (fun s => ¬ detects V s) (del (lamp U - lamp V) z) := by
  refine hz.del_of _ ?_
  intro s hs i hi he hdet
  have ne : lamp U i ≠ lamp V i := sub_ne_zero.mp he
  have hn : ¬ lit V i := by
    intro lv
    exact ne (by simp [lamp,lv,lit_mono (mem_down.mp hv).1 lv])
  have lu : lit U i := by
    by_contra h
    exact ne (by simp [lamp,h,hn])
  apply hs
  intro x hx hzero
  apply hdet
  · rw [down_dark_unique hv lu hn]
    exact mem_dark.mpr ⟨hx,hzero i hi⟩
  exact fun a ha => hzero a (mem_of_mem_erase ha)

end
end Gillibert.Mosaic
end

section
/-! Chains carried by flags of subspaces. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

abbrev Marks (A : Type) := List (Space A) → Ch A

def pre (f : Marks A) (u : Space A) : Marks A := fun L => f (u::L)

def alt (f : Marks A) : Marks A
  | [] => 0
  | u::L => f L + alt (pre f u) L

theorem alt_alt (f : Marks A) (L : List (Space A)) : alt (alt f) L = 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons u L ih =>
    rw [alt, show pre (alt f) u = fun T => f T + alt (pre f u) T from rfl]
    have add (f g : Marks A) (T : List (Space A)) :
        alt (fun M => f M + g M) T = alt f T + alt g T := by
      induction T generalizing f g with
      | nil => simp [alt]
      | cons v T ht =>
        simp only [alt]
        rw [show pre (fun M => f M + g M) v =
          (fun M => pre f v M + pre g v M) from rfl,ht]
        ac_rfl
    rw [add,ih,add_zero]
    apply LinearMap.ext
    intro g
    exact CharTwo.add_self_eq_zero _

theorem del_alt (p : A → Bit) (f : Marks A) (L : List (Space A)) :
    del p (alt f L) = alt (fun T => del p (f T)) L := by
  induction L generalizing f with
  | nil => exact map_zero _
  | cons u L ih =>
    rw [alt,map_add,ih,alt]
    rfl

theorem alt_congr {f g : Marks A} {L : List (Space A)}
    (eq : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → f T = g T) :
    alt f L = alt g L := by
  induction L generalizing f g with
  | nil => rfl
  | cons u L ih =>
    simp only [alt]
    rw [eq L ((List.Sublist.refl L).cons u) rfl]
    congr 1
    apply ih
    intro T ht hl
    exact eq (u::T) (ht.cons_cons u) (congrArg Nat.succ hl)

theorem At.alt_of {P : Family A} {f : Marks A} {L : List (Space A)}
    (h : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → At P (f T)) :
    At P (alt f L) := by
  induction L generalizing f with
  | nil => exact At.zero _
  | cons u L ih =>
    rw [alt]
    refine (h L ((List.Sublist.refl L).cons u) rfl).add (ih ?_)
    exact fun T ht hl => h (u::T) (ht.cons_cons u) (congrArg Nat.succ hl)

def Flag (U : Space A) (L : List (Space A)) :=
  L.Pairwise (· > ·) ∧ ∀ V ∈ L, V ≠ ⊥ ∧ V ≤ U

theorem Flag.sub {U : Space A} {L T : List (Space A)} (h : Flag U L) (s : T.Sublist L) :
    Flag U T := ⟨h.1.sublist s,fun V hv => h.2 V (s.subset hv)⟩

theorem Flag.mono {U W : Space A} {L : List (Space A)} (h : Flag U L) (le : U ≤ W) :
    Flag W L :=
  ⟨h.1,fun V hv => ⟨(h.2 V hv).1, (h.2 V hv).2.trans le⟩⟩

theorem Flag.top {W U : Space A} {L : List (Space A)} (h : Flag W (U::L)) :
    Flag U (U::L) := by
  refine ⟨h.1,fun V hv => ⟨(h.2 V hv).1,?_⟩⟩
  rcases List.mem_cons.mp hv with rfl|hv
  · exact le_rfl
  exact ((List.pairwise_cons.mp h.1).1 _ hv).le

theorem Flag.cons {V U : Space A} {L : List (Space A)} (h : Flag V L) (lt : V < U) :
    Flag U (U::L) := by
  refine ⟨List.pairwise_cons.mpr ⟨?_,h.1⟩,?_⟩
  · exact fun W hw => (h.2 W hw).2.trans_lt lt
  · intro W hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨ne_of_gt (bot_le.trans_lt lt),le_rfl⟩
    exact ⟨(h.2 W hw).1,(h.2 W hw).2.trans lt.le⟩

variable [Fintype A]

omit [Fintype A] in
theorem dim_bot : dim (⊥ : Space A) = 0 := finrank_bot _ _

theorem dim_pos {U : Space A} (h : U ≠ ⊥) : 0 < dim U := by
  rw [←dim_bot (A := A)]
  exact Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)

theorem Flag.length {U : Space A} {L : List (Space A)} (h : Flag U L) :
    L.length ≤ dim U := by
  induction L generalizing U with
  | nil => exact Nat.zero_le _
  | cons V L ih =>
    have hv := h.2 V List.mem_cons_self
    have le : dim V ≤ dim U := Submodule.finrank_mono hv.2
    rw [List.length_cons]
    apply le_trans _ le
    cases L with
    | nil => exact dim_pos hv.1
    | cons W L =>
      have lt : dim W < dim V := Submodule.finrank_lt_finrank_of_lt
        ((List.pairwise_cons.mp h.1).1 W List.mem_cons_self)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt
        (ih (h.sub ((List.Sublist.refl _).cons V)).top) lt)

def localFaces (C : Family A) (U : Space A) : Family A :=
  fun s => C s ∧ ∀ a ∈ s, lit U a

omit [Fintype A] in
theorem localFaces_mono {C : Family A} {U W : Space A} (le : U ≤ W) {k : ℕ} (a : Finset A)
    (h : Grade (localFaces C U) k a) : Grade (localFaces C W) k a :=
  ⟨⟨h.1.1,fun x hx => lit_mono le (h.1.2 x hx)⟩,h.2⟩

end
end Gillibert.Mosaic
end

section
/-! Construction of a carried chain per flag, by filling. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

def Carried (C : Family A) (W : Space A) (f : Marks A) (L : List (Space A)) (z : Ch A) :=
  bd A z = alt f L ∧ ∀ U ≤ W, Flag U L → At (Grade (localFaces C U) L.length) z

variable [Fintype A] {C : Family A} {W : Space A}

theorem extend_carried
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U))
    (f : Marks A) (L : List (Space A)) (hl : Flag W L) (hp : L ≠ [])
    (ih : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → Carried C W f T (f T)) :
    ∃ z, Carried C W f L z := by
  cases L with
  | nil => exact (hp rfl).elim
  | cons V L =>
    have hv := (hl.2 _ List.mem_cons_self).2
    have hc : bd A (alt f (V::L)) = 0 := by
      rw [bd,del_alt]
      exact (alt_congr (g := alt f) (fun T hs ht => (ih T hs ht).1)).trans (alt_alt f (V::L))
    have ha : At (Grade (localFaces C V) L.length) (alt f (V::L)) := by
      apply At.alt_of
      intro T hs ht
      rw [← Nat.succ.inj ht]
      exact (ih T hs ht).2 _ hv (hl.top.sub hs)
    obtain ⟨z,hz,he⟩ := h V hv L.length hl.top.length _ ha hc
    exact ⟨z,he,fun U _ hu => hz.mono (localFaces_mono (hu.2 _ List.mem_cons_self).2)⟩

theorem carried_upto (empty : C ∅)
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) (k : ℕ) :
    ∃ f : Marks A, f [] = emptyPoint A ∧
      ∀ L : List (Space A), Flag W L → L.length ≤ k → Carried C W f L (f L) := by
  induction k with
  | zero =>
    refine ⟨fun _ => emptyPoint A,rfl,?_⟩
    intro L _ hl
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    exact ⟨bd_emptyPoint,fun _ _ _ f hf => hf ∅ ⟨⟨empty,by simp⟩,rfl⟩⟩
  | succ k ih =>
    obtain ⟨f,fe,hf⟩ := ih
    have next (L : List (Space A)) :
        ∃ z, Flag W L → L.length = k+1 → Carried C W f L z := by
      by_cases good : Flag W L ∧ L.length = k+1
      · obtain ⟨z,hz⟩ := extend_carried h f L good.1
          (by intro eq; have := good.2; simp [eq] at this)
          (fun T hs ht => hf _ (good.1.sub hs) (Nat.le_of_succ_le_succ (ht.trans good.2).le))
        exact ⟨z,fun _ _ => hz⟩
      exact ⟨0,fun h1 h2 => (good ⟨h1,h2⟩).elim⟩
    choose z hz using next
    let g : Marks A := fun L => if L.length ≤ k then f L else z L
    refine ⟨g,by simp [g,fe],?_⟩
    intro L hL le
    have here : Carried C W f L (g L) := by
      unfold g
      split
      · next h => exact hf _ hL h
      · exact hz _ hL (by omega)
    refine ⟨here.1.trans (alt_congr ?_),here.2⟩
    intro T hs ht
    exact (if_pos (show T.length ≤ k by omega)).symm

theorem carried (empty : C ∅) (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) :
    ∃ f : Marks A, f [] = emptyPoint A ∧
      ∀ L : List (Space A), Flag W L → Carried C W f L (f L) := by
  obtain ⟨f,hf,hc⟩ := carried_upto empty h (dim W)
  exact ⟨f,hf,fun L hL => hc _ hL hL.length⟩

end
end Gillibert.Mosaic
end

section
/-! Contract full flags with the support lamps. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

theorem del_sub (p q : A → Bit) (z : Ch A) :
    del (p-q) z = del p z - del q z := by
  apply LinearMap.ext
  intro f
  change z _ = z _ - z _
  rw [← map_sub]
  congr 1
  funext a
  simp [cobd_apply,sub_mul,sum_sub_distrib]

variable [Fintype A]

def wreath : ℕ → Space A → Marks A → Ch A
  | 0,_,f => f []
  | k+1,U,f => del (lamp U) (∑ V ∈ down U, wreath k V (pre f U))

def fan (k : ℕ) (U : Space A) (f : Marks A) : Ch A :=
  ∑ V ∈ down U, wreath k V f

theorem wreath_succ (k : ℕ) (U : Space A) (f : Marks A) :
    wreath (k+1) U f = del (lamp U) (fan k U (pre f U)) := rfl

theorem wreath_add (k : ℕ) (U : Space A) (f g : Marks A) :
    wreath k U (fun L => f L + g L) = wreath k U f + wreath k U g := by
  induction k generalizing U f g with
  | zero => rfl
  | succ k ih =>
    simp only [wreath_succ,fan,show pre (fun T => f T + g T) U =
      (fun T => pre f U T + pre g U T) from rfl,ih,sum_add_distrib,map_add]

theorem fan_add (k : ℕ) (U : Space A) (f g : Marks A) :
    fan k U (fun L => f L + g L) = fan k U f + fan k U g := by
  simp only [fan,wreath_add,sum_add_distrib]

theorem del_wreath (p : A → Bit) (k : ℕ) (U : Space A) (f : Marks A) :
    del p (wreath k U f) = wreath k U (fun L => del p (f L)) := by
  induction k generalizing U f with
  | zero => rfl
  | succ k ih =>
    rw [wreath_succ,del_comm,wreath_succ]
    simp only [fan,map_sum,ih]
    rfl

theorem del_fan (p : A → Bit) (k : ℕ) (U : Space A) (f : Marks A) :
    del p (fan k U f) = fan k U (fun L => del p (f L)) := by
  simp only [fan,map_sum,del_wreath]

theorem del_wreath_self {k : ℕ} {U : Space A} (hu : dim U = k) (f : Marks A) :
    del (lamp U) (wreath k U f) = 0 := by
  cases k with
  | zero =>
    have bot : U = ⊥ := by_contra (fun he => (dim_pos he).ne' hu)
    rw [bot,lamp_bot]
    apply LinearMap.ext
    intro g
    simp [del_apply,show cobd (0 : A → Bit) g = 0 by ext; simp [cobd_apply]]
  | succ k => rw [wreath_succ,del_self]

theorem wreath_congr {k : ℕ} {U : Space A} {f g : Marks A}
    (eq : ∀ L : List (Space A), Flag U L → L.length = k → f L = g L) :
    wreath k U f = wreath k U g := by
  induction k generalizing U f g with
  | zero => exact eq [] ⟨List.Pairwise.nil,by simp⟩ rfl
  | succ k ih =>
    rw [wreath_succ,wreath_succ]
    apply congrArg
    apply sum_congr rfl
    intro V hv
    exact ih fun L hl he => eq _ (hl.cons (smaller hv)) (congrArg Nat.succ he)

theorem fan_congr {k : ℕ} {U : Space A} {f g : Marks A}
    (eq : ∀ V ∈ down U, ∀ L : List (Space A), Flag V L → L.length = k → f L = g L) :
    fan k U f = fan k U g :=
  sum_congr rfl (fun V hv => wreath_congr (eq V hv))

theorem wreath_hidden {k : ℕ} {U : Space A} {f : Marks A} (hu : dim U = k)
    (h : ∀ L : List (Space A), Flag U L → L.length = k →
      At (fun s => ¬ detects U s) (f L)) :
    wreath k U f = 0 := by
  induction k generalizing U f with
  | zero =>
    have bot : U = ⊥ := by_contra (fun he => (dim_pos he).ne' hu)
    exact (h [] ⟨List.Pairwise.nil,by simp⟩ rfl).empty (by
      intro s
      simp [bot,detects])
  | succ k ih =>
    rw [wreath_succ,fan,map_sum]
    apply sum_eq_zero
    intro V hv
    have d := Nat.succ.inj ((mem_down.mp hv).2.trans hu)
    rw [← sub_zero (del (lamp U) _),← del_wreath_self d (pre f U),← del_sub,del_wreath,del_wreath_self d]
    exact ih d (fun L hl he => hidden_del hv (h _ (hl.cons (smaller hv)) (congrArg Nat.succ he)))

end
end Gillibert.Mosaic
end

section
/-! An elementary topological Hall theorem for binary spaces. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

theorem fan_alt {k : ℕ} {U : Space A} (hu : dim U = k+1) (f : Marks A) :
    fan k U (alt f) = 0 := by
  induction k generalizing U f with
  | zero =>
    exact sum_eq_zero (fun V _ => rfl)
  | succ k ih =>
    let s := univ.filter (fun W : Space A => W ≤ U ∧ dim W = k)
    calc
      _ = ∑ V ∈ down U, ∑ W ∈ down V, del (lamp V) (wreath k W f) := by
        apply sum_congr rfl
        intro V hv
        have d := Nat.succ.inj ((mem_down.mp hv).2.trans hu)
        rw [wreath_succ, show pre (alt f) V = (fun T => f T + alt (pre f V) T) from rfl,
          fan_add,ih d,add_zero,fan,map_sum]
      _ = ∑ W ∈ s, ∑ V ∈ planes U W, del (lamp V) (wreath k W f) := by
        refine sum_comm' ?_
        intro V W
        simp only [mem_down,mem_planes,s,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨⟨vu,dv⟩,wv,dw⟩
          exact ⟨⟨⟨vu,dv⟩,wv⟩,wv.trans vu,by omega⟩
        · rintro ⟨⟨⟨vu,dv⟩,wv⟩,_,dw⟩
          exact ⟨⟨vu,dv⟩,wv,by omega⟩
      _ = 0 := by
        apply sum_eq_zero
        intro W hw
        obtain ⟨wu,dw⟩ := (mem_filter.mp hw).2
        have lt : W < U := lt_of_le_of_ne wu (fun h => by rw [h] at dw; omega)
        rw [←del_sum,planes_lamp_sum lt,del_wreath_self dw]

theorem wreath_carried {C : Family A} {W : Space A} {f : Marks A}
    (empty : f [] = emptyPoint A)
    (h : ∀ L : List (Space A), Flag W L → Carried C W f L (f L))
    {k : ℕ} {U : Space A} (le : U ≤ W) (hu : dim U = k) :
    wreath k U f = emptyPoint A := by
  induction k generalizing U with
  | zero => exact empty
  | succ k ih =>
    have ne : U ≠ ⊥ := fun he => by rw [he,dim_bot] at hu; omega
    calc
      _ = fan k U (fun L => del (lamp U) (pre f U L)) := by rw [wreath_succ,del_fan]
      _ = fan k U (fun L => f L + alt (pre f U) L) := by
        apply fan_congr
        intro V hv L hl hlk
        have good := hl.cons (smaller hv)
        obtain ⟨b,car⟩ := h _ (good.mono le)
        have eq := del_congr (p := lamp U) (q := fun _ => 1)
          (car _ le good) (fun s hs i hi => if_pos (hs.1.2 i hi))
        exact eq.trans b
      _ = fan k U f := by rw [fan_add,fan_alt hu,add_zero]
      _ = ∑ _ ∈ down U, emptyPoint A := by
        exact sum_congr rfl (fun V hv =>
          ih ((mem_down.mp hv).1.trans le) (Nat.succ.inj ((mem_down.mp hv).2.trans hu)))
      _ = emptyPoint A := by
        apply LinearMap.ext
        intro g
        rw [LinearMap.sum_apply,sum_const,nsmul_eq_mul,down_odd ne,one_mul]

/-- If all support restrictions have sufficiently high reduced homological
connectivity, some face detects the given binary space. -/
theorem hall {C : Family A} (empty : C ∅) (W : Space A)
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) :
    ∃ s, C s ∧ s.card = dim W ∧ detects W s := by
  obtain ⟨f,fe,hf⟩ := carried empty h
  have one : wreath (dim W) W f = emptyPoint A := wreath_carried fe hf le_rfl rfl
  by_contra hn
  apply emptyPoint_ne_zero (A := A)
  rw [← one]
  apply wreath_hidden rfl
  intro L hl he
  refine ((hf _ hl).2 _ le_rfl hl).mono ?_
  exact fun s hs hdet => hn ⟨s,hs.1.1,hs.2.trans he,hdet⟩

end
end Gillibert.Mosaic
end

section
/-! The homology bound for two matroids, using deletion and contraction.
The bound and its transversal application are due to Aharoni and Berger. -/
namespace Gillibert.Confluence
open Finset Mosaic
open scoped Classical
noncomputable section

variable {E : Type} {r s : Finset E → ℕ} {U T : Finset E}

lemma link_step {C : Family E} {n : ℕ} {e : E}
    (h : Hered C) (a : Eta (avoid C {e}) n)
    (b : Eta (link C {e}) (n-1)) : Eta C n := by
  intro k hk z hz cyc
  have fill : ∃ w, At (Grade C (k+1)) w ∧ localize {e} (bd E w) = localize {e} z := by
    cases k with
    | zero =>
      refine ⟨0,fun _ _ => rfl,?_⟩
      rw [map_zero,map_zero,localize_zero hz]
      intro t ht sub
      have := card_le_card sub
      rw [ht.2,card_singleton] at this
      omega
    | succ k =>
      have c : bd E (localize {e} z) = 0 := by rw [←localize_bd,cyc,map_zero]
      have m := hz.localize_link (T:={e})
      rw [card_singleton,Nat.add_sub_cancel] at m
      obtain ⟨y,hy,eq⟩ := b k (by omega) _ m c
      have supp := hy.thicken_link
      rw [card_singleton,add_comm 1] at supp
      refine ⟨thicken {e} y,supp,?_⟩
      rw [localize_bd,localize_thicken hy (fun _ q => q.1.1),eq]
  obtain ⟨w,hw,eq⟩ := fill
  have hn := (hz.sub (hw.bd_grade h)).of_localize_zero (T:={e})
    (by rw [map_sub,eq,sub_self])
  obtain ⟨v,hv,fv⟩ := a k hk _ hn (by rw [map_sub,cyc,bd,del_self,sub_zero])
  refine ⟨v+w,?_,by rw [map_add,fv,sub_add_cancel]⟩
  intro f hf
  rw [LinearMap.add_apply,hv f (fun t ht => hf t ⟨ht.1.1,ht.2⟩),hw f hf,zero_add]

def both (r s : Finset E → ℕ) (U : Finset E) : Family E :=
  fun T => Free r T ∧ Free s T ∧ T ⊆ U

lemma hereditary (h : Rank r) (k : Rank s) (U : Finset E) :
    Hered (both r s U) :=
  fun _ a _ sub => ⟨h.free a.1 sub,k.free a.2.1 sub,sub.trans a.2.2⟩

lemma shrink_free (h : Rank r) {e : E} (one : Free r {e}) (ne : e ∉ T) :
    Free (shrink r {e}) T ↔ Free r ({e} ∪ T) := by
  unfold Free shrink
  rw [one,card_singleton,singleton_union,card_insert_of_notMem ne]
  have z := h.mono (subset_insert e T)
  have := h.mono (singleton_subset_iff.mpr (mem_insert_self e T))
  rw [one,card_singleton] at this
  omega

lemma link_both (h : Rank r) (k : Rank s) {e : E} (he : e ∈ U)
    (a : Free r {e}) (b : Free s {e}) :
    link (both r s U) {e} = both (shrink r {e}) (shrink s {e}) (U.erase e) := by
  funext T
  apply propext
  by_cases q : e ∈ T
  · have no : ¬ T ⊆ U.erase e := fun g => (mem_erase.mp (g q)).1 rfl
    simp [link,both,no,q]
  simp [link,both,shrink_free h a q,shrink_free k b q,q,insert_subset_iff,he,subset_erase]

lemma reduced_common (h : Rank r) (k : Rank s)
    (fr : Free r T) (fs : Free s T) (e : E) :
    ∃ B ⊆ T, Free (shrink r {e}) B ∧ Free (shrink s {e}) B ∧ B.card = T.card-2 := by
  refine meet (h.shrunk {e}) (k.shrunk {e}) _ _ ?_
  intro A ha
  have first := h.mono (show A ⊆ {e} ∪ A from subset_union_right)
  have snd := k.mono (show T \ A ⊆ {e} ∪ (T \ A) from subset_union_right)
  rw [h.free fr ha] at first
  rw [k.free fs sdiff_subset,card_sdiff_of_subset ha] at snd
  have := h.unit e
  have := k.unit e
  unfold shrink
  omega

end
end Gillibert.Confluence
end

section
/-! Detect a binary signal space subject to two matroid constraints. -/
namespace Gillibert.Confluence
open Finset Mosaic
open scoped Classical
noncomputable section

variable {E : Type} {r s : Finset E → ℕ} {U T : Finset E}

lemma shared_eta (h : Rank r) (k : Rank s) (U T : Finset E) (fr : Free r T)
    (fs : Free s T) (sub : T ⊆ U) (n : ℕ) (size : 2*n ≤ T.card) :
    Eta (both r s U) n := by
  induction U using Finset.strongInductionOn generalizing r s T n with
  | _ U ih =>
    by_cases zero : n = 0
    · subst n
      exact Eta.zero _
    by_cases whole : T = U
    · subst U
      obtain ⟨e,he⟩ := card_pos.mp (show T.card > 0 by omega)
      refine Eta.cone e (fun A f => ?_) _
      have a := insert_subset he f.2.2
      exact ⟨h.free fr a,k.free fs a,a⟩
    obtain ⟨e,he,no⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,whole⟩)
    have small := erase_ssubset he
    have le : T ⊆ U.erase e := subset_erase.mpr ⟨sub,no⟩
    have d := ih (U.erase e) small h k T fr fs le n size
    by_cases one : both r s U {e}
    · apply link_step (e:=e) (hereditary h k U)
      · have : avoid (both r s U) {e} = both r s (U.erase e) := by
          funext u
          simp [avoid,both,subset_erase,and_assoc]
        rw [this]
        exact d
      rw [link_both h k he one.1 one.2.1]
      obtain ⟨B,bt,a,b,c⟩ := reduced_common h k fr fs e
      exact ih (U.erase e) small (h.shrunk {e}) (k.shrunk {e}) B a b
        (bt.trans le) _ (by omega)
    have eq : both r s U = both r s (U.erase e) := by
      funext B
      apply propext
      constructor
      · intro f
        exact ⟨f.1,f.2.1,subset_erase.mpr ⟨f.2.2,
          fun q => one (hereditary h k U _ f _ (singleton_subset_iff.mpr q))⟩⟩
      intro f
      exact ⟨f.1,f.2.1,f.2.2.trans (erase_subset _ _)⟩
    rw [eq]
    exact d

variable [Fintype E]

def bright (U : Space E) := univ.filter (lit U)
@[simp] lemma mem_bright {U : Space E} {i : E} : i ∈ bright U ↔ lit U i := by
  simp [bright]

theorem detect (h : Rank r) (k : Rank s) (W : Space E)
    (pay : ∀ U ≤ W, Budget r s (bright U) (2 * dim U)) :
    ∃ T : Finset E, Free r T ∧ Free s T ∧ T.card = dim W ∧ detects W T := by
  let C : Family E := fun B => Free r B ∧ Free s B
  have good : ∀ U ≤ W, Eta (localFaces C U) (dim U) := by
    intro U le
    have e : localFaces C U = both r s (bright U) := by
      funext T
      simp only [localFaces,C,both,Finset.subset_iff,mem_bright,and_assoc]
    rw [e]
    obtain ⟨T,ts,f,g,len⟩ := meet h k _ _ (pay U le)
    exact shared_eta h k _ _ f g ts _ len.ge
  obtain ⟨T,⟨a,b⟩,w⟩ := hall (C:=C) ⟨h.empty,k.empty⟩ W good
  exact ⟨T,a,b,w⟩



end
end Gillibert.Confluence
end

section
/-! An orbit average for packing the colored links. -/
namespace Gillibert.Confluence
open Finset Mosaic
open scoped Classical
noncomputable section

variable {E K : Type} [Fintype K] [Group K] (σ : K → Equiv.Perm E)

def Moves := ∀ g h : K, ∀ e : E, σ (g*h) e = σ h (σ g e)
def Stable (A : Finset E) := ∀ g : K, A.image (σ g) = A
def visits (T : Bool → Finset E) (A : Finset E) :=
  ∑ g : K, ∑ b : Bool, (((T b).image (σ g)) ∩ A).card

omit [Group K] in
lemma visits_add (T : Bool → Finset E) (A B : Finset E) :
    visits σ T (A ∪ B) + visits σ T (A ∩ B) = visits σ T A + visits σ T B := by
  unfold visits
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro b _
  let Y := (T b).image (σ g)
  change (Y ∩ (A ∪ B)).card + (Y ∩ (A ∩ B)).card = _
  rw [show Y ∩ (A ∪ B) = (Y ∩ A) ∪ (Y ∩ B) by ext; simp; tauto,
    show Y ∩ (A ∩ B) = (Y ∩ A) ∩ (Y ∩ B) by ext; simp; tauto]
  exact card_union_add_card_inter _ _

lemma visits_move (m : Moves σ) (T : Bool → Finset E) (A : Finset E) (k : K) :
    visits σ T (A.image (σ k)) = visits σ T A := by
  unfold visits
  rw [← Equiv.sum_comp (Equiv.mulRight k) (fun g => ∑ b : Bool,
    (((T b).image (σ g)) ∩ A.image (σ k)).card)]
  refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
  have eq : (T b).image (σ (g*k)) = ((T b).image (σ g)).image (σ k) := by
    rw [image_image]
    exact image_congr (fun e _ => m _ _ e)
  change ((T b |>.image (σ (g*k))) ∩ A.image (σ k)).card = _
  rw [eq,←image_inter _ _ (σ k).injective,card_image_of_injective _ (σ k).injective]

variable [Fintype E]

lemma invariant_cost (m : Moves σ) {r : Finset E → ℕ} (h : Rank r)
    (inv : ∀ A g, r (A.image (σ g)) = r A)
    (T : Bool → Finset E)
    (enough : ∀ A, Stable σ A → ∑ b, (T b ∩ A).card ≤ r A) (B : Finset E) :
    visits σ T B ≤ Fintype.card K * r B := by
  let d (A : Finset E) := (visits σ T A : ℤ) - (Fintype.card K * r A : ℕ)
  obtain ⟨A,best⟩ := Finite.exists_max d
  let Z := {X // d X = d A}
  let : Nonempty Z := ⟨⟨A,rfl⟩⟩
  obtain ⟨⟨C,c⟩,wide⟩ := Finite.exists_max (fun x : Z => x.val.card)
  have st : Stable σ C := by
    intro g
    let D := C.image (σ g)
    have cost : d D = d C := by unfold d D; rw [visits_move σ m,inv]
    have eq : d (C ∪ D) = d A := by
      have a : d C + d D ≤ d (C ∪ D) + d (C ∩ D) := by
        have i : (visits σ T (C ∪ D) : ℤ) + visits σ T (C ∩ D) =
            visits σ T C + visits σ T D := by exact_mod_cast visits_add σ T C D
        have j := Nat.mul_le_mul_left (Fintype.card K) (h.sub C D)
        rw [mul_add,mul_add] at j
        unfold d
        omega
      have := best (C ∩ D)
      have := best (C ∪ D)
      omega
    have le : (C ∪ D).card ≤ C.card := wide ⟨C ∪ D,eq⟩
    have inc : D ⊆ C := (union_eq_left.mp (eq_of_subset_of_card_le subset_union_left le).symm)
    exact eq_of_subset_of_card_le inc (card_image_of_injective _ (σ g).injective).ge
  have good : visits σ T C ≤ Fintype.card K * r C := by
    calc
      _ ≤ ∑ _ : K, r C := by
        apply sum_le_sum
        intro g _
        apply le_trans _ (enough C st)
        apply sum_le_sum
        intro b _
        conv_lhs => rhs; rw [←st g]
        rw [←image_inter _ _ (σ g).injective,card_image_of_injective _ (σ g).injective]
      _ = _ := by simp
  have := (best B).trans c.ge
  unfold d at this
  omega

end
end Gillibert.Confluence
end

section
/-! Average a set of independent columns under right translations. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

theorem detecting (U : Space A) : ∃ s, s.card ≤ dim U ∧ detects U s := by
  by_cases nil : U = ⊥
  · subst U
    exact ⟨∅,Nat.zero_le _,by simp [detects]⟩
  have pos : ∃ a, lit U a := by
    by_contra hn
    apply nil
    apply le_bot_iff.mp
    intro x hx
    change x = (0 : A → Bit)
    funext a
    exact by_contra (fun he => hn ⟨a,x,hx,he⟩)
  obtain ⟨a,ha⟩ := pos
  have d := (mem_down.mp (mem_down_dark ha)).2
  obtain ⟨s,hs,eq⟩ := detecting (dark U a)
  refine ⟨insert a s,(card_insert_le _ _).trans (by omega),?_⟩
  intro x hx le
  exact eq _ (mem_dark.mpr ⟨hx,le a (mem_insert_self _ _)⟩)
    (fun b hb => le _ (mem_insert_of_mem hb))
termination_by dim U
decreasing_by omega

theorem dim_card (U : Space A) : Fintype.card ↥U = 2 ^ dim U := by
  simpa only [show Fintype.card Bit = 2 by exact ZMod.card 2] using
    Module.card_eq_pow_finrank (K := Bit) (V := ↥U)

theorem dim_le_detects {U : Space A} {s : Finset A} (h : detects U s) : dim U ≤ s.card := by
  let f : U → (↥s → Bit) := fun x a => x.val a.val
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine h (x.val-y.val) (U.sub_mem x.property y.property) ?_
    exact fun a ha => sub_eq_zero.mpr (congrFun he ⟨a,ha⟩)
  have le := Fintype.card_le_of_injective f inj
  rw [dim_card,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2,Fintype.card_coe] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

variable {G : Type} [Group G] [Fintype G]

theorem density_of_invariant (W : Space G)
    (action : ∀ x ∈ W, ∀ g : G, (fun a => x (a*g)) ∈ W)
    (small : 9*dim W ≤ 2*Fintype.card G) :
    ∀ U ≤ W, 9*dim U ≤ 2*(univ.filter (lit U)).card := by
  obtain ⟨s,hs,test⟩ := detecting W
  intro U sub
  let p := fun g a : G => lit U (a*g)
  have key (g : G) : dim U ≤ (s.filter (p g)).card := by
    rw [← card_map (Equiv.mulRight g).toEmbedding]
    apply dim_le_detects
    intro x hx zero
    have eq : (fun a => x (a*g)) = 0 := by
      refine test _ (action _ (sub hx) g) ?_
      intro a ha
      by_cases lit : p g a
      · exact zero _ (mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,lit⟩,rfl⟩)
      exact by_contra (fun he => lit ⟨x,hx,he⟩)
    funext a
    simpa using congrFun eq (a*g⁻¹)
  have count : Fintype.card G * dim U ≤ s.card * (univ.filter (lit U)).card := by
    calc
      _ = ∑ _ : G, dim U := by simp
      _ ≤ ∑ g : G, (s.filter (p g)).card := sum_le_sum (fun g _ => key g)
      _ = ∑ a ∈ s, (univ.filter (fun g => p g a)).card := by
        have eq (s : Finset G) (r : G → Prop) : (s.filter r).card = ∑ x ∈ s, if r x then 1 else 0 := by simp
        simp_rw [eq]
        rw [sum_comm]
      _ = ∑ _ ∈ s, (univ.filter (lit U)).card := by
        apply sum_congr rfl
        intro a _
        apply card_equiv (Equiv.mulLeft a)
        simp [p]
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  calc
    _ = 9*(Fintype.card G * dim U) := by ac_rfl
    _ ≤ 9*(s.card * (univ.filter (lit U)).card) := Nat.mul_le_mul_left _ count
    _ = (9*s.card) * (univ.filter (lit U)).card := by rw [mul_assoc]
    _ ≤ (2*Fintype.card G) * (univ.filter (lit U)).card :=
      Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ hs) small)
    _ = _ := by ac_rfl

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Confluence
open Finset Mosaic
open scoped Classical
noncomputable section

variable {E K : Type} [Fintype K] [Group K] [Fintype E] {σ : K → Equiv.Perm E}

lemma orbit_budget {r s : Finset E → ℕ} (T : Bool → Finset E)
    (W : Space E) (w : ∀ g b, detects W ((T b).image (σ g)))
    (d : ∀ A, visits σ T A ≤ Fintype.card K * r A)
    (f : ∀ A, visits σ T A ≤ Fintype.card K * s A) {U : Space E} (le : U ≤ W) :
    Budget r s (bright U) (2 * dim U) := by
  intro A sub
  have det (g : K) (b : Bool) : dim U ≤ (((T b).image (σ g)) ∩ bright U).card := by
    apply dim_le_detects
    intro x hx test
    apply w g b x (le hx)
    intro e he
    by_contra hn
    exact hn (test e (mem_inter.mpr ⟨he,mem_bright.mpr ⟨x,hx,hn⟩⟩))
  have dn : Fintype.card K * (2 * dim U) ≤ visits σ T (bright U) := calc
    _ = ∑ _ : K, ∑ _ : Bool, dim U := by simp
    _ ≤ _ := sum_le_sum fun g _ => sum_le_sum fun b _ => det g b
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=K))
  have step := visits_add σ T A (bright U \ A)
  rw [union_sdiff_of_subset sub] at step
  rw [Nat.mul_add]
  exact dn.trans (by have := d A; have := f (bright U \ A); omega)

structure Admits (σ : K → Equiv.Perm E) (T : Bool → Finset E)
    (r : Finset E → ℕ) : Prop where
  rank : Rank r
  equiv : ∀ A g, r (A.image (σ g)) = r A
  pay : ∀ A, Stable σ A → ∑ b, (T b ∩ A).card ≤ r A

lemma packing (m : Moves σ) {r s : Finset E → ℕ} {T : Bool → Finset E}
    (W : Space E) (w : ∀ g b, detects W ((T b).image (σ g)))
    (a : Admits σ T r) (b : Admits σ T s) :
    ∃ B, Free r B ∧ Free s B ∧ detects W B := by
  obtain ⟨B,h,k,_,g⟩ := detect a.rank b.rank W (fun _ le => orbit_budget T W w
    (invariant_cost σ m a.rank a.equiv T a.pay)
    (invariant_cost σ m b.rank b.equiv T b.pay) le)
  exact ⟨B,h,k,g⟩



end
end Gillibert.Confluence
end

section
/-! Graphic ranks and component colors read from binary functions. -/
namespace Gillibert.Confluence
open Finset Mosaic Module Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A : Type} (l r : E → A)

def flat (S : Finset E) : Space A where
  carrier := {f | ∀ e ∈ S, f (l e) = f (r e)}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg e he
    rw [Pi.add_apply,Pi.add_apply,hf e he,hg e he]
  smul_mem' := by
    intro c f hf e he
    simp only [Pi.smul_apply,hf e he]

variable {l r} {S T : Finset E}
@[simp] lemma mem_flat {f : A → Clique.Bit} :
    f ∈ flat l r S ↔ ∀ e ∈ S, f (l e) = f (r e) := Iff.rfl

lemma flat_le (q : S ⊆ T) : flat l r T ≤ flat l r S :=
  fun _ hf e he => hf e (q he)

variable (l r)

def paint (S : Finset E) (x : A) : flat l r S → Clique.Bit := fun f => f.val x

lemma same_paint (S : Finset E) (i : E) (hi : i ∈ S) :
    paint l r S (l i) = paint l r S (r i) :=
  funext fun f => f.property i hi

variable [Fintype A]

lemma dim_color {B : Type} (U : Space A) (p : A → B)
    (test : ∀ f, f ∈ U ↔ ∀ x y, p x = p y → f x = f y) :
    dim U = classes p := by
  let I := univ.image p
  let c : A → I := fun x => ⟨p x,mem_image_of_mem p (mem_univ x)⟩
  let m : (↥I → Clique.Bit) → U := fun f =>
    ⟨fun x => f (c x),(test _).mpr (fun x y h => congrArg f (Subtype.ext h))⟩
  have inj : Function.Injective m := by
    intro f g e
    funext i
    obtain ⟨x,_,eq⟩ := mem_image.mp i.property
    obtain rfl : i = c x := Subtype.ext eq.symm
    exact congrFun (congrArg Subtype.val e) x
  have sur : Function.Surjective m := by
    intro f
    have ex (i : I) : ∃ x, p x = i.val := (mem_image.mp i.property).imp (fun _ q => q.2)
    choose a ha using ex
    refine ⟨fun i => f.val (a i),Subtype.ext (funext fun x => ?_)⟩
    exact (test _).mp f.property (a (c x)) x (ha (c x))
  have card := Fintype.card_congr (Equiv.ofBijective m ⟨inj,sur⟩)
  rw [dim_card,Fintype.card_fun,Fintype.card_coe,show Fintype.card Clique.Bit = 2 from
    ZMod.card 2] at card
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) card.symm

theorem flat_dim (S : Finset E) : dim (flat l r S) = classes (paint l r S) := by
  apply dim_color
  exact fun f => ⟨fun hf _ _ eq => congrFun eq ⟨f,hf⟩,
    fun h i hi => h _ _ (same_paint l r S i hi)⟩

def gRank (S : Finset E) := Fintype.card A - dim (flat l r S)

lemma gRank_sum (S : Finset E) : gRank l r S + dim (flat l r S) = Fintype.card A := by
  have a := classes_le (paint l r S)
  rw [← flat_dim] at a
  exact Nat.sub_add_cancel a

theorem graphic : Rank (gRank l r) := by
  constructor
  · have eq : flat l r ∅ = ⊤ := by ext; simp
    rw [gRank,eq,dim,finrank_top,finrank_pi,Nat.sub_self]
  · intro S T le
    exact Nat.sub_le_sub_left (Submodule.finrank_mono (flat_le le)) _
  · intro S T
    have eq : flat l r (S ∪ T) = flat l r S ⊓ flat l r T := by
      ext f
      simp only [mem_flat,Submodule.mem_inf,mem_union]
      grind
    have le : flat l r S ⊔ flat l r T ≤ flat l r (S ∩ T) :=
      sup_le (flat_le inter_subset_left) (flat_le inter_subset_right)
    have h := Submodule.finrank_mono le
    have d := Submodule.finrank_sup_add_finrank_inf_eq (flat l r S) (flat l r T)
    have a := gRank_sum l r S
    have b := gRank_sum l r T
    have c := gRank_sum l r (S ∪ T)
    have f := gRank_sum l r (S ∩ T)
    rw [eq] at c
    unfold dim at *
    omega
  · intro e
    let m : (A → Clique.Bit) →ₗ[Clique.Bit] Clique.Bit :=
      LinearMap.proj (R:=Clique.Bit) (φ:=fun _ : A => Clique.Bit) (l e) - LinearMap.proj (R:=Clique.Bit) (φ:=fun _ : A => Clique.Bit) (r e)
    have eq : flat l r {e} = m.ker := by
      ext f
      simp [m,sub_eq_zero]
    have a := m.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le m.range
    rw [finrank_self] at b
    rw [finrank_pi] at a
    rw [gRank,eq,dim]
    omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Module Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B : Type} [Fintype A] {l r : E → A} {S T : Finset E}

def cell (p : A → B) (b : B) := univ.filter (fun x => p x = b)

@[simp] lemma mem_cell {p : A → B} {x : A} {b : B} :
    x ∈ cell p b ↔ p x = b := by simp [cell]

lemma cells_card (p : A → B) :
    ∑ b ∈ univ.image p, (cell p b).card = Fintype.card A := by
  simpa only [cell,card_univ] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=univ.image p) (f:=p)
      fun x hx => mem_image_of_mem p hx).symm

lemma cells_large (p : A → B) (m : ℕ)
    (h : ∀ x, m ≤ (cell p (p x)).card) : m * classes p ≤ Fintype.card A := by
  rw [←cells_card p,mul_comm]
  unfold classes
  rw [← smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  exact h _

lemma eq_of_class {p : A → B} (h : classes p ≤ 1) (x y : A) : p x = p y :=
  card_le_one.mp h _ (mem_image_of_mem p (mem_univ x)) _ (mem_image_of_mem p (mem_univ y))

lemma class_one [Nonempty A] {p : A → B} (h : ∀ x y, p x = p y) : classes p = 1 := by
  apply le_antisymm _ (classes_pos _)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  exact h x y

omit [Fintype A] in
lemma from_conn (q : ConnectedOn l r S) (p : A → B)
    (e : ∀ i ∈ S, p (l i) = p (r i)) (x y : A) : p x = p y := by
  have t := q (fun z => if p z = p y then 1 else 0)
    (fun i hi => by rw [e i hi]) x y
  by_contra hn
  simp [hn] at t

lemma one_flat [Nonempty A] (q : ConnectedOn l r S) : dim (flat l r S) = 1 := by
  rw [flat_dim]
  exact class_one (from_conn q _ (same_paint l r S))

lemma eq_flat (h : T ⊆ S) (e : gRank l r T = gRank l r S) :
    flat l r S = flat l r T := by
  apply Submodule.eq_of_le_of_finrank_le (flat_le h)
  change dim _ ≤ dim _
  have := gRank_sum l r T
  have := gRank_sum l r S
  omega

lemma eq_conn (q : ConnectedOn l r S) (h : T ⊆ S)
    (e : gRank l r T = gRank l r S) : ConnectedOn l r T := by
  have eq := eq_flat h e
  intro f hf
  exact q f (eq.ge (show f ∈ flat l r T from hf))

lemma large_rank (ne : ∀ i, l i ≠ r i)
    (all : ∀ x, ∃ i ∈ S, l i = x ∨ r i = x) :
    Fintype.card A ≤ 2 * gRank l r S := by
  have h : 2 * classes (paint l r S) ≤ Fintype.card A := by
    apply cells_large
    intro x
    obtain ⟨i,hi,hit⟩ := all x
    apply one_lt_card.mpr
    have e := same_paint l r S i hi
    refine ⟨l i,mem_cell.mpr ?_,r i,mem_cell.mpr ?_,ne i⟩ <;> grind
  rw [← flat_dim] at h
  have := gRank_sum l r S
  omega

end
end Gillibert.Confluence
end

section
/-! Pullback, truncation and direct sums of finite ranks. -/
namespace Gillibert.Confluence
open Finset
open scoped Classical
noncomputable section

variable {E F B : Type} {r : Finset E → ℕ}

def quota (m : ℕ) (r : Finset E → ℕ) (S : Finset E) := min m (r S)

lemma Rank.quota (h : Rank r) (m : ℕ) : Rank (Confluence.quota m r) := by
  constructor
  · simp [Confluence.quota,h.empty]
  · exact fun sub => min_le_min le_rfl (h.mono sub)
  · intro S T
    have := h.sub S T
    have := h.mono (show S ∩ T ⊆ S from inter_subset_left)
    have := h.mono (show S ∩ T ⊆ T from inter_subset_right)
    unfold Confluence.quota
    omega
  · exact fun e => (min_le_right _ _).trans (h.unit e)

lemma quota_free (h : Rank r) (m : ℕ) (S : Finset E) :
    Free (quota m r) S ↔ Free r S ∧ S.card ≤ m := by
  unfold Free quota
  have := h.le S
  omega

lemma counting (E : Type) : Rank (Finset.card (α:=E)) :=
  ⟨card_empty,fun e => card_le_card e,fun S T => (card_union_add_card_inter S T).le,
    fun _ => (card_singleton _).le⟩

def along (f : F → E) (r : Finset E → ℕ) (S : Finset F) := r (S.image f)

lemma Rank.along (h : Rank r) (f : F → E) : Rank (Confluence.along f r) := by
  constructor
  · simp [Confluence.along,h.empty]
  · exact fun sub => h.mono (image_subset_image sub)
  · intro S T
    unfold Confluence.along
    rw [image_union]
    apply le_trans _ (h.sub _ _)
    exact Nat.add_le_add_left (h.mono (subset_inter (image_subset_image inter_subset_left)
      (image_subset_image inter_subset_right))) _
  · intro i
    simpa [Confluence.along] using h.unit (f i)

lemma along_free (h : Rank r) (f : F → E) (S : Finset F) :
    Free (along f r) S ↔ Free r (S.image f) ∧ Set.InjOn f (↑S : Set F) := by
  rw [←card_image_iff]
  unfold Free along
  have le : (S.image f).card ≤ S.card := card_image_le
  have := h.le (S.image f)
  omega

def sectionOf (d : E → B) (S : Finset E) (i : B) :=
  S.filter (fun e => d e = i)

@[simp] lemma mem_sectionOf {d : E → B} {S : Finset E} {i : B} {x : E} :
    x ∈ sectionOf d S i ↔ x ∈ S ∧ d x = i := mem_filter

variable [Fintype B]

def pieces (d : E → B) (R : B → Finset E → ℕ) (S : Finset E) :=
  ∑ i, R i (sectionOf d S i)

theorem pieces_rank (d : E → B) (R : B → Finset E → ℕ) (h : ∀ i, Rank (R i)) :
    Rank (pieces d R) := by
  constructor
  · exact sum_eq_zero fun i _ => by simp [sectionOf,(h i).empty]
  · intro S T sub
    exact sum_le_sum fun i _ => (h i).mono (filter_subset_filter _ sub)
  · intro S T
    unfold pieces
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [show sectionOf d (S ∪ T) i = sectionOf d S i ∪ sectionOf d T i by ext; simp; tauto,
        show sectionOf d (S ∩ T) i = sectionOf d S i ∩ sectionOf d T i by ext; simp; tauto]
    exact (h i).sub _ _
  · intro e
    unfold pieces
    rw [sum_eq_single (d e)]
    · exact ((h _).mono (filter_subset _ _)).trans ((h _).unit e)
    · intro i _ ne
      rw [show sectionOf d {e} i = ∅ by ext; simp; grind]
      exact (h i).empty
    · simp

theorem pieces_free (d : E → B) (R : B → Finset E → ℕ) (h : ∀ i, Rank (R i)) (S) :
    Free (pieces d R) S ↔ ∀ i, Free (R i) (sectionOf d S i) := by
  have e : ∑ i, (sectionOf d S i).card = S.card := by
    simpa [sectionOf] using card_eq_sum_card_fiberwise
      (s:=S) (t:=(univ : Finset B)) (f:=d) (fun _ _ => mem_univ _) |>.symm
  unfold Free pieces
  conv_lhs => rhs; rw [←e]
  rw [sum_eq_sum_iff_of_le (fun i _ => (h i).le (sectionOf d S i))]
  simp

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset
open scoped Classical
noncomputable section

variable {E : Type} {r : Finset E → ℕ} {S T U : Finset E}

/-- The dual on U, with all other elements treated as coloops. -/
def dualOn (r : Finset E → ℕ) (U S : Finset E) :=
  S.card + r (U \ S) - r U

lemma dual_count (h : Rank r) (U S : Finset E) :
    dualOn r U S + r U = S.card + r (U \ S) := by
  apply Nat.sub_add_cancel
  have a := h.lip (U \ S) S
  have b := h.mono (show U ⊆ U \ S ∪ S by intro i hi; simp [hi])
  omega

lemma dual_rank (h : Rank r) (U : Finset E) : Rank (dualOn r U) := by
  constructor
  · simp [dualOn]
  · intro S T le
    have := h.lip (U \ T) (T \ S)
    have := h.mono (show U \ S ⊆ (U \ T) ∪ (T \ S) by
      intro i hi
      simp only [mem_sdiff,mem_union] at *
      tauto)
    have := card_sdiff_of_subset le
    have := card_le_card le
    unfold dualOn
    omega
  · intro S T
    have a := dual_count h U (S ∪ T)
    have b := dual_count h U (S ∩ T)
    have c := dual_count h U S
    have d := dual_count h U T
    have e := card_union_add_card_inter S T
    have f := h.sub (U \ S) (U \ T)
    rw [show (U \ S) ∪ (U \ T) = U \ (S ∩ T) by ext; simp; tauto,
        show (U \ S) ∩ (U \ T) = U \ (S ∪ T) by ext; simp; tauto] at f
    omega
  · intro e
    have := h.mono (show U \ {e} ⊆ U from sdiff_subset)
    unfold dualOn
    rw [card_singleton]
    omega

lemma dual_free (h : Rank r) : Free (dualOn r U) T ↔ r (U \ T) = r U := by
  have := dual_count h U T
  unfold Free
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Gillibert.Relief
open scoped Classical
noncomputable section

variable {E D A B : Type} {l r : E → A} {L R : D → B} {u : E ≃ D} {g : A ≃ B}

/-- Preserve incidence, allowing the two ends of each edge to trade places. -/
def Transit (l r : E → A) (L R : D → B) (u : E ≃ D) (g : A ≃ B) :=
  ∀ i, (L (u i) = g (l i) ∧ R (u i) = g (r i)) ∨
    (L (u i) = g (r i) ∧ R (u i) = g (l i))

lemma Transit.symm (t : Transit l r L R u g) : Transit L R l r u.symm g.symm := by
  intro i
  obtain ⟨j,rfl⟩ := u.surjective i
  rcases t j with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

lemma Transit.agree (t : Transit l r L R u g) {X : Type} (f : B → X) (i : E)
    (h : f (L (u i)) = f (R (u i))) : f (g (l i)) = f (g (r i)) := by
  rcases t i with ⟨a,b⟩|⟨a,b⟩
  · exact a ▸ b ▸ h
  exact (by rw [a,b] at h; exact h.symm)

abbrev Mirror (l r : E → A) (g : Equiv.Perm A) (u : Equiv.Perm E) :=
  Transit l r l r u g

variable {g : Equiv.Perm A} {u : Equiv.Perm E}

lemma Transit.both (t : Mirror l r g u) {i : E} {s : Finset A}
    (a : l (u i) ∈ s) (b : r (u i) ∈ s) : g (l i) ∈ s ∧ g (r i) ∈ s := by
  rcases t i with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨x ▸ a,y ▸ b⟩
  exact ⟨y ▸ b,x ▸ a⟩

lemma Transit.cuts (t : Mirror l r g u) (i : E) (s : Finset A) :
    (l (u i) ∈ s.image g ↔ r (u i) ∈ s.image g) ↔ (l i ∈ s ↔ r i ∈ s) := by
  rcases t i with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,iff_comm]

variable (l r)

def moveZone (h : Mirror l r g u) : Equiv.Perm (Zone l r) :=
  Quotient.congr g (by
    intro x y
    constructor
    · intro he f hf
      exact he (fun z => f (g z)) fun i => h.agree f i (hf _)
    · intro he f hf
      have hh (i : E) : f (g.symm (l i)) = f (g.symm (r i)) := h.symm.agree f i (hf _)
      have ht := he (fun z => f (g.symm z)) hh
      simpa using ht)

theorem markMove (h : Mirror l r g u) (i : E) :
    mark l r (u i) = moveZone l r h (mark l r i) := by
  symm
  apply incident
  exact (h i).elim (fun k => .inl k.1) (fun k => .inr k.2)

variable [Fintype E]

/-- The density inequality in Mantel's theorem, restricted to an edge set. -/
def ThinOn (U : Finset E) :=
  ∀ s : Finset A, 4 * (U ∩ inside l r s).card ≤ s.card * s.card

lemma ThinOn.part {l r : E → A} {U T : Finset E} (h : ThinOn l r U)
    (sub : T ⊆ U) : ThinOn l r T :=
  fun s => le_trans (Nat.mul_le_mul_left 4 (card_le_card
    (inter_subset_inter sub (Subset.refl (inside l r s))))) (h s)

end
end Gillibert.Confluence
end

section
open scoped Classical
open Gillibert.Clique Gillibert.Relief Finset Module
noncomputable section
namespace Gillibert.Confluence

variable {A E : Type} [Fintype E] (l r : E → A)

structure Border : Prop where
  ne : ∀ i, l i ≠ r i
  bound : ThinOn l r univ
  deg : ∀ x, (sites l r x).card = 4
  con : ConnectedOn l r univ
  move : ∀ i x, ∃ g u, Mirror l r g u ∧ (l (u i) = x ∨ r (u i) = x)

lemma within_thin (h : Border l r) (s : Finset A) :
    4 * (inside l r s).card ≤ s.card * s.card := by
  simpa only [univ_inter] using h.bound s

theorem rim_move (s : Finset A) {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Mirror l r g u) :
    cuts l r (s.image g) = cuts l r s := by
  rw [cuts_count,cuts_count,← Equiv.sum_comp u (fun i => if ¬(l i ∈ s.image g ↔ r i ∈ s.image g)
    then 1 else (0 : ℕ))]
  exact sum_congr rfl fun i _ => by simp only [h.cuts]

theorem rim_volume (h : Border l r) (s : Finset A) :
    cuts l r s + 2 * (inside l r s).card = s.card * 4 := by
  have eq : ∑ x ∈ s, (sites l r x).card = s.card * 4 := by simp [h.deg]
  have se (x : A) : (sites l r x).card = ∑ i, if l i = x ∨ r i = x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have each (i : E) (x : A) :
      (if l i = x ∨ r i = x then 1 else (0:ℕ)) =
      (if l i = x then 1 else 0) + (if r i = x then 1 else 0) := by
    have := h.ne i
    split_ifs <;> grind
  have ie : (inside l r s).card = ∑ i, if l i ∈ s ∧ r i ∈ s then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [se] at eq
  rw [sum_comm] at eq
  rw [← eq,cuts_count,ie,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [each i]
  rw [sum_add_distrib]
  by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;> simp [a,b,eq_comm]

theorem rim_large (h : Border l r) {s : Finset A} (large : 2 ≤ s.card) (low : cuts l r s ≤ 4) :
    5 ≤ s.card := by
  have e := rim_volume l r h s
  have u := within_thin l r h s
  by_contra! h'
  interval_cases s.card <;> omega



variable [Fintype A]

theorem rim_positive (h : Border l r) {s : Finset A} (ok : Proper s) :
    (boundary l r s).Nonempty := by
  by_contra bad
  let f : A → Bit := fun x => if x ∈ s then 1 else 0
  have he (i : E) (_ : i ∈ (univ : Finset E)) : f (l i) = f (r i) := by
    have e : l i ∈ s ↔ r i ∈ s := by
      by_contra n
      exact bad ⟨i,(mem_boundary _ _).mpr n⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.con f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem rim_exits (h : Border l r) {s : Finset A} (m : Minimal (cuts l r) 2 s)
    (big : 5 ≤ s.card) : s.card ≤ cuts l r s := by
  have ok : Proper s := wide_one.mp ⟨le_trans (by decide) m.good.1,le_trans (by decide) m.good.2⟩
  obtain ⟨i,hi⟩ := rim_positive l r h ok
  have edge := (mem_boundary l r).mp hi
  let pt := fun j => if l j ∈ s then l j else r j
  have cover : s ⊆ (boundary l r s).image pt := by
    intro x hx
    obtain ⟨g,u,hu,hit⟩ := h.move i x
    have dis : s = s.image g ∨ Disjoint s (s.image g) := by
      exact or_iff_not_imp_left.mpr (m.disjoint (cut_rule l r) (by omega)
        (card_image_of_injective _ g.injective) (rim_move _ _ s hu))
    have no : ¬(l (u i) ∈ s ∧ r (u i) ∈ s) := by
      rintro ⟨a,b⟩
      obtain ⟨a,b⟩ := hu.both a b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      · exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
          (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    refine mem_image.mpr ⟨u i,(mem_boundary _ _).mpr ?_,?_⟩
    · grind
    · unfold pt
      split_ifs <;> grind
  exact (card_le_card cover).trans card_image_le

theorem rim_strict (h : Border l r) {t : Finset A} (ht : Wide 2 t) :
    5 ≤ cuts l r t := by
  obtain ⟨s,m⟩ := minimal_exists (cuts l r) ht
  apply le_trans _ (m.cost _ ht)
  by_contra! low
  have big := rim_large l r h m.good.1 (by omega)
  exact (not_le_of_gt low) (big.trans (rim_exits l r h m big))

theorem border_super (h : Border l r) : Super l r := by
  refine ⟨fun s hs => ?_,fun _ a b => rim_strict _ _ h ⟨a,b⟩⟩
  have hl := (wide_one.mpr hs).1
  have hr := (wide_one.mpr hs).2
  rcases Nat.eq_or_lt_of_le hl with e|a
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e.symm
    rw [single_site _ _ h.ne,h.deg]
  rcases Nat.eq_or_lt_of_le hr with e|b
  · obtain ⟨x,hx⟩ := card_eq_one.mp e.symm
    change 4 ≤ cuts l r s
    rw [← (cut_rule l r).sym s,hx,cuts,single_site _ _ h.ne,h.deg]
  exact le_trans (by decide) (rim_strict _ _ h ⟨a,b⟩)



end Gillibert.Confluence
end
end

section
/-! A four-regular bipartite graph with one distinguished tag. -/
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A : Type} [Fintype E] {l r : E → A} {M Z : Finset E}

def atSite (l r : E → A) (M : Finset E) (x : A) := M ∩ sites l r x

@[simp] lemma mem_atSite {i : E} {x : A} :
    i ∈ atSite l r M x ↔ i ∈ M ∧ (l i = x ∨ r i = x) := by simp [atSite]

def Matching (l r : E → A) (M : Finset E) := ∀ x, (atSite l r M x).card = 1

structure District (l r : E → A) (M : Finset E) : Prop where
  reg : Border l r
  hit : Matching l r M
  move : ∀ i x, ∃ g u, Mirror l r g u ∧ (∀ j, u j ∈ M ↔ j ∈ M) ∧ Clique.Touch l r (u i) x

lemma District.tri (h : District l r M) (x : A) :
    (atSite l r Mᶜ x).card = 3 := by
  have eq : atSite l r Mᶜ x = sites l r x \ atSite l r M x := by ext; simp; tauto
  rw [eq,card_sdiff_of_subset (show atSite l r M x ⊆ sites l r x from inter_subset_right),
    h.hit x,h.reg.deg x]

lemma District.ne (h : District l r M) (i : E) : l i ≠ r i := h.reg.ne i

lemma Matching.one (h : Matching l r M) (x : A) : ∃ i ∈ M, l i = x ∨ r i = x := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by rw [h]; decide : 0 < (atSite l r M x).card))
  exact ⟨i,mem_atSite.mp hi⟩

lemma Matching.unique (h : Matching l r M) {x : A} {i j : E}
    (hi : i ∈ M) (hj : j ∈ M) (hx : l i = x ∨ r i = x) (hy : l j = x ∨ r j = x) :
    i = j :=
  card_le_one.mp (h x).le i (mem_atSite.mpr ⟨hi,hx⟩) j (mem_atSite.mpr ⟨hj,hy⟩)

variable [Fintype A]

omit [Fintype A] in
lemma volume (ne : ∀ i, l i ≠ r i) (Z : Finset E) (s : Finset A) :
    ∑ x ∈ s, (atSite l r Z x).card =
      (Z ∩ boundary l r s).card + 2 * (Z ∩ inside l r s).card := by
  have one (x : A) :
      (atSite l r Z x).card = ∑ i ∈ Z, if l i = x ∨ r i = x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext; simp
  have eq (i : E) (x : A) :
      (if l i = x ∨ r i = x then 1 else 0 : ℕ) =
      (if l i = x then 1 else 0) + (if r i = x then 1 else 0) := by
    have := ne i
    split_ifs <;> grind
  have bd : (Z ∩ boundary l r s).card = ∑ i ∈ Z, if ¬(l i ∈ s ↔ r i ∈ s) then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; congr 1; ext; simp
  have ins : (Z ∩ inside l r s).card = ∑ i ∈ Z, if l i ∈ s ∧ r i ∈ s then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; congr 1; ext; simp [inside]
  simp_rw [one]
  rw [sum_comm,bd,ins,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [eq,sum_add_distrib]
  by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;> simp [a,b,eq_comm]

lemma Matching.size (h : Matching l r M) (ne : ∀ i, l i ≠ r i) :
    Fintype.card A = 2 * M.card := by
  have t := volume ne M univ
  have bd : boundary l r univ = ∅ := by ext; simp
  have si : inside l r univ = univ := by ext; simp [inside]
  unfold Matching at h
  simpa [bd,si,h] using t

lemma District.wide [Nonempty A] (h : District l r M) : 8 ≤ Fintype.card A := by
  have eq := double_total l r h.ne h.reg.deg
  have ub := within_thin l r h.reg univ
  have all : inside l r univ = univ := by ext; simp [inside]
  rw [all,card_univ,card_univ] at ub
  have pos := Fintype.card_pos (α := A)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_comm]
  omega

lemma District.six (h : District l r M) {U : Finset A}
    (p : 2 ≤ U.card) (q : 2 ≤ Uᶜ.card) : 6 ≤ (boundary l r U).card := by
  have t := rim_strict _ _ h.reg ⟨p,q⟩
  have u := rim_volume _ _ h.reg U
  unfold cuts at t u
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A : Type} [Fintype E] {l r : E → A} {Z : Finset E}

def costIn (l r : E → A) (Z : Finset E) (S : Finset A) :=
  (Z ∩ boundary l r S).card

lemma cost_eq (l r : E → A) (Z : Finset E) (S : Finset A) :
    costIn l r Z S = cuts (fun i : Z => l i.val) (fun i => r i.val) S := by
  rw [cuts_count,← sum_subtype Z (fun i => Iff.rfl)
    (fun i => if ¬(l i ∈ S ↔ r i ∈ S) then 1 else 0),sum_boole,Nat.cast_id,costIn]
  congr 1
  ext
  simp

lemma cost_move {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Mirror l r g u)
    (pres : ∀ i, u i ∈ Z ↔ i ∈ Z) (S : Finset A) :
    costIn l r Z (S.image g) = costIn l r Z S := by
  have eq : Z ∩ boundary l r (S.image g) = (Z ∩ boundary l r S).image u := by
    ext i
    obtain ⟨j,rfl⟩ := u.surjective i
    simp only [mem_inter,mem_boundary,h.cuts,pres,in_image]
  rw [costIn,costIn,eq,card_image_of_injective _ u.injective]

variable [Fintype A]

lemma cost_rule (l r : E → A) (Z : Finset E) : CutRule (costIn l r Z) := by
  rw [funext (cost_eq l r Z)]
  exact cut_rule _ _

lemma cross_in {B : Type} (l r : E → A) (Z : Finset E) (p : A → B) :
    ∑ i ∈ univ.image p, costIn l r Z (cell p i) = 2 * (Z ∩ cross l r p).card := by
  let L := fun i : Z => l i.val
  let R := fun i : Z => r i.val
  have eq : (cross L R p).card = (Z ∩ cross l r p).card := by
    have est : (cross L R p).card = ∑ i : Z, if p (l i.val) ≠ p (r i.val) then 1 else 0 := by
      rw [sum_boole,Nat.cast_id]
      rfl
    rw [est,← sum_subtype Z (fun i => Iff.rfl)
      (fun i => if p (l i) ≠ p (r i) then 1 else 0),sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [cost_eq]
  rw [←eq]
  exact total_cross L R p

end
end Gillibert.Confluence
end

section
/-! The three remaining colors have edge connectivity three inside each component. -/
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A] {l r : E → A} {M : Finset E}

omit [Fintype A] in
lemma District.small_tri (h : District l r M) (S : Finset A) (a : S.Nonempty)
    (b : S.card ≤ 2) : 3 ≤ costIn l r Mᶜ S := by
  have v := volume h.ne Mᶜ S
  simp only [h.tri,sum_const,smul_eq_mul] at v
  have t := within_thin _ _ h.reg S
  have z := card_le_card (show Mᶜ ∩ inside l r S ⊆ inside l r S from inter_subset_right)
  have := card_pos.mpr a
  unfold costIn
  interval_cases S.card <;> omega

lemma District.three (h : District l r M) {T : Finset A} (p : 0 < costIn l r Mᶜ T) :
    3 ≤ costIn l r Mᶜ T := by
  obtain ⟨S,m⟩ := frag_exists p
  apply le_trans _ (m.min _ p)
  obtain ⟨i,hi⟩ := card_pos.mp m.pos
  obtain ⟨hc,he⟩ := mem_inter.mp hi
  have edge := (mem_boundary l r).mp he
  have pos : S.Nonempty := by
    by_cases q : l i ∈ S
    · exact ⟨_,q⟩
    exact ⟨_,by_contra (fun bad => edge (iff_of_false q bad))⟩
  by_cases sm : S.card ≤ 2
  · exact h.small_tri S pos sm
  let pt := fun j => if l j ∈ S then l j else r j
  have cover : S ⊆ (Mᶜ ∩ boundary l r S).image pt := by
    intro x hx
    obtain ⟨g,u,hu,q,hit⟩ := h.move i x
    have tr : ∀ j, u j ∈ Mᶜ ↔ j ∈ Mᶜ := by simp [q]
    have eq := cost_move hu tr S
    have vol := card_image_of_injective S g.injective
    have dis : S = S.image g ∨ Disjoint S (S.image g) := by
      have n : Fragment (costIn l r Mᶜ) (S.image g) := by
        refine ⟨eq.symm ▸ m.pos,fun Y hp => eq.le.trans (m.min _ hp),?_⟩
        intro Y hp le
        exact vol.le.trans (m.small _ hp (le.trans eq.le))
      exact or_iff_not_imp_left.mpr (m.disjoint (cost_rule _ _ _) n vol)
    have no : ¬ (l (u i) ∈ S ∧ r (u i) ∈ S) := by
      rintro ⟨a,b⟩
      obtain ⟨a,b⟩ := hu.both a b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
        (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    unfold Clique.Touch at hit
    refine mem_image.mpr ⟨u i,mem_inter.mpr ⟨(tr _).mpr hc,(mem_boundary l r).mpr ?_⟩,?_⟩
    · grind only
    · unfold pt
      split_ifs <;> grind only
  have enough := (card_le_card cover).trans card_image_le
  exact le_trans (by omega : 3 ≤ S.card) enough



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

def part (l r : E → A) (Z : Finset E) (x : A) :=
  Z.filter (fun i => paint l r Z (l i) = paint l r Z x)

@[simp] lemma mem_part {i : E} {x : A} :
    i ∈ part l r Z x ↔ i ∈ Z ∧ paint l r Z (l i) = paint l r Z x := mem_filter

lemma cost_part (p : A → B) {x y : A}
    (eq : paint l r Z x = paint l r Z y) (ne : p x ≠ p y) :
    0 < costIn l r (part l r Z x) (cell p (p x)) := by
  by_contra hn
  let f : A → Clique.Bit := fun z => if paint l r Z z = paint l r Z x ∧ p z = p x then 1 else 0
  have hf : f ∈ flat l r Z := by
    intro i hi
    have e := same_paint l r Z i hi
    by_cases h : paint l r Z (l i) = paint l r Z x
    · have he : l i ∈ cell p (p x) ↔ r i ∈ cell p (p x) :=
        by_contra fun hh => hn (card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_part.mpr ⟨hi,h⟩,
          (mem_boundary _ _).mpr hh⟩⟩)
      simp only [mem_cell] at he
      simp only [f,e,he]
    simp [f,←e,h]
  have same : f x = f y := congrFun eq ⟨f,hf⟩
  simp [f,ne.symm] at same

lemma cost_part_eq (x : A) (S : Finset A) :
    costIn l r (part l r Z x) S = costIn l r Z (S ∩ cell (paint l r Z) (paint l r Z x)) := by
  unfold costIn
  congr 1
  ext i
  by_cases h : i ∈ Z
  · have := same_paint l r Z i h
    simp only [mem_inter,mem_boundary,mem_part,mem_cell,h,true_and,this]
    tauto
  simp [h]

lemma District.part_cut (h : District l r M) (p : A → B) {x y v : A}
    (hx : paint l r Mᶜ x = paint l r Mᶜ v) (hy : paint l r Mᶜ y = paint l r Mᶜ v)
    (ne : p x ≠ p y) :
    3 ≤ costIn l r (part l r Mᶜ v) (cell p (p x)) := by
  have t := cost_part p (hx.trans hy.symm) ne
  rw [cost_part_eq,hx] at t
  rw [cost_part_eq]
  exact h.three t

lemma District.cut_if (h : District l r M) (s : Finset A) (hs : Proper s)
    (le : costIn l r Mᶜ s < 3) : 6 ≤ (boundary l r s).card := by
  apply h.six
  · by_contra! hsmall
    exact (h.small_tri s hs.1 (by omega)).not_gt le
  by_contra! hsmall
  have t := h.small_tri _ hs.2 (by omega)
  rw [(cost_rule l r Mᶜ).sym] at t
  omega

lemma District.cut_m (h : District l r M) (s : Finset A) (hs : Proper s) :
    6 ≤ (boundary l r s).card + 2 * costIn l r M s := by
  have bd := (border_super l r h.reg).1 _ hs
  by_cases n : 0 < costIn l r M s
  · omega
  have large (S : Finset A) (p : S.Nonempty) (o : ¬0 < costIn l r M S) : 2 ≤ S.card := by
    obtain ⟨x,hx⟩ := p
    obtain ⟨i,hi,hit⟩ := h.hit.one x
    have t : l i ∈ S ↔ r i ∈ S :=
      by_contra fun hn => o (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,(mem_boundary _ _).mpr hn⟩⟩)
    apply one_lt_card.mpr
    exact ⟨_,by grind only,_,by grind only,h.ne i⟩
  have z : ¬0 < costIn l r M sᶜ := by rwa [(cost_rule l r M).sym]
  have := h.six (large _ hs.1 n) (large _ hs.2 z)
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

structure Permit (l r : E → A) (M F : Finset E) : Prop where
  head : (F ∩ M).card ≤ 4
  tail : (F ∩ Mᶜ).card ≤ 4
  keep : ConnectedOn l r (Mᶜ \ F) ∨ ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2

lemma Permit.limit (g : Permit l r M F) : F.card ≤ 8 := by
  have a := g.head
  have b := g.tail
  have := card_inter_add_card_sdiff F M
  rw [sdiff_eq_inter_compl] at this
  omega

lemma Residual.same (h : District l r M) (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    (p : A → B) (silent : ∀ i ∈ Mᶜ \ F, p (l i) = p (r i)) {x y : A}
    (eq : paint l r Mᶜ x = paint l r Mᶜ y) : p x = p y := by
  by_contra hn
  have a := h.part_cut p rfl eq.symm hn
  have le : part l r Mᶜ x ∩ boundary l r (cell p (p x)) ⊆ part l r Mᶜ x ∩ F := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_inter.mp hi
    refine mem_inter.mpr ⟨hl,by_contra fun ht => (mem_boundary _ _).mp hr ?_⟩
    simp [silent i (mem_sdiff.mpr ⟨(mem_part.mp hl).1,ht⟩)]
  exact absurd (a.trans ((card_le_card le).trans (few x))) (by decide)

lemma Permit.con (g : Permit l r M F) (h : District l r M) : ConnectedOn l r Fᶜ := by
  rcases g.keep with q|q
  · intro f hf
    exact q f (fun i hi => hf i (mem_compl.mpr (mem_sdiff.mp hi).2))
  intro f hf x y
  by_contra hn
  let S := cell f (f x)
  have ps : Proper S :=
    ⟨⟨x,mem_cell.mpr rfl⟩,⟨y,mem_compl.mpr fun h => hn (mem_cell.mp h).symm⟩⟩
  have d (i : E) (hi : i ∈ boundary l r S) : i ∉ Mᶜ := by
    intro ha
    have eq := Residual.same h q f (fun j hj => hf j
      (mem_compl.mpr (mem_sdiff.mp hj).2)) (same_paint l r Mᶜ i ha)
    exact (mem_boundary _ _).mp hi (by simp [S,eq])
  have z : Mᶜ ∩ boundary l r S = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      d i (mem_inter.mp hi).2 (mem_inter.mp hi).1
  have a := h.cut_if S ps (by simp [costIn,z])
  apply absurd (a.trans ((card_le_card (show boundary l r S ⊆ F ∩ M from ?_)).trans g.head))
    (by decide)
  intro i hi
  refine mem_inter.mpr ⟨by_contra fun e => (mem_boundary _ _).mp hi ?_,?_⟩
  · simp [S,hf i (mem_compl.mpr e)]
  simpa using d i hi

lemma class_le_class (p : A → B) (q : A → C)
    (k : ∀ {x y}, q x = q y → p x = p y) : classes p ≤ classes q := by
  let I := univ.image p
  have rep (i : I) : ∃ x, p x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  choose a ha using rep
  let J := univ.image q
  let m : I → J := fun i => ⟨q (a i),mem_image_of_mem _ (mem_univ _)⟩
  have inj : Function.Injective m := by
    intro i j e
    apply Subtype.ext
    rw [←ha i,←ha j]
    exact k (congrArg Subtype.val e)
  have := Fintype.card_le_of_injective m inj
  rw [Fintype.card_coe,Fintype.card_coe] at this
  exact this

lemma dim_bound (p : A → B) (s : ∀ i ∈ Z, p (l i) = p (r i)) :
    classes p ≤ dim (flat l r Z) := by
  rw [flat_dim]
  have k {x y : A} (e : paint l r Z x = paint l r Z y) : p x = p y := by
    let f : A → Clique.Bit := fun z => if p z = p x then 1 else 0
    have ff : f ∈ flat l r Z := by
      intro i hi
      simp only [f,s i hi]
    have same : f x = f y := congrFun e ⟨f,ff⟩
    by_contra hn
    simp [f,Ne.symm hn] at same
  exact class_le_class p (paint l r Z) k

lemma dim_drop (l r : E → A) (Z T : Finset E) :
    dim (flat l r (Z \ T)) ≤ dim (flat l r Z) + (Z ∩ T).card := by
  have h := (graphic l r).lip (Z \ T) (Z ∩ T)
  rw [sdiff_union_inter] at h
  have := gRank_sum l r Z
  have := gRank_sum l r (Z \ T)
  omega

lemma class_drop (p : A → B) (Z T : Finset E) (s : cross l r p ∩ Z ⊆ T) :
    classes p ≤ dim (flat l r Z) + (Z ∩ T).card := by
  apply le_trans _ (dim_drop l r _ _)
  apply dim_bound
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact by_contra fun bad => b (s (mem_inter.mpr ⟨(mem_cross _ _).mpr bad,a⟩))

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

lemma separate_star (g : Permit l r M F) (h : District l r M)
    (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    (v : A) (p : A → B) (ok : ∀ i ∈ Fᶜ \ atSite l r Mᶜ v, p (l i) = p (r i)) :
    classes p ≤ 3 := by
  let Z := part l r Mᶜ v
  let T := atSite l r Mᶜ v
  have within : T ⊆ Z := by
    intro i hi
    obtain ⟨e,hl⟩ := mem_atSite.mp hi
    have := same_paint l r Mᶜ i e
    exact mem_part.mpr ⟨e,by grind only⟩
  have touch (b : B) (hb : b ∈ univ.image p) :
      ∃ x, p x = b ∧ paint l r Mᶜ x = paint l r Mᶜ v := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    by_contra! no
    let f : A → Clique.Bit := fun z => if p z = p x then 1 else 0
    have eq : f x = f v := by
      apply g.con h f _ x v
      intro i hi
      by_cases it : i ∈ T
      · obtain ⟨e,d⟩ := mem_part.mp (within it)
        have a : p (l i) ≠ p x := fun t => no _ t d
        have b : p (r i) ≠ p x := fun t => no _ t ((same_paint l r Mᶜ i e).symm.trans d)
        simp [f,a,b]
      · simp only [f,ok i (mem_sdiff.mpr ⟨hi,it⟩)]
    simp [f,show p v ≠ p x from fun a => no _ a rfl] at eq
  by_contra! low
  have step (b : B) (hb : b ∈ univ.image p) : 3 ≤ costIn l r Z (cell p b) := by
    obtain ⟨x,e,ex⟩ := touch b hb
    obtain ⟨c,hc,ne⟩ : ∃ c ∈ univ.image p, c ≠ b := by
      by_contra! bad
      have u : univ.image p ⊆ {b} := fun i hi => mem_singleton.mpr (bad i hi)
      have := card_le_card u
      rw [card_singleton] at this
      unfold classes at low
      omega
    obtain ⟨y,d,ey⟩ := touch c hc
    rw [←e]
    exact h.part_cut p ex ey (by grind only)
  have bd := sum_le_sum (s:=univ.image p) (f:=fun _ => 3) step
  rw [cross_in,sum_const,smul_eq_mul] at bd
  have add : Z ∩ cross l r p ⊆ (Z ∩ F) ∪ T := by
    intro i hi
    obtain ⟨e,a⟩ := mem_inter.mp hi
    by_cases q : i ∈ T
    · exact mem_union_right _ q
    refine mem_union_left _ (mem_inter.mpr ⟨e,by_contra fun t => (mem_cross _ _).mp a ?_⟩)
    exact ok _ (mem_sdiff.mpr ⟨mem_compl.mpr t,q⟩)
  have le := (card_le_card add).trans (card_union_le _ _)
  have d : (Z ∩ F).card ≤ 2 := few _
  have a : T.card = 3 := h.tri _
  unfold classes at low
  omega

lemma star_bound (g : Permit l r M F) (h : District l r M)
    (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    (v : A) (p : A → B) (U : Finset E)
    (u : cross l r p \ F ⊆ U) (t : sites l r v ⊆ U) : classes p ≤ U.card := by
  let T := atSite l r Mᶜ v
  have ts : T ⊆ U := inter_subset_right.trans t
  have a : T.card = 3 := h.tri v
  have d : dim (flat l r (Fᶜ \ T)) ≤ 3 := by
    rw [flat_dim]
    exact separate_star g h few v _ (same_paint l r _)
  have incl : cross l r p ∩ (Fᶜ \ T) ⊆ U \ T := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_inter.mp hi
    obtain ⟨f,n⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨u (mem_sdiff.mpr ⟨hl,mem_compl.mp f⟩),n⟩
  have b := class_drop p _ _ incl
  have c := card_le_card (show (Fᶜ \ T) ∩ (U \ T) ⊆ U \ T from inter_subset_right)
  have e := card_sdiff_add_card_eq_card ts
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

lemma District.qbound (h : District l r M) (q : A → C) (hq : 2 ≤ classes q) :
    3 * classes q ≤ (cross l r q).card + 2 * (M ∩ cross l r q).card := by
  have b := sum_le_sum (s:=univ.image q) (f:=fun _ => 6)
    (fun i hi => h.cut_m (cell q i) (fiber_proper hq hi))
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,cross_in] at b
  have a : ∑ i ∈ univ.image q, (boundary l r (cell q i)).card = 2 * (cross l r q).card :=
    total_cross l r q
  rw [a] at b
  unfold classes
  omega

lemma District.pbound (h : District l r M) (con : ConnectedOn l r Mᶜ)
    (p : A → B) (hp : 2 ≤ classes p) :
    3 * classes p ≤ 2 * (Mᶜ ∩ cross l r p).card := by
  have step (i : B) (hi : i ∈ univ.image p) : 3 ≤ costIn l r Mᶜ (cell p i) := by
    apply h.three
    obtain ⟨x,hx⟩ := (fiber_proper hp hi).1
    obtain ⟨y,hy⟩ := (fiber_proper hp hi).2
    have e : p x = i := mem_cell.mp hx
    by_contra ht
    have te := from_conn con (fun z => p z = i) (fun j hj => propext (by
      have k : l j ∈ cell p i ↔ r j ∈ cell p i := by_contra fun hn =>
        ht (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,(mem_boundary _ _).mpr hn⟩⟩)
      simpa using k)) x y
    exact (mem_compl.mp hy) (mem_cell.mpr (te ▸ e))
  have b := sum_le_sum (s:=univ.image p) (f:=fun _ => 3) step
  rw [sum_const,smul_eq_mul,cross_in] at b
  unfold classes
  omega

lemma Permit.both (g : Permit l r M F) (h : District l r M)
    (con : ConnectedOn l r Mᶜ)
    (p : A → B) (q : A → C) (hp : 2 ≤ classes p) (hq : 2 ≤ classes q) :
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2 := by
  let U := (cross l r p \ F) ∪ cross l r q
  have a := h.pbound con p hp
  have b := h.qbound q hq
  have le : Mᶜ ∩ cross l r p ⊆ (U \ M) ∪ (F ∩ Mᶜ) := by
    intro i hi
    simp only [U,mem_union,mem_inter,mem_sdiff,mem_compl] at *
    tauto
  have z := (card_le_card le).trans (card_union_le _ _)
  have f := g.tail
  have x : (cross l r q).card ≤ U.card := card_le_card subset_union_right
  have y : (M ∩ cross l r q).card ≤ (U ∩ M).card := card_le_card (by
    intro i hi
    exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hi).2,(mem_inter.mp hi).1⟩)
  have w := card_sdiff_add_card_inter U M
  change _ ≤ U.card + 2
  omega

lemma Permit.small [Nonempty A] (g : Permit l r M F) (h : District l r M)
    (p : A → B) (q : A → C) (few : classes p ≤ 1 ∨ classes q ≤ 1) :
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2 := by
  let U := (cross l r p \ F) ∪ cross l r q
  have b := class_drop p Fᶜ U (l:=l) (r:=r) (by
    intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,mem_compl.mp (mem_inter.mp hi).2⟩))
  have a := class_drop q univ U (l:=l) (r:=r) (by
    intro i hi
    exact mem_union_right _ (mem_inter.mp hi).1)
  rw [one_flat (g.con h)] at b
  rw [one_flat h.reg.con,univ_inter] at a
  have z : (Fᶜ ∩ U).card ≤ U.card := card_le_card inter_subset_right
  change _ ≤ U.card + 2
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

def bulk (p : A → B) := (univ.image p).filter (fun i => 2 ≤ (cell p i).card)

def Plain (p : A → B) := ∀ i ∈ univ.image p, 2 ≤ (cell p i)ᶜ.card

lemma bulk_mem {p : A → B} {i : B} :
    i ∈ bulk p ↔ i ∈ univ.image p ∧ 2 ≤ (cell p i).card := mem_filter

lemma small_class {p : A → B} {i : B} (hi : i ∈ univ.image p) (e : i ∉ bulk p) :
    (cell p i).card = 1 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  have t := card_pos.mpr (show (cell p (p x)).Nonempty from ⟨_,mem_cell.mpr rfl⟩)
  have := mt (fun a => bulk_mem.mpr ⟨mem_image_of_mem p (mem_univ x),a⟩) e
  omega

lemma irregular {p : A → B} (hp : 2 ≤ classes p) (bad : ¬ Plain p) :
    classes p = 2 ∧ ∃ x, cell p (p x) = {x} := by
  unfold Plain at bad
  push Not at bad
  obtain ⟨i,hi,z⟩ := bad
  have pos := card_pos.mpr (show (cell p i)ᶜ.Nonempty from (fiber_proper hp hi).2)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (cell p i)ᶜ.card = 1 by omega)
  have same (y : A) (hy : y ≠ x) : p y = i := by
    have := mt (mem_singleton (a:=x) (b:=y)).mp hy
    rw [←hx] at this
    simpa using this
  have pair : univ.image p ⊆ {p x,i} := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_cases q : y = x
    · simp [q]
    simp [same _ q]
  have n : p x ≠ i := by
    intro a
    have : x ∈ (cell p i)ᶜ := by simp [hx]
    exact mem_compl.mp this (mem_cell.mpr a)
  have u := card_le_card pair
  rw [card_pair n] at u
  refine ⟨le_antisymm u hp, x,?_⟩
  ext y
  simp only [mem_singleton,mem_cell]
  by_cases q : y = x
  · simp [q]
  simp [same _ q,q,n.symm]

lemma plain_many {p : A → B} (hp : 3 ≤ classes p) : Plain p := by
  by_contra hn
  have := (irregular (by omega : 2 ≤ classes p) hn).1
  omega

lemma bulk_size (p : A → B) :
    Fintype.card A + (bulk p).card = classes p + ∑ i ∈ bulk p, (cell p i).card := by
  have sub : bulk p ⊆ univ.image p := filter_subset _ _
  have s := sum_sdiff sub (f:=fun i => (cell p i).card)
  rw [cells_card] at s
  have u : ∑ i ∈ univ.image p \ bulk p, (cell p i).card =
      (univ.image p \ bulk p).card := by
    rw [sum_congr rfl (g:=fun _ => 1) (fun i hi =>
      small_class (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2),sum_const,smul_eq_mul,mul_one]
  rw [u] at s
  have := card_sdiff_add_card_eq_card sub
  unfold classes
  omega

lemma bulk_empty {p : A → B} (h : (bulk p).card = 0) : classes p = Fintype.card A := by
  simpa [card_eq_zero.mp h] using (bulk_size p).symm

lemma bulk_unique {p : A → B} {b : B} (h : bulk p = {b}) :
    Fintype.card A + 1 = classes p + (cell p b).card := by
  simpa [h] using bulk_size p

lemma distinct_in {p : A → B} {x y : A} (xy : x ≠ y) (e : p x = p y) :
    p x ∈ bulk p :=
  bulk_mem.mpr ⟨mem_image_of_mem _ (mem_univ _),
    one_lt_card.mpr ⟨x,mem_cell.mpr rfl,y,mem_cell.mpr e.symm,xy⟩⟩

lemma uniq_cross (ne : ∀ i, l i ≠ r i) {p : A → B} {b : B} (h : bulk p = {b}) :
    (cross l r p)ᶜ = inside l r (cell p b) := by
  ext i
  simp only [mem_compl,mem_cross,not_not,inside,mem_filter,mem_univ,true_and,mem_cell]
  constructor
  · intro e
    have u := distinct_in (ne i) e
    rw [h,mem_singleton] at u
    exact ⟨u,e.symm.trans u⟩
  exact fun a => a.1.trans a.2.symm

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

lemma District.bulk_bound (h : District l r M) (p : A → B) (hp : 2 ≤ classes p) (e : Plain p) :
    2 * classes p + (bulk p).card ≤ (cross l r p).card := by
  have one (i : B) (hi : i ∈ univ.image p) :
      4 + (if 2 ≤ (cell p i).card then 2 else 0) ≤ (boundary l r (cell p i)).card := by
    split_ifs with a
    · exact h.six a (e i hi)
    exact (border_super l r h.reg).1 _ (fiber_proper hp hi)
  have s := sum_le_sum (s:=univ.image p) one
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  change _ + (bulk p).card * 2 ≤ ∑ i ∈ univ.image p, (boundary l r (cell p i)).card at s
  have w : ∑ i ∈ univ.image p, (boundary l r (cell p i)).card = 2 * (cross l r p).card :=
    total_cross l r p
  rw [w] at s
  unfold classes
  omega

lemma District.bulk_six (h : District l r M) {p : A → B} {b : B}
    (h₁ : bulk p = {b}) (e : (cross l r p).card = 2 * classes p + 1) :
    (boundary l r (cell p b)).card = 6 := by
  have s := bulk_unique h₁
  have w := rim_volume _ _ h.reg (cell p b)
  rw [←uniq_cross h.ne h₁,cuts] at w
  have t := double_total _ _ h.ne h.reg.deg
  have c := card_add_card_compl (cross l r p)
  omega

lemma District.mbound (h : District l r M) (p : A → B) :
    2 * (M \ cross l r p).card + classes p ≤ Fintype.card A + (bulk p).card := by
  have step (i : B) (hi : i ∈ univ.image p) :
      1 ≤ costIn l r M (cell p i) + if 2 ≤ (cell p i).card then 1 else 0 := by
    split_ifs with a
    · omega
    obtain ⟨x,hx⟩ := card_eq_one.mp (small_class hi (fun e => a (bulk_mem.mp e).2))
    unfold costIn
    rw [hx,single_site l r h.ne]
    exact (h.hit _).ge
  have s := sum_le_sum (s:=univ.image p) (f:=fun _ => 1) step
  rw [sum_add_distrib,cross_in,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  change (univ.image p).card * 1 ≤ _ + (bulk p).card * 1 at s
  have t := h.hit.size h.ne
  have c := card_sdiff_add_card_inter M (cross l r p)
  unfold classes
  omega

lemma Permit.discrete (g : Permit l r M F) (h : District l r M)
    (p : A → B) (q : A → C) (hq : 2 ≤ classes q) (e : Plain q) (d : (bulk p).card = 0) :
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2 := by
  let U := (cross l r p \ F) ∪ cross l r q
  have all : Uᶜ ⊆ (M \ cross l r q) ∪ (F ∩ Mᶜ) := by
    intro i hi
    have cp : i ∈ cross l r p := (mem_cross _ _).mpr (fun eq =>
      notMem_empty _ (card_eq_zero.mp d ▸ (distinct_in (h.ne i) eq)))
    simp only [U,mem_compl,mem_union,mem_inter,mem_sdiff] at hi ⊢
    tauto
  have z := (card_le_card all).trans (card_union_le _ _)
  have f := g.tail
  have v := h.mbound q
  have a := h.bulk_bound q hq e
  have c : (cross l r q).card ≤ U.card := card_le_card subset_union_right
  have t := double_total _ _ h.ne h.reg.deg
  have w := card_add_card_compl U
  have k := bulk_empty d
  change _ ≤ U.card + 2
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

structure Nest (l r : E → A) (F : Finset E) (S T : Finset A) : Prop where
  big : 2 ≤ S.card
  width : T.card = S.card + 4
  size : F.card = 8
  exit : (boundary l r S).card = 6
  more : inside l r S ∪ F = inside l r T
  sep : Disjoint (inside l r S) F

lemma Permit.nest (g : Permit l r M F) (h : District l r M)
    (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    (p : A → B) (q : A → C) (hp : 2 ≤ classes p) (hq : 2 ≤ classes q)
    (bad : ¬ classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2) :
    ∃ S T, Nest l r F S T := by
  let U := (cross l r p \ F) ∪ cross l r q
  change ¬ classes p + classes q ≤ U.card + 2 at bad
  have u : cross l r p \ F ⊆ U := subset_union_left
  have v : cross l r q ⊆ U := subset_union_right
  have eq : Plain q := by
    by_contra hn
    obtain ⟨eq,x,ex⟩ := irregular hq hn
    have le : sites l r x ⊆ U := by
      apply Subset.trans _ v
      rw [←single_site l r h.ne,←ex]
      intro i hi
      apply (mem_cross _ _).mpr
      exact fun he => (mem_boundary _ _).mp hi (by simp [he])
    have := star_bound g h few x p U u le
    omega
  have a := h.bulk_bound q hq eq
  have b := card_le_card v
  have ep : Plain p := plain_many (by omega)
  have c := h.bulk_bound p hp ep
  have d := card_le_card u
  have j := card_sdiff_add_card_inter (cross l r p) F
  have k := card_le_card (show cross l r p ∩ F ⊆ F from inter_subset_right)
  have e := g.limit
  have x : (bulk q).card ≠ 0 := by
    intro hn
    have := bulk_empty hn
    have := classes_le p
    omega
  have y : (bulk p).card ≠ 0 := fun hn => bad (g.discrete h p q hq eq hn)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (bulk p).card = 1 by omega)
  obtain ⟨j',hj⟩ := card_eq_one.mp (show (bulk q).card = 1 by omega)
  have l₁ : F ⊆ cross l r p := by
    have a : cross l r p ∩ F = F := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [←a]
    exact inter_subset_left
  have l₂ := eq_of_subset_of_card_le u (by omega)
  have l₃ := eq_of_subset_of_card_le v (by omega)
  have a₁ := bulk_unique hi
  have a₂ := bulk_unique hj
  refine ⟨cell p i,cell q j',⟨(bulk_mem.mp (by simp [hi])).2,by omega,by omega,
    h.bulk_six hi (by omega),?_,?_⟩⟩
  · rw [←uniq_cross h.ne hi,←uniq_cross h.ne hj,l₃,←l₂]
    ext
    simp only [mem_union,mem_compl,mem_sdiff]; tauto
  rw [←uniq_cross h.ne hi]
  exact disjoint_left.mpr fun _ l' f => (mem_compl.mp l') (l₁ f)

variable {S T : Finset A}

lemma Nest.sub (n : Nest l r F S T) (h : District l r M) : S ⊆ T := by
  intro x hx
  by_contra hn
  have eq : inside l r (S.erase x) = inside l r S := by
    ext i
    constructor
    · simp [inside]; grind only
    intro hi
    have ht : i ∈ inside l r T := by rw [←n.more]; exact mem_union_left _ hi
    simp only [inside,mem_filter,mem_univ,true_and,mem_erase] at hi ht ⊢
    grind only
  have v := rim_volume _ _ h.reg S
  have u := rim_volume _ _ h.reg (S.erase x)
  rw [eq,card_erase_of_mem hx,cuts] at u
  have a := n.big
  have p := card_erase_of_mem hx
  have b := (border_super l r h.reg).1 (S.erase x)
    ⟨card_pos.mp (by omega),⟨x,by simp⟩⟩
  rw [cuts,n.exit] at v
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

variable {S T : Finset A}

lemma Nest.head (n : Nest l r F S T) (g : Permit l r M F) :
    (F ∩ M).card = 4 ∧ (F ∩ Mᶜ).card = 4 := by
  have a := n.size
  have b := g.head
  have c := g.tail
  have := card_inter_add_card_sdiff F M
  rw [sdiff_eq_inter_compl] at this
  omega

lemma Nest.block (n : Nest l r F S T) (g : Permit l r M F) (h : District l r M) :
    F ∩ M ⊆ boundary l r S := by
  let W := T \ S
  let A₀ := F ∩ M
  have size : W.card = 4 := by
    have := n.width
    have b := card_sdiff_add_card_eq_card (n.sub h)
    unfold W
    omega
  have a : A₀.card = 4 := (n.head g).1
  have b : A₀ ⊆ (A₀ ∩ boundary l r W) ∪ (A₀ ∩ inside l r W) := by
    intro i hi
    have m := (mem_inter.mp hi).1
    have s := disjoint_right.mp n.sep m
    have t : i ∈ inside l r T := by rw [←n.more]; exact mem_union_right _ m
    simp only [W,mem_union,mem_inter,mem_sdiff,inside,mem_filter,mem_boundary,mem_univ,true_and,
      hi] at s t ⊢
    tauto
  have u := (card_le_card b).trans (card_union_le _ _)
  have v := volume h.ne A₀ W
  have le : ∑ x ∈ W, (atSite l r A₀ x).card ≤ 4 := by
    have cost (x : A) (_ : x ∈ W) : (atSite l r A₀ x).card ≤ 1 :=
      le_trans (card_le_card (show atSite l r A₀ x ⊆ atSite l r M x from fun i hi =>
        mem_atSite.mpr ⟨(mem_inter.mp (mem_atSite.mp hi).1).2,(mem_atSite.mp hi).2⟩)) (h.hit _).le
    simpa [size] using sum_le_sum (s:=W) cost
  have empty : A₀ ∩ inside l r W = ∅ := card_eq_zero.mp (by omega)
  intro i hi
  have m := (mem_inter.mp hi).1
  have s := disjoint_right.mp n.sep m
  have t : i ∈ inside l r T := by rw [←n.more]; exact mem_union_right _ m
  have k : i ∉ A₀ ∩ inside l r W := by rw [empty]; simp
  change i ∈ A₀ at hi
  simp only [W,mem_inter,mem_sdiff,inside,mem_filter,mem_boundary,mem_univ,true_and,hi] at s t k ⊢
  tauto

lemma Nest.tails (n : Nest l r F S T) (g : Permit l r M F) (h : District l r M) :
    F ∩ Mᶜ ⊆ inside l r (T \ S) := by
  have t := n.block g h
  have v := card_inter_add_card_sdiff (boundary l r S) M
  rw [sdiff_eq_inter_compl,inter_comm _ Mᶜ] at v
  have a := (n.head g).1
  have b := n.exit
  have c := card_le_card (show F ∩ M ⊆ boundary l r S ∩ M from
    subset_inter t inter_subset_right)
  intro i hi
  obtain ⟨f,m⟩ := mem_inter.mp hi
  have he : l i ∈ S ↔ r i ∈ S := by
    by_contra hn
    have := h.three (show 0 < costIn l r Mᶜ S from
      card_pos.mpr ⟨i,mem_inter.mpr ⟨m,(mem_boundary _ _).mpr hn⟩⟩)
    unfold costIn at this
    omega
  have s := disjoint_right.mp n.sep f
  have k : i ∈ inside l r T := by rw [←n.more]; exact mem_union_right _ f
  simp only [inside,mem_filter,mem_univ,true_and,mem_sdiff] at s k ⊢
  tauto

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

lemma Permit.ban (g : Permit l r M F) (h : District l r M)
    (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    {S T : Finset A} (n : Nest l r F S T) : False := by
  let W := T \ S
  have size : W.card = 4 := by
    have := n.width
    have b := card_sdiff_add_card_eq_card (n.sub h)
    unfold W
    omega
  have a := (n.head g).2
  have b := n.tails g h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F ∩ Mᶜ).card by omega)
  let Z := cell (paint l r Mᶜ) (paint l r Mᶜ (l i))
  have t : 2 ≤ (W ∩ Z).card := by
    have e : l i ∈ W ∧ r i ∈ W := (mem_filter.mp (b hi)).2
    exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨e.1,mem_cell.mpr rfl⟩,_,
      mem_inter.mpr ⟨e.2,mem_cell.mpr (same_paint l r Mᶜ i (mem_inter.mp hi).2).symm⟩,
      h.ne i⟩
  have u := card_sdiff_add_card_inter W Z
  have sm : (inside l r (W \ Z)).card ≤ 1 := by
    have q := within_thin _ _ h.reg (W \ Z)
    have m := Nat.mul_self_le_mul_self (show (W \ Z).card ≤ 2 by omega)
    omega
  have le : F ∩ Mᶜ ⊆ (part l r Mᶜ (l i) ∩ F) ∪ inside l r (W \ Z) := by
    intro j hj
    obtain ⟨e,f⟩ := mem_inter.mp hj
    have eq := same_paint l r Mᶜ j f
    have w : l j ∈ W ∧ r j ∈ W := (mem_filter.mp (b hj)).2
    by_cases c : paint l r Mᶜ (l j) = paint l r Mᶜ (l i)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_part.mpr ⟨f,c⟩,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr
      ⟨w.1,fun v => c (mem_cell.mp v)⟩,mem_sdiff.mpr ⟨w.2,fun v => c (eq.trans (mem_cell.mp v))⟩⟩)
  have := (card_le_card le).trans (card_union_le _ _)
  have := few (l i)
  omega

theorem Permit.room [Nonempty A] (g : Permit l r M F) (h : District l r M) : Room l r F := by
  intro B C p q
  by_cases low : classes p ≤ 1 ∨ classes q ≤ 1
  · exact g.small h _ _ low
  have hp : 2 ≤ classes p := by omega
  have hq : 2 ≤ classes q := by omega
  rcases g.keep with con|few
  · exact g.both h (fun f hf => con f fun i hi => hf i (mem_sdiff.mp hi).1) p q hp hq
  by_contra hn
  obtain ⟨_,_,n⟩ := g.nest h few p q hp hq hn
  exact g.ban h few n



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

variable {N P : Finset E}

lemma site_remove {d : ℕ} (h : ∀ x, (atSite l r Z x).card = d+1)
    (n : Matching l r N) (sub : N ⊆ Z) (x : A) : (atSite l r (Z \ N) x).card = d := by
  have incl : atSite l r N x ⊆ atSite l r Z x := fun i hi =>
    mem_atSite.mpr ⟨sub (mem_atSite.mp hi).1,(mem_atSite.mp hi).2⟩
  have eq : atSite l r (Z \ N) x = atSite l r Z x \ atSite l r N x := by ext; simp; tauto
  rw [eq,card_sdiff_of_subset incl,h,n x,Nat.add_sub_cancel]

lemma site_cell {d : ℕ} (h : District l r M) (deg : ∀ x, (atSite l r N x).card = d)
    (sub : N ⊆ Z) (v : A) :
    (cell (paint l r Z) (paint l r Z v)).card * d = 2 * (N ∩ part l r Z v).card := by
  let C := cell (paint l r Z) (paint l r Z v)
  have bd : N ∩ boundary l r C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := same_paint l r Z i (sub (mem_inter.mp hi).1)
    exact (mem_boundary _ _).mp (mem_inter.mp hi).2 (by simp [C,this])
  have ins : N ∩ inside l r C = N ∩ part l r Z v := by
    ext i
    by_cases q : i ∈ N
    · simp [C,q,inside,sub q,same_paint l r Z i (sub q)]
    simp [q]
  have z := volume h.ne N C
  simp only [deg,bd,ins,sum_const,smul_eq_mul,card_empty,zero_add] at z
  exact z

lemma District.cell_order {d : ℕ} (h : District l r M)
    (deg : ∀ x, (atSite l r Z x).card = d) (v : A) :
    2*d ≤ (cell (paint l r Z) (paint l r Z v)).card := by
  let C := cell (paint l r Z) (paint l r Z v)
  have ins : Z ∩ part l r Z v ⊆ inside l r C := by
    intro i hi
    obtain ⟨s,t⟩ := mem_inter.mp hi
    have a := (mem_part.mp t).2
    exact mem_filter.mpr ⟨mem_univ _,mem_cell.mpr a,mem_cell.mpr ((same_paint l r Z i s).symm.trans a)⟩
  have z : C.card * d = 2 * (Z ∩ part l r Z v).card := site_cell h deg (Subset.refl _) v
  have a := card_le_card ins
  have b := within_thin _ _ h.reg C
  have pos := card_pos.mpr (show C.Nonempty from ⟨v,mem_cell.mpr rfl⟩)
  apply le_of_mul_le_mul_left _ pos
  change C.card * (2*d) ≤ C.card * C.card
  rw [mul_left_comm]
  omega

lemma District.cells {d : ℕ} (h : District l r M)
    (deg : ∀ x, (atSite l r Z x).card = d) :
    2 * d * dim (flat l r Z) ≤ Fintype.card A := by
  rw [flat_dim]
  exact cells_large _ _ (h.cell_order deg)

variable [Nonempty A]
lemma District.supply (h : District l r M) (n : Matching l r N) : 4 ≤ N.card := by
  have := h.wide
  have := n.size h.ne
  omega

lemma District.one_dual (h : District l r M) (con : ConnectedOn l r Mᶜ)
    (n : Matching l r N) (sub : N ⊆ Mᶜ) : 3 ≤ dualOn (gRank l r) Mᶜ N := by
  have a := h.cells (site_remove (d:=2) h.tri n sub)
  have b := n.size h.ne
  have c := h.wide
  have z := gRank_sum l r Mᶜ
  rw [one_flat con] at z
  have t := gRank_sum l r (Mᶜ \ N)
  have f := dual_count (graphic l r) Mᶜ N
  omega

lemma District.two_dual (h : District l r M) (con : ConnectedOn l r Mᶜ)
    (n : Matching l r N) (p : Matching l r P) (sub : N ⊆ Mᶜ) (s : P ⊆ Mᶜ \ N) :
    4 ≤ dualOn (gRank l r) Mᶜ (N ∪ P) := by
  have a := h.cells (site_remove (d:=1) (site_remove (d:=2) h.tri n sub) p s)
  rw [show (Mᶜ \ N) \ P = Mᶜ \ (N ∪ P) by ext; simp; tauto] at a
  have b := n.size h.ne
  have c := p.size h.ne
  have d := h.wide
  have z := gRank_sum l r Mᶜ
  rw [one_flat con] at z
  have t := gRank_sum l r (Mᶜ \ (N ∪ P))
  have f := dual_count (graphic l r) Mᶜ (N ∪ P)
  have dis : Disjoint N P := disjoint_right.mpr fun _ e => (mem_sdiff.mp (s e)).2
  rw [card_union_of_disjoint dis] at f
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

def indexOf (l r : E → A) (Z : Finset E) (x : A) :=
  @Function.invFun _ _ ⟨x⟩ (paint l r Z) (paint l r Z x)

lemma same_index {x y : A} :
    indexOf l r Z x = indexOf l r Z y ↔ paint l r Z x = paint l r Z y := by
  constructor
  · intro e
    simpa only [indexOf,Function.apply_invFun_apply] using congrArg (paint l r Z) e
  intro e
  unfold indexOf
  rw [e]

def batch (l r : E → A) (Z : Finset E) :=
  pieces (indexOf l r Z ∘ l) (fun _ => quota 2 Finset.card)

lemma batch_rank (l r : E → A) (Z : Finset E) : Rank (batch l r Z) :=
  pieces_rank _ _ fun _ => (counting _).quota _

def cluster (l r : E → A) (Z F : Finset E) (v : A) :=
  F.filter (fun i => paint l r Z (l i) = paint l r Z v)

lemma cluster_eq (l r : E → A) (Z F : Finset E) (v : A) :
    cluster l r Z F v = sectionOf (indexOf l r Z ∘ l) F (indexOf l r Z v) := by
  ext
  simp [cluster,same_index]

lemma batch_free : Free (batch l r Z) F ↔ ∀ x, (cluster l r Z F x).card ≤ 2 := by
  unfold batch
  rw [pieces_free _ _ (fun _ => (counting _).quota _)]
  constructor
  · intro t x
    rw [cluster_eq]
    exact ((quota_free (counting E) _ _).mp (t _)).2
  intro t i
  rw [quota_free (counting _)]
  refine ⟨rfl,?_⟩
  by_cases a : ∃ x, indexOf l r Z x = i
  · obtain ⟨x,rfl⟩ := a
    rw [←cluster_eq]
    exact t x
  have eq : sectionOf (indexOf l r Z ∘ l) F i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => a ⟨l j,(mem_sectionOf.mp hj).2⟩
  simp [eq]

lemma District.batch_big (h : District l r M) (off : ¬ConnectedOn l r Mᶜ)
    {N : Finset E} (n : Matching l r N) (sub : N ⊆ Mᶜ) : 4 ≤ batch l r Mᶜ N := by
  let c := indexOf l r Mᶜ
  let b := fun x => quota 2 Finset.card (sectionOf (c ∘ l) N x)
  have pay (x : A) : b (c x) = 2 := by
    have e : sectionOf (c ∘ l) N (c x) = N ∩ part l r Mᶜ x := by
      ext i
      by_cases a : i ∈ N
      · simp [c,same_index,a,sub a]
      simp [a]
    have s := site_cell (d:=1) h n sub x
    have a := h.cell_order (d:=3) h.tri x
    unfold b quota
    rw [e]
    omega
  have pair : ∃ x y, c x ≠ c y := by
    by_contra! no
    apply off
    intro f hf x y
    exact congrFun (same_index.mp (no x y)) ⟨f,hf⟩
  obtain ⟨x,y,z⟩ := pair
  have t := sum_le_univ_sum_of_nonneg (s:={c x,c y}) (f:=b) (fun _ => Nat.zero_le _)
  rw [sum_pair z,pay,pay] at t
  exact t

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

def policy (l r : E → A) (M : Finset E) :=
  if ConnectedOn l r Mᶜ then dualOn (gRank l r) Mᶜ else batch l r Mᶜ

def issue (l r : E → A) (M : Finset E) := quota 4 (policy l r M)

lemma policy_rank (l r : E → A) (M : Finset E) : Rank (policy l r M) := by
  unfold policy
  split_ifs
  · exact dual_rank (graphic l r) _
  exact batch_rank _ _ _

lemma issue_rank (l r : E → A) (M : Finset E) : Rank (issue l r M) :=
  (policy_rank l r M).quota _

def Feasible (l r : E → A) (M F : Finset E) :=
  (ConnectedOn l r Mᶜ → ConnectedOn l r (Mᶜ \ F)) ∧
  (¬ ConnectedOn l r Mᶜ → ∀ v, (cluster l r Mᶜ F v).card ≤ 2)

lemma issue_free [Nonempty A] :
    Free (issue l r M) F ↔ Feasible l r M F ∧ F.card ≤ 4 := by
  rw [issue,quota_free (policy_rank l r M)]
  apply and_congr_left'
  unfold policy Feasible
  split_ifs with e
  · simp only [dual_free (graphic l r),e,not_true_eq_false,false_implies,and_true,true_implies]
    exact ⟨eq_conn e sdiff_subset,fun t => by unfold gRank; rw [one_flat t,one_flat e]⟩
  simp [batch_free,e]

variable [Nonempty A]

lemma District.issue_one (h : District l r M)
    {N : Finset E} (n : Matching l r N) (sub : N ⊆ Mᶜ) : 3 ≤ issue l r M N := by
  unfold issue quota policy
  refine le_min (by decide) ?_
  split_ifs with e
  · exact h.one_dual e n sub
  exact le_trans (by decide) (h.batch_big e n sub)

lemma District.issue_two (h : District l r M)
    {N P : Finset E} (n : Matching l r N) (p : Matching l r P) (sub : N ⊆ Mᶜ)
    (s : P ⊆ Mᶜ \ N) : 4 ≤ issue l r M (N ∪ P) := by
  unfold issue quota policy
  refine le_min le_rfl ?_
  split_ifs with e
  · exact h.two_dual e n p sub s
  exact (h.batch_big e n sub).trans ((batch_rank l r _).mono subset_union_left)

lemma permit_union {U V : Finset E} (out : Free (issue l r M) U)
    (inp : Free (quota 4 Finset.card) V) (x : U ⊆ Mᶜ) (y : V ⊆ M) :
    Permit l r M (U ∪ V) := by
  obtain ⟨good,u⟩ := issue_free.mp out
  have v := ((quota_free (counting _) _ _).mp inp).2
  have z : Mᶜ \ (U ∪ V) = Mᶜ \ U := by
    ext i
    have := @y i
    simp
    tauto
  refine ⟨le_trans (card_le_card ?_) v,le_trans (card_le_card ?_) u,?_⟩
  · intro i hi
    have := @x i
    simp only [mem_compl,mem_inter,mem_union] at *
    tauto
  · intro i hi
    have := @y i
    simp only [mem_compl,mem_inter,mem_union] at *
    tauto
  rw [z]
  by_cases e : ConnectedOn l r Mᶜ
  · exact Or.inl (good.1 e)
  right
  intro v
  apply le_trans (card_le_card _) (good.2 e v)
  intro i hi
  have := @y i
  simp only [cluster,mem_filter,mem_part,mem_compl,mem_inter,mem_union] at hi ⊢
  tauto

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

structure SparseIn (l r : E → A) (U : Finset E) (d : ℕ) : Prop where
  ne : ∀ i, l i ≠ r i
  thin : ThinOn l r U
  deg : ∀ x, d ≤ (atSite l r U x).card

structure Spare (l r : E → A) (M : Finset E) : Prop where
  core : ∃ U, SparseIn l r U 4
  size : ∀ x, 5 ≤ (sites l r x).card
  con : ConnectedOn l r univ
  hit : Matching l r M
  move : ∀ i x, ∃ g u, Mirror l r g u ∧ (∀ j, u j ∈ M ↔ j ∈ M) ∧ Clique.Touch l r (u i) x

variable {U N : Finset E} {d : ℕ}

lemma SparseIn.drop (h : SparseIn l r U (d+1)) (n : Matching l r N) :
    SparseIn l r (U \ N) d := by
  refine ⟨h.ne,h.thin.part sdiff_subset,?_⟩
  intro x
  have eq : atSite l r (U \ N) x = atSite l r U x \ atSite l r N x := by ext; simp; tauto
  rw [eq]
  have z := card_le_card (show atSite l r U x ∩ atSite l r N x ⊆ atSite l r N x from
    inter_subset_right)
  have := card_sdiff_add_card_inter (atSite l r U x) (atSite l r N x)
  have := h.deg x
  have := n x
  omega

omit [Fintype A] in
lemma thin_of_shores (h : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true))
    (unique : ∀ i ∈ U, ∀ j ∈ U, l i = l j → r i = r j → i = j) : ThinOn l r U := by
  intro s
  obtain ⟨c,cl,cr⟩ := h
  let L := s.filter (fun x => c x = false)
  let R := s.filter (fun x => ¬c x = false)
  have size : L.card + R.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun x => c x = false)
  have ub : (U ∩ inside l r s).card ≤ L.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun i => (l i,r i))
    · intro i hi
      obtain ⟨a,b⟩ := (mem_filter.mp (mem_inter.mp hi).2).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,cl i⟩,mem_filter.mpr ⟨b,by simp [cr]⟩⟩
    · exact fun i hi j hj e => unique _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1
        (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← size]
  nlinarith [sq_nonneg ((L.card:ℤ)-R.card)]

lemma SparseIn.estimate (h : SparseIn l r U d) (s : Finset A) (sub : U ⊆ Z) :
    2 * d * s.card ≤ 2 * costIn l r Z s + s.card * s.card := by
  have v := volume h.ne U s
  have z := sum_le_sum (s:=s) (f:=fun _ => d) (fun x _ => h.deg x)
  rw [sum_const,smul_eq_mul,mul_comm] at z
  have t := h.thin s
  have a : (U ∩ boundary l r s).card ≤ costIn l r Z s :=
    card_le_card (fun i hi => mem_inter.mpr ⟨sub (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
  rw [mul_assoc]
  omega

lemma SparseIn.size (h : SparseIn l r U d) {s : Finset A} (p : s.Nonempty)
    (sub : U ⊆ Z) (eq : ∀ i ∈ Z, l i ∈ s ↔ r i ∈ s) : 2*d ≤ s.card := by
  have em : Z ∩ boundary l r s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (mem_boundary _ _).mp (mem_inter.mp hi).2 (eq i (mem_inter.mp hi).1)
  have b := h.estimate s sub
  rw [costIn,em,card_empty] at b
  exact le_of_mul_le_mul_right (by simpa using b) (card_pos.mpr p)

lemma SparseIn.dims (h : SparseIn l r U d) (sub : U ⊆ Z) :
    2*d*dim (flat l r Z) ≤ Fintype.card A := by
  rw [flat_dim]
  apply cells_large
  intro x
  exact h.size ⟨x,mem_cell.mpr rfl⟩ sub (fun i hi => by simp [same_paint l r Z i hi])

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

lemma lower_cut {d : ℕ} (move : ∀ i x, i ∈ Z →
    ∃ g u, Mirror l r g u ∧ (∀ j, u j ∈ Z ↔ j ∈ Z) ∧ Clique.Touch l r (u i) x)
    (small : ∀ S : Finset A, S.Nonempty → S.card < d → d ≤ costIn l r Z S)
    {T : Finset A} (p : 0 < costIn l r Z T) : d ≤ costIn l r Z T := by
  obtain ⟨S,m⟩ := frag_exists p
  apply le_trans _ (m.min _ p)
  obtain ⟨i,hi⟩ := card_pos.mp m.pos
  obtain ⟨hc,he⟩ := mem_inter.mp hi
  have edge := (mem_boundary l r).mp he
  have pos : S.Nonempty := by
    by_cases q : l i ∈ S
    · exact ⟨_,q⟩
    exact ⟨_,by_contra (fun bad => edge (iff_of_false q bad))⟩
  by_cases sm : S.card < d
  · exact small S pos sm
  let pt := fun j => if l j ∈ S then l j else r j
  have cover : S ⊆ (Z ∩ boundary l r S).image pt := by
    intro x hx
    obtain ⟨g,u,hu,tr,hit⟩ := move i x hc
    have eq := cost_move hu tr S
    have vol := card_image_of_injective S g.injective
    have dis : S = S.image g ∨ Disjoint S (S.image g) := by
      have n : Fragment (costIn l r Z) (S.image g) := by
        refine ⟨eq.symm ▸ m.pos,fun Y hp => eq.le.trans (m.min _ hp),?_⟩
        intro Y hp le
        exact vol.le.trans (m.small _ hp (le.trans eq.le))
      exact or_iff_not_imp_left.mpr (m.disjoint (cost_rule _ _ _) n vol)
    have no : ¬ (l (u i) ∈ S ∧ r (u i) ∈ S) := by
      rintro ⟨a,b⟩
      obtain ⟨a,b⟩ := hu.both a b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
        (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    unfold Clique.Touch at hit
    refine mem_image.mpr ⟨u i,mem_inter.mpr ⟨(tr _).mpr hc,(mem_boundary l r).mpr ?_⟩,?_⟩
    · grind only
    · unfold pt
      split_ifs <;> grind only
  have enough := (card_le_card cover).trans card_image_le
  exact le_trans (by omega : d ≤ S.card) enough

lemma Spare.ne (h : Spare l r M) (i : E) : l i ≠ r i := h.core.choose_spec.ne i

lemma Spare.three (h : Spare l r M) {T : Finset A} (p : 0 < costIn l r Mᶜ T) :
    3 ≤ costIn l r Mᶜ T := by
  apply lower_cut _ _ p
  · intro i x _
    obtain ⟨g,u,t,e,a⟩ := h.move i x
    exact ⟨g,u,t,by simp [e],a⟩
  intro S hs n
  obtain ⟨U,hU⟩ := h.core
  have t := (hU.drop (d:=3) h.hit).estimate S
    (show U \ M ⊆ Mᶜ from fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2)
  have := card_pos.mpr hs
  interval_cases S.card <;> omega

lemma Spare.tough (h : Spare l r M) : Tough l r 5 := by
  intro S hs
  have pos : 0 < costIn l r univ S := by
    obtain ⟨x,hx⟩ := hs.1
    obtain ⟨y,hy⟩ := hs.2
    by_contra ht
    have e := from_conn h.con (fun x => x ∈ S) (fun i hi => propext (by_contra fun hn =>
      ht (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,(mem_boundary _ _).mpr hn⟩⟩))) x y
    exact mem_compl.mp hy (e ▸ hx)
  suffices 5 ≤ costIn l r univ S by simpa [costIn] using this
  apply lower_cut _ _ pos
  · intro i x _
    obtain ⟨g,u,t,_,a⟩ := h.move i x
    exact ⟨g,u,t,by simp,a⟩
  intro T ht n
  obtain ⟨U,hU⟩ := h.core
  have t := hU.estimate T (subset_univ _)
  have a := card_pos.mpr ht
  by_cases k : T.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp k
    simp only [costIn,univ_inter,single_site l r h.ne]
    exact h.size x
  interval_cases T.card <;> omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}
lemma Spare.same (h : Spare l r M) (few : ∀ v, (part l r Mᶜ v ∩ F).card ≤ 2)
    (p : A → B) (silent : ∀ i ∈ Mᶜ \ F, p (l i) = p (r i)) {x y : A}
    (eq : paint l r Mᶜ x = paint l r Mᶜ y) : p x = p y := by
  by_contra hn
  have rc := cost_part p eq hn
  rw [cost_part_eq] at rc
  have a := h.three rc
  rw [←cost_part_eq] at a
  have le : part l r Mᶜ x ∩ boundary l r (cell p (p x)) ⊆ part l r Mᶜ x ∩ F := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_inter.mp hi
    refine mem_inter.mpr ⟨hl,by_contra fun ht => (mem_boundary _ _).mp hr ?_⟩
    simp [silent i (mem_sdiff.mpr ⟨(mem_part.mp hl).1,ht⟩)]
  exact absurd (a.trans ((card_le_card le).trans (few x))) (by decide)

lemma Permit.con_spare (g : Permit l r M F) (h : Spare l r M) : ConnectedOn l r Fᶜ := by
  rcases g.keep with q|q
  · intro f hf
    exact q f (fun i hi => hf i (mem_compl.mpr (mem_sdiff.mp hi).2))
  intro f hf x y
  by_contra hn
  let S := cell f (f x)
  have ps : Proper S :=
    ⟨⟨x,mem_cell.mpr rfl⟩,⟨y,mem_compl.mpr fun h => hn (mem_cell.mp h).symm⟩⟩
  have d (i : E) (hi : i ∈ boundary l r S) : i ∉ Mᶜ := by
    intro ha
    have eq := Spare.same h q f (fun j hj => hf j
      (mem_compl.mpr (mem_sdiff.mp hj).2)) (same_paint l r Mᶜ i ha)
    exact (mem_boundary _ _).mp hi (by simp [S,eq])
  have a := h.tough S ps
  apply absurd (a.trans ((card_le_card (show boundary l r S ⊆ F ∩ M from ?_)).trans g.head))
    (by decide)
  intro i hi
  refine mem_inter.mpr ⟨by_contra fun e => (mem_boundary _ _).mp hi ?_,?_⟩
  · simp [S,hf i (mem_compl.mpr e)]
  simpa using d i hi


lemma Permit.spare_room [Nonempty A] (g : Permit l r M F) (h : Spare l r M) : Room l r F := by
  intro B C p q
  let L := (cross l r p \ F) ∪ cross l r q
  have a := class_drop p Fᶜ L (l:=l) (r:=r) (by
    intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,mem_compl.mp (mem_inter.mp hi).2⟩))
  have b := class_drop q univ L (l:=l) (r:=r) (by
    intro i hi
    exact mem_union_right _ (mem_inter.mp hi).1)
  rw [one_flat (g.con_spare h)] at a
  rw [one_flat h.con,univ_inter] at b
  have le : (Fᶜ ∩ L).card ≤ L.card := card_le_card inter_subset_right
  change _ ≤ L.card + 2
  by_contra! bad
  have h₁ := cross_bound l r h.tough p (by omega)
  have h₂ := cross_bound l r h.tough q (by omega)
  have s : (cross l r q).card ≤ L.card := card_le_card subset_union_right
  have t : (cross l r p \ F).card ≤ L.card := card_le_card subset_union_left
  have z := card_sdiff_add_card_inter (cross l r p) F
  have u := card_le_card (show cross l r p ∩ F ⊆ F from inter_subset_right)
  have e := g.limit
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}
lemma Spare.batch_big (h : Spare l r M) (off : ¬ConnectedOn l r Mᶜ)
    {N : Finset E} (n : Matching l r N) (sub : N ⊆ Mᶜ) : 4 ≤ batch l r Mᶜ N := by
  let c := indexOf l r Mᶜ
  let b := fun x => quota 2 Finset.card (sectionOf (c ∘ l) N x)
  have pay (x : A) : b (c x) = 2 := by
    have e : sectionOf (c ∘ l) N (c x) = N ∩ part l r Mᶜ x := by
      ext i
      by_cases a : i ∈ N
      · simp [c,same_index,a,sub a]
      simp [a]
    let Y := cell (paint l r Mᶜ) (paint l r Mᶜ x)
    have z := volume h.ne N Y
    have bd : N ∩ boundary l r Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := same_paint l r Mᶜ i (sub (mem_inter.mp hi).1)
      exact (mem_boundary _ _).mp (mem_inter.mp hi).2 (by simp [Y,this])
    have ins : N ∩ inside l r Y = N ∩ part l r Mᶜ x := by
      ext i
      by_cases q : i ∈ N
      · simp [Y,q,inside,sub q,same_paint l r Mᶜ i (sub q)]
      simp [q]
    have hn : ∀ x, (atSite l r N x).card = 1 := n
    simp only [hn,bd,ins,sum_const,smul_eq_mul,card_empty,zero_add,mul_one] at z
    obtain ⟨U,hU⟩ := h.core
    have a : 2*3 ≤ Y.card := (hU.drop (d:=3) h.hit).size ⟨x,mem_cell.mpr rfl⟩
      (show U \ M ⊆ Mᶜ from fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2)
      (fun i hi => by simp [Y,same_paint l r Mᶜ i hi])
    unfold b quota
    rw [e]
    omega
  have pair : ∃ x y, c x ≠ c y := by
    by_contra! no
    apply off
    intro f hf x y
    exact congrFun (same_index.mp (no x y)) ⟨f,hf⟩
  obtain ⟨x,y,z⟩ := pair
  have t := sum_le_univ_sum_of_nonneg (s:={c x,c y}) (f:=b) (fun _ => Nat.zero_le _)
  rw [sum_pair z,pay,pay] at t
  exact t


variable [Nonempty A] {N P : Finset E}

lemma Spare.wide (h : Spare l r M) : 8 ≤ Fintype.card A := by
  obtain ⟨U,u⟩ := h.core
  simpa only [card_univ] using u.size univ_nonempty (subset_univ _)
    (fun _ _ => iff_of_true (mem_univ _) (mem_univ _))

lemma Spare.one_dual (h : Spare l r M) (con : ConnectedOn l r Mᶜ)
    (n : Matching l r N) : 3 ≤ dualOn (gRank l r) Mᶜ N := by
  obtain ⟨U,u⟩ := h.core
  have a := ((u.drop (d:=3) h.hit).drop (d:=2) n).dims
    (show (U \ M) \ N ⊆ Mᶜ \ N by intro i hi; simp at hi ⊢; tauto)
  have b := n.size h.ne
  have c := h.wide
  have z := gRank_sum l r Mᶜ
  rw [one_flat con] at z
  have t := gRank_sum l r (Mᶜ \ N)
  have f := dual_count (graphic l r) Mᶜ N
  omega

lemma Spare.two_dual (h : Spare l r M) (con : ConnectedOn l r Mᶜ)
    (n : Matching l r N) (p : Matching l r P) (s : P ⊆ Mᶜ \ N) :
    4 ≤ dualOn (gRank l r) Mᶜ (N ∪ P) := by
  obtain ⟨U,u⟩ := h.core
  have a := (((u.drop (d:=3) h.hit).drop (d:=2) n).drop (d:=1) p).dims
    (show ((U \ M) \ N) \ P ⊆ Mᶜ \ (N ∪ P) by intro i hi; simp at hi ⊢; tauto)
  have b := n.size h.ne
  have c := p.size h.ne
  have d := h.wide
  have z := gRank_sum l r Mᶜ
  rw [one_flat con] at z
  have t := gRank_sum l r (Mᶜ \ (N ∪ P))
  have f := dual_count (graphic l r) Mᶜ (N ∪ P)
  have dis : Disjoint N P := disjoint_right.mpr fun _ e => (mem_sdiff.mp (s e)).2
  rw [card_union_of_disjoint dis] at f
  omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B C : Type} [Fintype E] [Fintype A] {l r : E → A} {M Z F : Finset E}

def Suitable (l r : E → A) (M : Finset E) := District l r M ∨ Spare l r M

variable [Nonempty A] {N P : Finset E}

lemma Suitable.supply (h : Suitable l r M) (n : Matching l r N) : 4 ≤ N.card := by
  rcases h with h|h
  · exact h.supply n
  have := h.wide
  have := n.size h.ne
  omega

lemma Suitable.issue_one (h : Suitable l r M)
    (n : Matching l r N) (sub : N ⊆ Mᶜ) : 3 ≤ issue l r M N := by
  rcases h with h|h
  · exact h.issue_one n sub
  unfold issue quota policy
  refine le_min (by decide) ?_
  split_ifs with e
  · exact h.one_dual e n
  exact le_trans (by decide) (h.batch_big e n sub)

lemma Suitable.issue_two (h : Suitable l r M)
    (n : Matching l r N) (p : Matching l r P) (sub : N ⊆ Mᶜ)
    (s : P ⊆ Mᶜ \ N) : 4 ≤ issue l r M (N ∪ P) := by
  rcases h with h|h
  · exact h.issue_two n p sub s
  unfold issue quota policy
  refine le_min le_rfl ?_
  split_ifs with e
  · exact h.two_dual e n p s
  exact (h.batch_big e n sub).trans ((batch_rank l r _).mono subset_union_left)

lemma Permit.for_suitable (g : Permit l r M F) (h : Suitable l r M) : Room l r F :=
  h.elim g.room g.spare_room

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {E D : Type} [Fintype D] (d : E → D) (ρ : ∀ a, Finset (Fiber d a) → ℕ)

def withinD (a : D) (S : Finset E) : Finset (Fiber d a) := S.subtype (fun i => d i = a)

@[simp] lemma mem_within {a : D} {S : Finset E} {i : Fiber d a} :
    i ∈ withinD d a S ↔ i.val ∈ S := mem_subtype

lemma within_union (a : D) (S T : Finset E) :
    withinD d a (S ∪ T) = withinD d a S ∪ withinD d a T := by ext; simp

def regional (S : Finset E) := ∑ a, ρ a (withinD d a S)

lemma regional_size (S : Finset E) : ∑ a, (withinD d a S).card = S.card := by
  simpa only [withinD,card_subtype] using (card_eq_sum_card_fiberwise
    (s:=S) (t:=(univ : Finset D)) (f:=d) (fun _ _ => mem_univ _)).symm

lemma regional_rank (h : ∀ a, Rank (ρ a)) : Rank (regional d ρ) := by
  have cost (S : Finset E) : regional d ρ S ≤ S.card := by
    conv_rhs => rw [←regional_size d S]
    exact sum_le_sum fun i _ => (h i).le _
  constructor
  · exact Nat.eq_zero_of_le_zero (cost ∅)
  · intro S T le
    exact sum_le_sum fun i _ => (h i).mono fun _ hv => (mem_within d).mpr (le ((mem_within d).mp hv))
  · intro S T
    unfold regional
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [within_union,show withinD d i (S ∩ T) = withinD d i S ∩ withinD d i T by ext; simp]
    exact (h i).sub _ _
  · intro i
    exact (cost _).trans (card_singleton _).le

lemma regional_free (h : ∀ a, Rank (ρ a)) (S) :
    Free (regional d ρ) S ↔ ∀ a, Free (ρ a) (withinD d a S) := by
  unfold Free regional
  conv_lhs => rhs; rw [←regional_size d S]
  rw [sum_eq_sum_iff_of_le (fun i _ => (h i).le _)]
  simp

lemma regional_min (m : ℕ) (S : Finset E) (h : ∀ a, m ≤ ρ a (withinD d a S)) :
    m * Fintype.card D ≤ regional d ρ S := by
  unfold regional
  simpa [mul_comm] using sum_le_sum (s:=univ) (f:=fun _ => m) (fun i _ => h i)

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A D B : Type} {l r : E → A} {L R : D → B} {u : E ≃ D} {g : A ≃ B}
  {M Z X : Finset E} {N W Y : Finset D}

lemma Transit.con (t : Transit l r L R u g) (f : ∀ i, u i ∈ W ↔ i ∈ Z)
    (c : ConnectedOn l r Z) : ConnectedOn L R W := by
  intro p h a b
  obtain ⟨x,rfl⟩ := g.surjective a
  obtain ⟨y,rfl⟩ := g.surjective b
  exact c (fun x => p (g x)) (fun i hi => t.agree p i (h _ ((f _).mpr hi))) x y

lemma Transit.same (t : Transit l r L R u g) (f : ∀ i, u i ∈ W ↔ i ∈ Z)
    {x y : A} (e : paint l r Z x = paint l r Z y) :
    paint L R W (g x) = paint L R W (g y) := by
  funext p
  have hp : (fun x => p.val (g x)) ∈ flat l r Z := by
    intro i hi
    exact t.agree p.val i (p.property _ ((f _).mpr hi))
  exact congrFun e ⟨_,hp⟩

lemma eq_switch (u : E ≃ D) (f : ∀ i, u i ∈ Y ↔ i ∈ X) :
    ∀ j, u.symm j ∈ X ↔ j ∈ Y := fun j => by rw [←f,u.apply_symm_apply]

lemma card_switch (u : E ≃ D) (f : ∀ i, u i ∈ Y ↔ i ∈ X) : X.card = Y.card := by
  have eq : X.image u = Y := by
    ext j
    obtain ⟨i,rfl⟩ := u.surjective j
    simp [f]
  rw [←eq,card_image_of_injective _ u.injective]

lemma Transit.feasible [Fintype A] [Fintype B] [Fintype D] [Fintype E] (t : Transit l r L R u g)
    (m : ∀ i, u i ∈ N ↔ i ∈ M) (f : ∀ i, u i ∈ Y ↔ i ∈ X)
    (sub : X ⊆ Mᶜ) (ok : Feasible l r M X) : Feasible L R N Y := by
  have k : ∀ i, u i ∈ Nᶜ ↔ i ∈ Mᶜ := by simp [m]
  constructor
  · intro hn
    exact t.con (fun i => by simp [f,m]) (ok.1 (t.symm.con (eq_switch _ k) hn))
  intro hn y
  obtain ⟨x,rfl⟩ := g.surjective y
  apply le_trans _ (ok.2 (fun hc => hn (t.con k hc)) x)
  apply Eq.ge
  apply card_switch u
  intro i
  simp only [cluster,mem_filter,f]
  apply and_congr_right
  intro hi
  have eq : paint L R Nᶜ (L (u i)) = paint L R Nᶜ (g (l i)) := by
    rcases t i with ⟨a,_⟩|⟨_,b⟩
    · rw [a]
    rw [← b]
    exact same_paint L R _ _ ((k i).mpr (sub hi))
  rw [eq]
  refine ⟨fun e => ?_,fun e => t.same k e⟩
  simpa using t.symm.same (eq_switch _ k) e

lemma Rank.transfer_le {α : Finset E → ℕ} {β : Finset D → ℕ} (a : Rank α) (b : Rank β)
    (u : E ≃ D) (f : ∀ i, u i ∈ Y ↔ i ∈ X)
    (h : ∀ P Q, P ⊆ X → (∀ i, u i ∈ Q ↔ i ∈ P) → Free α P → Free β Q) :
    α X ≤ β Y := by
  obtain ⟨P,s,ok,e⟩ := a.base X
  have t : ∀ i, u i ∈ P.image u ↔ i ∈ P := by simp
  rw [e,card_switch _ t,←show β (P.image u) = _ from h _ _ s t ok]
  apply b.mono
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact (f _).mpr (s hi)

lemma Transit.issue_eq [Fintype D] [Fintype E] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (t : Transit l r L R u g) (m : ∀ i, u i ∈ N ↔ i ∈ M) (f : ∀ i, u i ∈ Y ↔ i ∈ X) :
    X ⊆ Mᶜ → issue l r M X = issue L R N Y := by
  intro sub
  apply le_antisymm
  · apply (issue_rank _ _ _).transfer_le (issue_rank _ _ _) _ f
    intro P Q ps pq ok
    obtain ⟨a,b⟩ := issue_free.mp ok
    exact issue_free.mpr ⟨t.feasible m pq (ps.trans sub) a,(card_switch _ pq).ge.trans b⟩
  apply (issue_rank _ _ _).transfer_le (issue_rank _ _ _) _ (eq_switch _ f)
  intro Q P qs qp ok
  have sn : Q ⊆ Nᶜ := by
    intro i hi
    obtain ⟨j,rfl⟩ := u.surjective i
    exact mem_compl.mpr (fun z => mem_compl.mp (sub ((f j).mp (qs hi))) ((m _).mp z))
  obtain ⟨a,b⟩ := issue_free.mp ok
  exact issue_free.mpr ⟨t.symm.feasible (eq_switch _ m) qp sn a,(card_switch _ qp).ge.trans b⟩

end
end Gillibert.Confluence
end

section
/-! Trees which use many edges of a preferred tag. -/
namespace Gillibert.Confluence
open Finset Mosaic Module Gillibert.Relief
open scoped Classical
noncomputable section

variable {E A B : Type} {r : Finset E → ℕ} {S T : Finset E}

lemma Rank.extend (h : Rank r) (sub : T ⊆ S) (f : Free r T) :
    ∃ B, T ⊆ B ∧ B ⊆ S ∧ Free r B ∧ B.card = r S := by
  obtain ⟨C,c,k,e⟩ := (h.shrunk T).base (S \ T)
  refine ⟨T ∪ C,subset_union_left,union_subset sub (c.trans sdiff_subset),
    h.transfer k f Subset.rfl,?_⟩
  have dis : Disjoint T C := disjoint_sdiff.mono Subset.rfl c
  rw [card_union_of_disjoint dis,← e,shrink,union_sdiff_of_subset sub,← f]
  exact Nat.add_sub_of_le (h.mono sub)

variable [Fintype E] [Fintype A] [Nonempty A] {l r' : E → A}

theorem preferred (c : ConnectedOn l r' univ) (ne : ∀ i, l i ≠ r' i)
    (J : Finset E) (all : ∀ x, ∃ i ∈ J, l i = x ∨ r' i = x) :
    ∃ T : Finset E, ConnectedOn l r' T ∧ T.card + 1 = Fintype.card A ∧
      Fintype.card A ≤ 2 * (T ∩ J).card := by
  have h := graphic l r'
  obtain ⟨Y,yj,f,d⟩ := h.base J
  obtain ⟨T,yt,sub,fr,w⟩ := h.extend (subset_univ Y) f
  refine ⟨T,eq_conn c sub (fr.trans w),?_,?_⟩
  · have eq := gRank_sum l r' univ
    rw [one_flat c] at eq
    rw [w,eq]
  · have := large_rank ne all
    rw [d] at this
    exact this.trans (Nat.mul_le_mul_left _ (card_le_card (subset_inter yt yj)))

variable {I : Type} (tag : E → I)

/-- Two spanning sets of links. For any one tail tag, the two sets together
    use at most three halves the number of components on that tag. -/
structure Twin (l r : E → A) (tag : E → I) (T : Bool → Finset E) : Prop where
  conn : ∀ b, ConnectedOn l r (T b)
  size : ∀ b, (T b).card < Fintype.card A
  common : ∀ i, 2 * ∑ b, ((T b).filter (fun e => tag e = i)).card ≤ 3 * Fintype.card A

lemma twins (c : ConnectedOn l r' univ) (ne : ∀ i, l i ≠ r' i)
    (hot : ∃ t : Bool → I, t false ≠ t true ∧
      ∀ b x, ∃ i, tag i = t b ∧ (l i = x ∨ r' i = x)) :
    ∃ T, Twin l r' tag T := by
  obtain ⟨t,d,p⟩ := hot
  let J := fun b => univ.filter (fun i => tag i = t b)
  have ex (b : Bool) := preferred c ne (J b) (fun x =>
    let ⟨i,hi,he⟩ := p b x
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,he⟩)
  choose T h size many using ex
  refine ⟨T,h,fun b => by have := size b; omega,?_⟩
  intro i
  have pay (b) (bad : i ≠ t b) :
      2 * ((T b).filter (fun e => tag e = i)).card ≤ Fintype.card A := by
    let F := (T b).filter (fun e => tag e = i)
    have dis : Disjoint F (T b ∩ J b) := by
      refine disjoint_left.mpr fun x hx hy => bad ?_
      exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp (mem_inter.mp hy).2).2
    have le := card_le_card (show F ∪ (T b ∩ J b) ⊆ T b from union_subset (filter_subset _ (T b))
      inter_subset_left)
    rw [card_union_of_disjoint dis] at le
    have := many b
    have := size b
    change 2 * F.card ≤ _
    omega
  rw [Fintype.sum_bool]
  have aa (b : Bool) : ((T b).filter (fun e => tag e = i)).card < Fintype.card A :=
    lt_of_le_of_lt (card_filter_le _ _) ((size b).le)
  by_cases q : i = t false
  · have := pay true (q ▸ d)
    have := aa false
    omega
  have := pay false q
  have := aa true
  omega

end
end Gillibert.Confluence
end

section
/-! Colored links and a parity correction. -/
namespace Gillibert.Confluence
open Finset Mosaic Module Gillibert.Relief
open Clique (Bit LinkedBy corrected bit_add)
open scoped Classical
noncomputable section
local instance (priority := high) {X : Type} : DecidableEq (X × Bool) := Classical.typeDecidableEq _

variable {E A K : Type} (l r : E → A)

def ends (l : E → A) (e : E × Bool) := l e.1

def signal : (A → Bool → Bit) →ₗ[Bit] (E × Bool → Bit) where
  toFun f e := f (l e.1) e.2 - f (r e.1) e.2
  map_add' := by intros; ext; simp; abel
  map_smul' := by intros; ext; simp [mul_sub]

lemma signal_apply (f : A → Bool → Bit) (e) :
    signal l r f e = f (l e.1) e.2 - f (r e.1) e.2 := rfl

variable (σ : K → Equiv.Perm E)

def colored (g : K) : Equiv.Perm (E × Bool) := Equiv.prodCongr (σ g) (Equiv.refl Bool)

lemma moves_color [Group K] (m : Moves σ) : Moves (colored σ) := by
  rintro g k ⟨e,b⟩
  exact Prod.ext (m _ _ _) rfl

lemma detect_spanned (g : K) (tr : ∃ f : Equiv.Perm A,
    (∀ i, l (σ g i) = f (l i)) ∧ ∀ i, r (σ g i) = f (r i))
    {S : Finset E} (conn : ConnectedOn l r S) :
    detects (signal l r).range ((S ×ˢ univ).image (colored σ g)) := by
  obtain ⟨φ,hl,hr⟩ := tr
  rintro _ ⟨f,rfl⟩ z
  funext e
  have inv : ∀ i ∈ S, f (φ (l i)) e.2 = f (φ (r i)) e.2 := by
    intro i hi
    have := z _ (mem_image_of_mem (colored σ g)
      (show (i,e.2) ∈ S ×ˢ univ from mem_product.mpr ⟨hi,mem_univ e.2⟩))
    rw [signal_apply,sub_eq_zero] at this
    rwa [←hl,←hr]
  rw [signal_apply,Pi.zero_apply,sub_eq_zero]
  simpa only [Equiv.apply_symm_apply] using
    conn (fun x => f (φ x) e.2) inv (φ.symm (l e.1)) (φ.symm (r e.1))

lemma detect_both [Fintype E] (conn : ConnectedOn l r univ) (S : Finset (E × Bool))
    (h : detects (signal l r).range S) (c : Bool) :
    LinkedBy (fun i : S => i.val.2) (fun i => l i.val.1) (fun i => r i.val.1) c := by
  intro f hf
  let g : A → Bool → Bit := fun x j => if j = c then f x else 0
  have eq : signal l r g = 0 := by
    apply h _ (LinearMap.mem_range_self _ _)
    intro e he
    rw [signal_apply]
    by_cases q : e.2 = c
    · simp [g,q,hf ⟨e,he⟩ q]
    simp [g,q]
  apply conn f
  intro i _
  have := congrFun eq (i,c)
  simpa [signal_apply,g,sub_eq_zero] using this

lemma even_chosen [Fintype E] [Fintype A] (conn : ConnectedOn l r univ)
    (S : Finset (E × Bool)) (h : detects (signal l r).range S) :
    ∃ B ⊆ S, ConnectedOn (ends l) (ends r) B ∧ EvenOn (ends l) (ends r) B := by
  obtain ⟨w,link,bal,hs⟩ := corrected _ _ _
    (detect_both l r conn S h false) (detect_both l r conn S h true)
  let F : E × Bool → Prop := fun e => ∃ a : e ∈ S, w ⟨e,a⟩ = ends r e
  have fe (e : ↥S) : F e.val ↔ w e = ends r e.val := by
    constructor
    · rintro ⟨_,hh⟩
      exact hh
    · exact fun h => ⟨e.property,h⟩
  refine ⟨S.filter F, filter_subset _ _,?_,?_⟩
  · intro f hf
    apply link f
    intro e
    rcases hs e with q|q
    · rw [q]
    rw [q]
    exact hf _ (mem_filter.mpr ⟨e.property,(fe e).mpr q⟩)
  · intro f
    rw [sum_filter,sum_subtype S (fun i => Iff.rfl)]
    refine Eq.trans ?_ (bal f)
    apply sum_congr rfl
    intro i _
    by_cases p : F i.val
    · rw [if_pos p,(fe i).mp p]
      rfl
    have p' := (hs i).resolve_right (mt (fe i).mpr p)
    rw [if_neg p,p',bit_add]

end
end Gillibert.Confluence
end

section
/-! An orbit test at the ports. A constant head tag and a choice of two
  other tail tags at every component are enough. -/
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section
local instance (priority := high) {X : Type} : DecidableEq (X × Bool) := Classical.typeDecidableEq _

variable {E A K I V : Type} [Fintype A] {l r : E → A} {tag : V → I} {T : Bool → Finset E}

def bothWays (T : Bool → Finset E) (b : Bool) : Finset (E × Bool) :=
  T b ×ˢ univ

lemma Twin.prices {t : E → I} (w : Twin l r t T) (B : Finset (E × Bool)) :
    ∑ b, (bothWays T b ∩ B).card ≤ 4 * Fintype.card A := by
  have one (b : Bool) : (bothWays T b ∩ B).card ≤ 2 * Fintype.card A := by
    apply (card_le_card inter_subset_left).trans
    rw [bothWays,card_product,card_univ,Fintype.card_bool]
    have := w.size b
    omega
  rw [Fintype.sum_bool]
  have := one true
  have := one false
  omega

lemma Twin.one_price {t : E → I} (w : Twin l r t T) {B : Finset (E × Bool)}
    (i : I) (same : ∀ e ∈ B, t e.1 = i) :
    ∑ b, (bothWays T b ∩ B).card ≤ 3 * Fintype.card A := by
  apply le_trans _ (w.common i)
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  let Y := (T b).filter (fun e => t e = i)
  have incl : bothWays T b ∩ B ⊆ Y ×ˢ (univ : Finset Bool) := by
    rintro ⟨e,j⟩ h
    obtain ⟨m,n⟩ := mem_inter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp m).1,same _ n⟩,mem_univ _⟩
  apply (card_le_card incl).trans
  rw [card_product,card_univ,Fintype.card_bool,mul_comm]

structure Control (σ : K → Equiv.Perm V) (tag : V → I) (a : I) (n : ℕ)
    (out inp : Finset V → ℕ) : Prop where
  tail : Rank out
  head : Rank inp
  t_inv : ∀ X g, (∀ v ∈ X, tag v ≠ a) → out (X.image (σ g)) = out X
  h_inv : ∀ X g, inp (X.image (σ g)) = inp X
  pay_head : ∀ X, Stable σ X → X.Nonempty → (∀ v ∈ X, tag v = a) → 4*n ≤ inp X
  pay_tail : ∀ X, Stable σ X → X.Nonempty → (∀ v ∈ X, tag v ≠ a) →
    3*n ≤ out X ∧ (∀ v ∈ X, ∀ w ∈ X, tag v ≠ tag w → 4*n ≤ out X)

variable {σ : K → Equiv.Perm V} {ρ : K → Equiv.Perm E}

lemma port_image (j : E → V) (pres : ∀ g i, j (ρ g i) = σ g (j i))
    (X : Finset (E × Bool)) (g : K) :
    (X.image (colored ρ g)).image (ends j) = (X.image (ends j)).image (σ g) := by
  rw [image_image,image_image]
  exact image_congr (fun _ _ => pres _ _)

lemma port_stable (j : E → V) (pres : ∀ g i, j (ρ g i) = σ g (j i))
    (X : Finset (E × Bool)) (ok : Stable (colored ρ) X) : Stable σ (X.image (ends j)) := by
  intro g
  exact (port_image j pres X g).symm.trans (congrArg (fun s => s.image (ends j)) (ok g))

variable {out inp : Finset V → ℕ} {a : I} (h : Control σ tag a (Fintype.card A) out inp)
include h

lemma to_head {t : E → I} (w : Twin l r t T) (j : E → V)
    (pres : ∀ g i, j (ρ g i) = σ g (j i)) (all : ∀ i, tag (j i) = a) :
    Admits (colored ρ) (bothWays T) (along (ends j) inp) := by
  refine ⟨h.head.along _,?_,?_⟩
  · intro X g
    exact (congrArg inp (port_image j pres X g)).trans (h.h_inv _ _)
  intro X hx
  obtain e|ne := eq_empty_or_nonempty X
  · subst X
    simp
  refine (w.prices _).trans (h.pay_head _ (port_stable j pres _ hx) (ne.image _) ?_)
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact all _

lemma to_tail (j : E → V) (w : Twin l r (tag ∘ j) T)
    (pres : ∀ g i, j (ρ g i) = σ g (j i)) (all : ∀ i, tag (j i) ≠ a) :
    Admits (colored ρ) (bothWays T) (along (ends j) out) := by
  refine ⟨h.tail.along _,?_,?_⟩
  · intro X g
    refine (congrArg out (port_image j pres X g)).trans (h.t_inv _ _ ?_)
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact all i.1
  intro X hx
  obtain e|ne := eq_empty_or_nonempty X
  · subst X
    simp
  have pay := h.pay_tail _ (port_stable j pres _ hx) (ne.image _)
    (fun p hp => by obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact all _)
  obtain ⟨i,hi⟩ := ne
  by_cases same : ∀ e ∈ X, (tag ∘ j) e.1 = (tag ∘ j) i.1
  · exact (w.one_price _ same).trans pay.1
  push Not at same
  obtain ⟨e,he,eq⟩ := same
  exact (w.prices _).trans (pay.2 _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hi) eq)

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {X : Type} : DecidableEq (X × Bool) := Classical.typeDecidableEq _
variable {E A K I V : Type} [Fintype A] [Fintype E] [Group K] [Fintype K]

structure Network (σ : K → Equiv.Perm V) (tag : V → I) (a : I)
    (ρ : K → Equiv.Perm E) (x y : E → V) (d : V → A) : Prop where
  moves : Moves ρ
  t_inv : ∀ g i, x (ρ g i) = σ g (x i)
  h_inv : ∀ g i, y (ρ g i) = σ g (y i)
  lift : ∀ g, ∃ f : Equiv.Perm A, ∀ i, d (σ g i) = f (d i)
  tails : ∀ i, tag (x i) ≠ a
  heads : ∀ i, tag (y i) = a
  conn : ConnectedOn (d ∘ x) (d ∘ y) univ
  diff : ∀ i, d (x i) ≠ d (y i)
  hot : ∃ t : Bool → I, t false ≠ t true ∧
    ∀ b u, ∃ i, tag (x i) = t b ∧ (d (x i) = u ∨ d (y i) = u)

structure Route (out inp : Finset V → ℕ) (x y : E → V) (d : V → A)
    (S : Finset E) : Prop where
  left : Free out (S.image x)
  right : Free inp (S.image y)
  xt : Set.InjOn x (↑S : Set E)
  yt : Set.InjOn y (↑S : Set E)
  conn : ConnectedOn (d ∘ x) (d ∘ y) S
  even : EvenOn (d ∘ x) (d ∘ y) S

lemma network_route [Nonempty A] {σ : K → Equiv.Perm V} {tag : V → I} {a : I}
    {ρ : K → Equiv.Perm E} {x y : E → V} {d : V → A} {out inp : Finset V → ℕ}
    (h : Network σ tag a ρ x y d) (c : Control σ tag a (Fintype.card A) out inp) :
    ∃ S, Route out inp x y d S := by
  obtain ⟨T,w⟩ := twins (tag ∘ x) h.conn h.diff h.hot
  let l := d ∘ x
  let r := d ∘ y
  have det (g : K) (b : Bool) :
      detects (signal l r).range ((bothWays T b).image (colored ρ g)) := by
    refine detect_spanned _ _ _ _ ?_ (w.conn b)
    obtain ⟨f,hf⟩ := h.lift g
    exact ⟨f,fun i => by simp [l,h.t_inv,hf],fun i => by simp [r,h.h_inv,hf]⟩
  obtain ⟨B,hx,hy,hB⟩ := packing (moves_color ρ h.moves) (signal l r).range det
    (to_tail c x w h.t_inv h.tails) (to_head c w y h.h_inv h.heads)
  obtain ⟨C,sub,conn,ev⟩ := even_chosen l r h.conn B hB
  have a₁ := (along_free c.tail (ends x) C).mp ((c.tail.along _).free hx sub)
  have a₂ := (along_free c.head (ends y) C).mp ((c.head.along _).free hy sub)
  have inj : Set.InjOn Prod.fst (↑C : Set (E × Bool)) :=
    fun _ hi _ hj eq => a₁.2 hi hj (congrArg x eq)
  refine ⟨C.image Prod.fst,?_,?_,?_,?_,?_,?_⟩
  · rw [image_image]
    exact a₁.1
  · rw [image_image]
    exact a₂.1
  · intro i hi j hj eq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact congrArg Prod.fst (a₁.2 hv hu eq)
  · intro i hi j hj eq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact congrArg Prod.fst (a₂.2 hv hu eq)
  · exact fun f hf => conn f (fun i hi => hf _ (mem_image_of_mem _ hi))
  · intro f
    rw [sum_image inj]
    exact ev f



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {V D I K : Type} [Fintype V] [Fintype D]
    {A : D → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {σ : K → Equiv.Perm V} {d : V → D} {tag : V → I}
    {l r : ∀ j, Fiber d j → A j} {a : I}


def groupOf (d : V → D) (tag : V → I) (j : D) (a : I) :=
  univ.filter (fun v : Fiber d j => tag v.val = a)

@[simp] lemma mem_groupOf {j : D} {v : Fiber d j} :
    v ∈ groupOf d tag j a ↔ tag v.val = a := by simp [groupOf]

structure Ports (σ : K → Equiv.Perm V) (d : V → D) (tag : V → I)
    (l r : ∀ j, Fiber d j → A j) (a : I) : Prop where
  focus : ∀ j, Suitable (l j) (r j) (groupOf d tag j a)
  all : ∀ j b, Matching (l j) (r j) (groupOf d tag j b)
  fixed : ∀ k v, tag (σ k v) = tag v
  cover : ∀ v w, tag v = tag w → ∃ k, σ k v = w
  lift : ∀ k, ∃ f : Equiv.Perm D, ∀ j, ∃ u : Fiber d j ≃ Fiber d (f j), ∃ g : A j ≃ A (f j),
    Transit (l j) (r j) (l (f j)) (r (f j)) u g ∧ ∀ i, (u i).val = σ k i.val

def dispatch (d : V → D) (tag : V → I) (l r : ∀ j, Fiber d j → A j) (a : I) :=
  regional d fun j => issue (l j) (r j) (groupOf d tag j a)

def receive (d : V → D) := regional d fun _ => quota 4 Finset.card

lemma Ports.full (h : Ports σ d tag l r a) {X : Finset V} (s : Stable σ X)
    {v : V} (e : v ∈ X) (j : D) : groupOf d tag j (tag v) ⊆ withinD d j X := by
  intro i hi
  obtain ⟨k,eq⟩ := h.cover v i.val (mem_groupOf.mp hi).symm
  apply (mem_within d).mpr
  rw [←s k]
  exact mem_image.mpr ⟨v,e,eq⟩

lemma Ports.out_eq (h : Ports σ d tag l r a) (X : Finset V) (k : K) :
    (∀ v ∈ X, tag v ≠ a) → dispatch d tag l r a (X.image (σ k)) = dispatch d tag l r a X := by
  intro non
  obtain ⟨f,hf⟩ := h.lift k
  unfold dispatch regional
  rw [← Equiv.sum_comp f (fun j => issue (l j) (r j) (groupOf d tag j a)
    (withinD d j (X.image (σ k))))]
  apply sum_congr rfl
  intro j _
  obtain ⟨u,g,t,v⟩ := hf j
  symm
  apply t.issue_eq
  · intro i
    simp [v,h.fixed]
  · intro i
    simp [v]
  intro i hi
  exact mem_compl.mpr (fun eq => non _ ((mem_within d).mp hi) (mem_groupOf.mp eq))

lemma Ports.in_eq (h : Ports σ d tag l r a) (X : Finset V) (k : K) :
    receive d (X.image (σ k)) = receive d X := by
  obtain ⟨f,hf⟩ := h.lift k
  unfold receive regional
  rw [← Equiv.sum_comp f (fun j => quota 4 Finset.card (withinD d j (X.image (σ k))))]
  apply sum_congr rfl
  intro j _
  obtain ⟨u,g,t,v⟩ := hf j
  apply congrArg (min 4)
  symm
  apply card_switch u
  intro i
  simp [v]

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {V D I K : Type} [Fintype V] [Fintype D]
    {A : D → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {σ : K → Equiv.Perm V} {d : V → D} {tag : V → I}
    {l r : ∀ j, Fiber d j → A j} {a : I}


lemma tag_off {i : I} (ne : i ≠ a) (d : V → D) (tag : V → I) (j : D) :
    groupOf d tag j i ⊆ (groupOf d tag j a)ᶜ := by
  intro v hv
  exact mem_compl.mpr fun h => ne ((mem_groupOf.mp hv).symm.trans (mem_groupOf.mp h))

theorem Ports.control (h : Ports σ d tag l r a) :
    Control σ tag a (Fintype.card D) (dispatch d tag l r a) (receive d) := by
  refine ⟨regional_rank _ _ (fun j => issue_rank _ _ _),
    regional_rank _ _ (fun _ => (counting _).quota _),h.out_eq,h.in_eq,?_,?_⟩
  · intro X s e _
    obtain ⟨v,hv⟩ := e
    apply regional_min
    intro j
    exact le_min le_rfl (((h.focus j).supply (h.all j (tag v))).trans
      (card_le_card (h.full s hv j)))
  intro X s e t
  constructor
  · obtain ⟨v,hv⟩ := e
    apply regional_min
    intro j
    exact ((h.focus j).issue_one (h.all _ (tag v)) (tag_off (t v hv) _ _ _)).trans
      ((issue_rank _ _ _).mono (h.full s hv j))
  intro v hv w hw ne
  apply regional_min
  intro j
  have off : groupOf d tag j (tag w) ⊆ (groupOf d tag j a)ᶜ \ groupOf d tag j (tag v) := by
    intro i hi
    refine mem_sdiff.mpr ⟨tag_off (t _ hw) _ _ _ hi,fun he => ?_⟩
    exact ne ((mem_groupOf.mp he).symm.trans (mem_groupOf.mp hi))
  exact ((h.focus j).issue_two (h.all _ (tag v)) (h.all _ (tag w)) (tag_off (t _ hv) _ _ _) off).trans
    ((issue_rank _ _ _).mono (union_subset (h.full s hv j) (h.full s hw j)))

lemma Ports.permit (h : Ports σ d tag l r a) {X Y : Finset V}
    (hx : Free (dispatch d tag l r a) X) (hy : Free (receive d) Y)
    (out : ∀ i ∈ X, tag i ≠ a) (inp : ∀ i ∈ Y, tag i = a) (j : D) :
    Permit (l j) (r j) (groupOf d tag j a) (withinD d j (X ∪ Y)) := by
  rw [within_union]
  have u := (regional_free d _ (fun j => issue_rank _ _ _) X).mp hx j
  have v := (regional_free d _ (fun _ => (counting _).quota _) Y).mp hy j
  exact permit_union u v (fun i hi => mem_compl.mpr fun he =>
    out _ ((mem_within d).mp hi) (mem_groupOf.mp he))
    (fun i hi => mem_groupOf.mpr (inp _ ((mem_within d).mp hi)))



end
end Gillibert.Confluence
end

section
/-! Generalize Relief.glue_path by dropping the unused size bound. -/
open scoped Classical
open Gillibert.Clique Gillibert.Relief Finset Module
noncomputable section
namespace Gillibert.Confluence
variable {A E D Z : Type}
structure Bridge (h : E → D) (w : E → Z) (F : Finset E) : Prop where
  par : ∀ a, Even (F.filter fun e => h e = a).card
  bal : ∀ f : Z → Bit, ∑ e ∈ F, f (w e) = 0
  conn : ∀ g : D → Bit,
    (∀ i ∈ F, ∀ j ∈ F, w i = w j → g (h i) = g (h j)) → ∀ a b, g a = g b

variable [Fintype E] [Nonempty E]
variable [Fintype D] (l r : E → A) (h : E → D) (w : E → Z)

theorem bridge_path [DecidableEq E] {F : Finset E} (links : Bridge h w F)
    (surj : Function.Surjective h)
    (loc : ∀ a, ∃ x y, Local (restrictTo h a l) (restrictTo h a r)
      (F.subtype (fun i => h i = a)) x y)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  choose x y good using loc
  let X := fun i => x (h i) ⟨i,rfl⟩
  let Y := fun i => y (h i) ⟨i,rfl⟩
  have ex (a : D) (i : Fiber h a) : X i.val = x a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have ey (a : D) (i : Fiber h a) : Y i.val = y a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have hit (i : E) : Touch l r i (X i) ∧ Touch l r i (Y i) :=
    (good (h i)).1 ⟨i,rfl⟩
  have eq (i : E) (hi : i ∈ F) : X i = Y i :=
    (good (h i)).2.1 ⟨i,rfl⟩ (by simpa)
  let L : E → A ⊕ Z := fun i => .inl (X i)
  let R : E → A ⊕ Z := fun i => if i ∈ F then .inr (w i) else .inl (Y i)
  have bal : Balanced L R := by
    intro f
    let u := fun a => f (.inl a)
    let v := fun z => f (.inr z)
    let cost := fun i => if i ∈ F then u (X i) else u (X i) + u (Y i)
    have each (i) : f (L i) + f (R i) = cost i + (if i ∈ F then v (w i) else 0) := by
      by_cases hh : i ∈ F <;> simp [L,R,cost,u,v,hh]
    have zero (a : D) : ∑ i : Fiber h a, cost i.val = 0 := by
      simpa only [cost,ex,ey,mem_subtype] using (good a).2.2.1 u
    simp_rw [each]
    rw [sum_add_distrib,← Fintype.sum_fiberwise h cost,← sum_filter]
    simp only [zero,sum_const_zero,filter_mem_eq_inter,univ_inter,links.bal,add_zero]
  have con : ∀ f : A ⊕ Z → Bit, (∀ i, f (L i) = f (R i)) → ∀ i j, f (L i) = f (L j) := by
    intro f hf
    let u := fun a => f (.inl a)
    have e (i : E) : u (X i) = u (Y i) := by
      by_cases hi : i ∈ F
      · rw [eq i hi]
      · simpa only [L,R,if_neg hi] using hf i
    choose t ht using surj
    let g : D → Bit := fun a => f (L (t a))
    have same (i : E) : f (L i) = g (h i) := by
      have hh (a : D) (j : Fiber h a) : u (x a j) = u (y a j) := by rw [← ex,← ey,e]
      have he := (good (h i)).2.2.2 u (hh _) ⟨i,rfl⟩ ⟨t (h i),ht _⟩
      rw [← ex,← ex] at he
      exact he
    have gx (i : E) (hi : i ∈ F) : g (h i) = f (.inr (w i)) := by
      rw [← same,hf]
      simp only [R,if_pos hi]
    have a := links.conn g (fun i hi j hj hw => by rw [gx i hi,gx j hj,hw])
    exact fun i j => (same i).trans ((a _ _).trans (same j).symm)
  have touch (p : A ⊕ Z) (i : E) (ht : Touch L R i p) : triple l r w i p := by
    rcases ht with e|e
    · rw [← e]
      exact (hit _).1
    rw [← e]
    unfold R
    split
    · exact rfl
    · exact (hit _).2
  exact supported_path L R bal con Γ (fun p i j hi hj => adj p i j (touch _ _ hi) (touch _ _ hj))


end Gillibert.Confluence
end
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {E V D Z I K : Type} {x y : E → V} {d : V → D} {tag : V → I} {S : Finset E}
    {a : I} {out inp : Finset V → ℕ} {σ : K → Equiv.Perm V} {ρ : K → Equiv.Perm E}

lemma Route.sum (t : Route out inp x y d S) (sep : Disjoint (S.image x) (S.image y))
    (f : V → Clique.Bit) :
    ∑ i ∈ S.image x ∪ S.image y, f i = ∑ j ∈ S, (f (x j) + f (y j)) := by
  rw [sum_union sep,sum_image t.xt,sum_image t.yt,sum_add_distrib]

lemma Route.bridge (t : Route out inp x y d S) (sep : Disjoint (S.image x) (S.image y))
    {w : V → Z} (same : ∀ i ∈ S, w (x i) = w (y i)) :
    Bridge d w (S.image x ∪ S.image y) := by
  constructor
  · intro j
    let f := fun v => if d v = j then (1:Clique.Bit) else 0
    have e := t.sum sep f
    have h := t.even (fun i => if i = j then 1 else 0)
    change ∑ i ∈ S, (f (x i) + f (y i)) = 0 at h
    rw [h] at e
    unfold f at e
    rw [sum_boole] at e
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp e)
  · intro f
    rw [t.sum sep (fun i => f (w i))]
    apply sum_eq_zero
    intro i hi
    rw [same i hi,Clique.bit_add]
  intro f hf
  exact t.conn f fun i hi => hf _ (mem_union_left _ (mem_image_of_mem x hi))
    _ (mem_union_right _ (mem_image_of_mem y hi)) (same i hi)

lemma Route.contacts (t : Route out inp x y d S) (sep : Disjoint (S.image x) (S.image y))
    (touch : V → Z → Prop) (all : ∀ i, ∃ z, touch i z)
    (pair : ∀ e, ∃ z, touch (x e) z ∧ touch (y e) z) :
    ∃ w, (∀ v, touch v (w v)) ∧ Bridge d w (S.image x ∪ S.image y) := by
  choose z hz using pair
  have unique {v : V} {i j : E} (hi : i ∈ S) (hj : j ∈ S)
      (e : x i = v ∨ y i = v) (f : x j = v ∨ y j = v) : i = j := by
    rcases e with rfl|rfl <;> rcases f with f|f
    · exact t.xt hi hj f.symm
    · exact absurd (mem_image.mpr ⟨j,hj,f⟩) (disjoint_left.mp sep (mem_image_of_mem x hi))
    · exact absurd (mem_image.mpr ⟨j,hj,f⟩) (disjoint_right.mp sep (mem_image_of_mem y hi))
    exact t.yt hi hj f.symm
  have pick (v : V) :
      ∃ b, touch v b ∧ ∀ i ∈ S, (x i = v ∨ y i = v) → b = z i := by
    by_cases h : ∃ i ∈ S, x i = v ∨ y i = v
    · obtain ⟨i,hi,hit⟩ := h
      refine ⟨z i,?_,fun j hj e => congrArg z (unique hi hj hit e)⟩
      rcases hit with rfl|rfl
      · exact (hz _).1
      exact (hz _).2
    obtain ⟨b,hb⟩ := all v
    exact ⟨b,hb,fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose w hw he using pick
  exact ⟨w,hw,t.bridge sep (fun i hi =>
    (he _ i hi (.inl rfl)).trans (he _ i hi (.inr rfl)).symm)⟩

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {V D I K : Type} [Fintype V] [Fintype D]
    {A : D → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {σ : K → Equiv.Perm V} {d : V → D} {tag : V → I}
    {l r : ∀ j, Fiber d j → A j} {a : I}
variable {E Z : Type} [Nonempty D] [Group K] [Fintype K] [Fintype E]
    {x y : E → V} {ρ : K → Equiv.Perm E}


lemma run_parts (P : Ports σ d tag l r a) (touch : V → Z → Prop) (all : ∀ i, ∃ z, touch i z)
    (h : Network σ tag a ρ x y d)
    (pair : ∀ e, ∃ z, touch (x e) z ∧ touch (y e) z) :
    ∃ w F, (∀ v, touch v (w v)) ∧ Bridge d w F ∧
      ∀ j, Room (l j) (r j) (withinD d j F) := by
  obtain ⟨S,t⟩ := network_route h P.control
  have tx : ∀ v ∈ S.image x, tag v ≠ a := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h.tails _
  have ty : ∀ v ∈ S.image y, tag v = a := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h.heads _
  have sep : Disjoint (S.image x) (S.image y) :=
    disjoint_left.mpr fun _ e f => tx _ e (ty _ f)
  obtain ⟨w,ok,b⟩ := t.contacts sep touch all pair
  exact ⟨w,_,ok,b,fun j => (P.permit t.left t.right tx ty j).for_suitable (P.focus j)⟩

lemma one_part [Subsingleton D] (P : Ports σ d tag l r a)
    (touch : V → Z → Prop) (all : ∀ i, ∃ z, touch i z) :
    ∃ w F, (∀ v, touch v (w v)) ∧ Bridge d w F ∧
      ∀ j, Room (l j) (r j) (withinD d j F) := by
  choose w hw using all
  have b : Bridge d w ∅ :=
    ⟨by simp,by simp,fun _ _ i j => by rw [Subsingleton.elim i j]⟩
  refine ⟨w,∅,hw,b,fun j => ?_⟩
  have t := P.permit (X:=∅) (Y:=∅) P.control.tail.empty P.control.head.empty
    (by simp) (by simp) j
  simpa using t.for_suitable (P.focus j)



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {V D I K Z : Type} [Group K] {σ : K → Equiv.Perm V} {d : V → D} {tag : V → I}
    {touch : V → Z → Prop} {a : I}

structure Weave (σ : K → Equiv.Perm V) (d : V → D) (tag : V → I)
    (touch : V → Z → Prop) : Prop where
  moves : Moves σ
  lift : ∀ k, ∃ f : Equiv.Perm D, ∀ i, d (σ k i) = f (d i)
  fixed : ∀ k v, tag (σ k v) = tag v
  cover : ∀ v w, tag v = tag w → ∃ k, σ k v = w
  have_all : ∀ j b, ∃ v, d v = j ∧ tag v = b
  share : ∀ k v w, (∃ z, touch (σ k v) z ∧ touch (σ k w) z) ↔ (∃ z, touch v z ∧ touch w z)
  gather : ∀ z b, ∃! v, tag v = b ∧ touch v z
  join : ∀ p : D → Clique.Bit, (∀ z v w, touch v z → touch w z → p (d v) = p (d w)) →
    ∀ x y, p x = p y

def usable (d : V → D) (tag : V → I) (touch : V → Z → Prop) (a : I) (v w : V) :=
  tag v ≠ a ∧ tag w = a ∧ d v ≠ d w ∧ ∃ z, touch v z ∧ touch w z

abbrev Channel (d : V → D) (tag : V → I) (touch : V → Z → Prop) (a : I) :=
  {p : V × V // usable d tag touch a p.1 p.2}

def tailV (i : Channel d tag touch a) := i.val.1
def headV (i : Channel d tag touch a) := i.val.2

def Weave.perm (w : Weave σ d tag touch) (a : I) (k : K) :
    Equiv.Perm (Channel d tag touch a) :=
  (Equiv.prodCongr (σ k) (σ k)).subtypeEquiv (by
    obtain ⟨f,hf⟩ := w.lift k
    rintro ⟨x,y⟩
    change usable d tag touch a x y ↔ usable d tag touch a (σ k x) (σ k y)
    simp only [usable,w.fixed,hf,ne_eq,f.injective.eq_iff,w.share])

lemma Weave.conn (w : Weave σ d tag touch) (a : I) [Fintype (Channel d tag touch a)] :
    ConnectedOn (d ∘ tailV (d:=d) (a:=a) (tag:=tag) (touch:=touch))
      (d ∘ headV) univ := by
  intro p h
  apply w.join
  intro z v i hv hi
  obtain ⟨t,⟨ht,mt⟩,uniq⟩ := w.gather z a
  have eq (x : V) (hx : touch x z) : p (d x) = p (d t) := by
    by_cases e : d x = d t
    · rw [e]
    have n : tag x ≠ a := fun g => e (congrArg d (uniq _ ⟨g,hx⟩))
    exact h ⟨(x,t),n,ht,e,z,hx,mt⟩ (mem_univ _)
  exact (eq v hv).trans (eq i hi).symm

lemma Weave.hot (w : Weave σ d tag touch) {z : Z} {u v : V}
    (hu : touch u z) (hv : touch v z) (ne : d u ≠ d v) (j : D) :
    ∃ i : Channel d tag touch (tag v), tag (tailV i) = tag u ∧
      (d (tailV i) = j ∨ d (headV i) = j) := by
  have t : tag u ≠ tag v := by
    intro e
    exact ne (congrArg d ((w.gather z (tag v)).unique ⟨e,hu⟩ ⟨rfl,hv⟩))
  obtain ⟨x,hx,tx⟩ := w.have_all j (tag u)
  obtain ⟨k,hk⟩ := w.cover u x tx.symm
  let i : Channel d tag touch (tag v) := ⟨(u,v),t,rfl,ne,z,hu,hv⟩
  exact ⟨w.perm _ k i,w.fixed k u,Or.inl ((congrArg d hk).trans hx)⟩

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

variable {V D I K Z : Type} [Group K] {σ : K → Equiv.Perm V} {d : V → D} {tag : V → I}
    {touch : V → Z → Prop} {a : I}

lemma Weave.anchor (w : Weave σ d tag touch) [Fintype I] (tags : 3 ≤ Fintype.card I)
    (many : ¬ Subsingleton D) :
    ∃ (z : Z) (t x y : V), touch t z ∧ touch x z ∧ touch y z ∧
      d x ≠ d t ∧ d y ≠ d t ∧ tag x ≠ tag y := by
  obtain ⟨z,u,v,hu,hv,ne⟩ : ∃ z u v, touch u z ∧ touch v z ∧ d u ≠ d v := by
    by_contra! h
    apply many
    constructor
    intro x y
    have e := w.join (fun j => if j = x then 1 else 0)
      (fun z i j a b => by rw [h z i j a b]) x y
    by_contra hn
    simp [Ne.symm hn] at e
  obtain ⟨b,bu,bv⟩ : ∃ b, b ≠ tag u ∧ b ≠ tag v := by
    by_contra! h
    have sub : univ ⊆ ({tag u,tag v} : Finset I) := by
      intro i _
      simp; exact or_iff_not_imp_left.mpr (h i)
    have bound := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_univ,card_singleton] at bound
    omega
  obtain ⟨x,⟨hx,hz⟩,_⟩ := w.gather z b
  by_cases e : d x = d v
  · exact ⟨z,u,v,x,hu,hv,hz,ne.symm,by rw [e]; exact ne.symm,by rw [hx]; exact bv.symm⟩
  exact ⟨z,v,u,x,hv,hu,hz,ne,e,by rw [hx]; exact bu.symm⟩

lemma Weave.network (w : Weave σ d tag touch) [Fintype V] [Fintype I] (tags : 3 ≤ Fintype.card I)
    (many : ¬ Subsingleton D) :
    ∃ a : I, Network σ tag a (w.perm a) tailV headV d := by
  obtain ⟨z,t,x,y,ht,hx,hy,u,v,diff⟩ := w.anchor tags many
  refine ⟨tag t,⟨?_,fun _ _ => rfl,fun _ _ => rfl,w.lift,
    fun i => i.property.1,fun i => i.property.2.1,w.conn _,fun i => i.property.2.2.1,?_⟩⟩
  · intro j k i
    apply Subtype.ext
    apply Prod.ext
    · exact w.moves j k i.val.1
    exact w.moves j k i.val.2
  refine ⟨fun b => if b then tag y else tag x,diff,?_⟩
  intro b j
  cases b
  · exact w.hot hx ht u j
  exact w.hot hy ht v j

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {V A : Type} {l r : V → A} : DecidableEq (Zone l r) := 
  fun _ _ => Classical.propDecidable _
local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {V A I K Z : Type} [Fintype V] {l r : V → A} {σ : K → Equiv.Perm V}
    {tag : V → I} {touch : V → Z → Prop}

structure Panels (σ : K → Equiv.Perm V) (tag : V → I) (l r : V → A) : Prop where
  ne : ∀ i, l i ≠ r i
  shape : (ThinOn l r univ ∧ (∀ x, (sites l r x).card = 4)) ∨
    ((∃ U, SparseIn l r U 4) ∧ (∀ x, 5 ≤ (sites l r x).card))
  per : ∀ k, ∃ g, Mirror l r g (σ k)
  fixed : ∀ k v, tag (σ k v) = tag v
  move : ∀ i x, ∃ k, Clique.Touch l r (σ k i) x
  one : ∀ x b, ∃! v, tag v = b ∧ Clique.Touch l r v x

lemma Panels.cover (p : Panels σ tag l r) (v w : V) (e : tag v = tag w) :
    ∃ k, σ k v = w := by
  obtain ⟨k,hk⟩ := p.move v (l w)
  exact ⟨k,(p.one (l w) (tag w)).unique ⟨(p.fixed _ _).trans e,hk⟩ ⟨rfl,.inl rfl⟩⟩

lemma Panels.have_all (p : Panels σ tag l r) (j : Zone l r) (b : I) :
    ∃ v, mark l r v = j ∧ tag v = b := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep j
  obtain ⟨v,⟨a,t⟩,_⟩ := p.one x b
  exact ⟨v,(incident _ _ t).symm.trans hx,a⟩

lemma Panels.onto [Nonempty V] (p : Panels σ tag l r) :
    Function.Surjective (mark l r) := by
  intro j
  obtain ⟨v,hv,_⟩ := p.have_all j (tag (Classical.arbitrary V))
  exact ⟨v,hv⟩

lemma Panels.matching [Fintype (Zone l r)] (p : Panels σ tag l r) (j : Zone l r) (b : I) :
    Matching (leftIn l r j) (rightIn l r j) (groupOf (mark l r) tag j b) := by
  intro x
  obtain ⟨v,⟨a,t⟩,uniq⟩ := p.one x.val b
  let i : indices l r j := ⟨v,(incident _ _ t).symm.trans x.property⟩
  apply card_eq_one.mpr
  use i
  ext u
  rw [mem_atSite,mem_groupOf,mem_singleton]
  constructor
  · intro h
    exact Subtype.ext (uniq u.val ⟨h.1,h.2.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩)
  rintro rfl
  exact ⟨a,t.imp Subtype.ext Subtype.ext⟩

def zonePerm {g : Equiv.Perm A} {u : Equiv.Perm V} (h : Mirror l r g u)
    {j k : Zone l r} (e : moveZone l r h j = k) : indices l r j ≃ indices l r k :=
  u.subtypeEquiv (by
    intro i
    change mark l r i = j ↔ mark l r (u i) = k
    rw [markMove l r h,← e,Equiv.apply_eq_iff_eq])

def memberPerm {g : Equiv.Perm A} {u : Equiv.Perm V} (h : Mirror l r g u)
    {j k : Zone l r} (e : moveZone l r h j = k) : members l r j ≃ members l r k :=
  g.subtypeEquiv (by
    intro x
    change q l r x = j ↔ moveZone l r h (q l r x) = k
    rw [←e,Equiv.apply_eq_iff_eq])

lemma mirror_in {g : Equiv.Perm A} {u : Equiv.Perm V} (h : Mirror l r g u)
    {j k : Zone l r} (e : moveZone l r h j = k) :
    Transit (leftIn l r j) (rightIn l r j) (leftIn l r k) (rightIn l r k)
      (zonePerm h e) (memberPerm h e) := by
  intro i
  rcases h i.val with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨Subtype.ext a,Subtype.ext b⟩
  exact .inr ⟨Subtype.ext a,Subtype.ext b⟩

lemma thin_in [Fintype (Zone l r)] (j : Zone l r) {U : Finset V}
    (h : ThinOn l r U) :
    ThinOn (leftIn l r j) (rightIn l r j) (withinD (mark l r) j U) := by
  intro s
  have t := h (s.image Subtype.val)
  rw [card_image_of_injective _ Subtype.val_injective] at t
  refine le_trans (Nat.mul_le_mul_left 4 ?_) t
  apply card_le_card_of_injOn Subtype.val
  · intro i hi
    obtain ⟨v,a⟩ := mem_inter.mp hi
    obtain ⟨b,c⟩ := (mem_filter.mp a).2
    exact mem_inter.mpr ⟨mem_subtype.mp v,mem_filter.mpr ⟨mem_univ _,
      mem_image_of_mem _ b,mem_image_of_mem _ c⟩⟩
  exact Subtype.val_injective.injOn

lemma Panels.district [Fintype (Zone l r)] (p : Panels σ tag l r) (j : Zone l r) (b : I) :
    Suitable (leftIn l r j) (rightIn l r j) (groupOf (mark l r) tag j b) := by
  have move (i : indices l r j) (x : members l r j) :
      ∃ g u, Mirror (leftIn l r j) (rightIn l r j) g u ∧
        (∀ v, tag (u v).val = tag v.val) ∧ Clique.Touch (leftIn l r j) (rightIn l r j) (u i) x := by
    obtain ⟨k,hk⟩ := p.move i.val x.val
    obtain ⟨g,hg⟩ := p.per k
    have f : moveZone l r hg j = j := by
      calc
        _ = moveZone l r hg (mark l r i.val) := congrArg _ i.property.symm
        _ = _ := ((markMove l r hg _).symm.trans (incident _ _ hk).symm).trans x.property
    exact ⟨memberPerm hg f,zonePerm hg f,
      mirror_in hg f,
      fun v => p.fixed k _,hk.imp Subtype.ext Subtype.ext⟩
  have moving : ∀ i x, ∃ g u, Mirror (leftIn l r j) (rightIn l r j) g u ∧
      (∀ v, u v ∈ groupOf (mark l r) tag j b ↔ v ∈ groupOf (mark l r) tag j b) ∧
        Clique.Touch (leftIn l r j) (rightIn l r j) (u i) x := by
    intro i x
    obtain ⟨g,u,t,z,m⟩ := move i x
    exact ⟨g,u,t,fun i => by rw [mem_groupOf,mem_groupOf,z],m⟩
  have ne : ∀ i, leftIn l r j i ≠ rightIn l r j i :=
    fun i e => p.ne i.val (congrArg Subtype.val e)
  rcases p.shape with ⟨unique,deg⟩|⟨⟨U,core⟩,size⟩
  · left
    refine ⟨⟨ne,?_,inside_deg l r j deg,
      fun f hf => inside_con l r j f (fun i => hf i (mem_univ i)),?_⟩,p.matching _ _,moving⟩
    · have a := thin_in j unique
      rw [show withinD (mark l r) j univ = univ by ext; simp] at a
      exact a
    intro i x
    obtain ⟨g,u,t,_,m⟩ := move i x
    exact ⟨g,u,t,m⟩
  right
  refine ⟨⟨withinD (mark l r) j U,⟨ne,thin_in j core.thin,?_⟩⟩,
    ?_,fun f hf => inside_con l r j f (fun i => hf i (mem_univ i)),p.matching _ _,moving⟩
  · intro x
    have he : atSite (leftIn l r j) (rightIn l r j) (withinD (mark l r) j U) x =
        (atSite l r U x.val).subtype (fun i => mark l r i = j) := by
      ext i
      simp only [mem_atSite,withinD,mem_subtype,Subtype.ext_iff,leftIn,rightIn]
    rw [he,card_subtype,filter_eq_self.mpr]
    · exact core.deg _
    exact fun i hi => (incident l r (mem_atSite.mp hi).2).symm.trans x.property
  intro x
  have he : sites (leftIn l r j) (rightIn l r j) x =
      (sites l r x.val).subtype (fun i => mark l r i = j) := by
    ext i
    simp only [mem_sites,mem_subtype,Subtype.ext_iff,leftIn,rightIn]
  rw [he,card_subtype,filter_eq_self.mpr]
  · exact size _
  exact fun i hi => (incident l r ((mem_sites l r).mp hi)).symm.trans x.property

lemma Panels.ports [Fintype (Zone l r)] (p : Panels σ tag l r) (a : I) :
    Ports σ (mark l r) tag (leftIn l r) (rightIn l r) a := by
  refine ⟨fun j => p.district j a,p.matching,p.fixed,p.cover,?_⟩
  intro k
  obtain ⟨g,hg⟩ := p.per k
  exact ⟨moveZone l r hg,fun j =>
    ⟨zonePerm hg (j:=j) rfl,memberPerm hg rfl,
      mirror_in hg rfl,
      fun _ => rfl⟩⟩

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

local instance (priority := high) {V A : Type} {l r : V → A} : DecidableEq (Zone l r) := 
  fun _ _ => Classical.propDecidable _
local instance (priority := high) {X : Type} {p : X → Prop} : DecidableEq {x // p x} := Classical.typeDecidableEq _
variable {V A I K Z : Type} [Fintype V] {l r : V → A} {σ : K → Equiv.Perm V}
    {tag : V → I} {touch : V → Z → Prop}

lemma zone_local [Fintype A] (l r : V → A) (a : Zone l r) (F : Finset V)
    (room : Room (leftIn l r a) (rightIn l r a) (withinD (mark l r) a F))
    (par : Even (F.filter fun i => mark l r i = a).card) :
    ∃ x y, Local (restrictTo (mark l r) a l) (restrictTo (mark l r) a r)
      (F.subtype (fun i => mark l r i = a)) x y := by
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  obtain ⟨x,y,h,fx,bal,conn⟩ := local_of_room _ _ _ (by
    unfold withinD
    rw [card_subtype]
    exact par) room
  have sub (i : indices l r a) (z : members l r a)
      (hz : Clique.Touch (leftIn l r a) (rightIn l r a) i z) :
      Clique.Touch (restrictTo (mark l r) a l) (restrictTo (mark l r) a r) i z.val :=
    hz.imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun z => f z.val),
    fun f => conn (fun z => f z.val)⟩

theorem Panels.path [DecidableEq V] [Fintype A] [Nonempty V] [Fintype I] [Group K] [Fintype K]
    (p : Panels σ tag l r) (tags : 3 ≤ Fintype.card I)
    (w : Weave σ (mark l r) tag touch) (all : ∀ i, ∃ z, touch i z)
    (Γ : SimpleGraph V)
    (adj : ∀ x i j, Clique.Touch l r i x → Clique.Touch l r j x → i ≠ j → Γ.Adj i j)
    (link : ∀ z i j, touch i z → touch j z → i ≠ j → Γ.Adj i j) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  let _ : Fintype (Zone l r) := Fintype.ofFinite _
  have : Nonempty (Zone l r) := ⟨mark l r (Classical.arbitrary V)⟩
  have mem : ∀ j, Nonempty (members l r j) :=
    fun j => nonempty_subtype.mpr (Quotient.exists_rep j)
  obtain ⟨s,F,t,b,h⟩ : ∃ s F, (∀ v, touch v (s v)) ∧ Bridge (mark l r) s F ∧
        ∀ j, Room (leftIn l r j) (rightIn l r j) (withinD (mark l r) j F) := by
    by_cases one : Subsingleton (Zone l r)
    · exact one_part (p.ports (tag (Classical.arbitrary V))) touch all
    obtain ⟨a,n⟩ := w.network tags one
    exact run_parts (p.ports a) touch all n (fun i => i.property.2.2.2)
  apply bridge_path l r _ s b p.onto
    (fun j => zone_local l r j F (h j) (b.par j))
  intro x i j hi hj
  cases x with
  | inl x => exact adj x _ _ hi hj
  | inr z =>
    change s i = z at hi
    change s j = z at hj
    exact link z i j (hi ▸ t i) (hj ▸ t j)



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

open Gillibert.Core Gillibert.Clique OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y : G)


lemma hit_slot (v : Vertex G S) (b : Bool × K) :
    Touch (lane tr x false) (lane tr y true) v b ↔
      hit v ((if b.1 then y else x) * b.2) := by
  rcases b with ⟨_|_,k⟩ <;> simp [Touch,lane,slot_eq]

lemma same_hit (i : S) (z : G) : ∃! v : Vertex G S, v.1 = i ∧ hit v z := by
  refine ⟨point i z,⟨rfl,rfl⟩,?_⟩
  rintro v ⟨h,e⟩
  exact Eq.trans (Eq.symm e) (congrArg (fun a => point a z) h)

variable [Finite G] [Fintype (Vertex G S)]

def byK (k : K) : Equiv.Perm (Vertex G S) :=
  Equiv.ofBijective (translate (k:G)) (Finite.injective_iff_bijective.mp (translate_injective (k:G)))

lemma trellis_from_shape
    (shape : ((∀ i j, lane tr x false i = lane tr x false j → lane tr y true i = lane tr y true j → i = j) ∧
        (∀ z, (sites (lane tr x false) (lane tr y true) z).card = 4)) ∨
      ((∃ U, SparseIn (lane tr x false) (lane tr y true) U 4) ∧
        (∀ z, 5 ≤ (sites (lane tr x false) (lane tr y true) z).card))) :
    Panels (byK (K:=K)) (fun v => v.1) (lane tr x false) (lane tr y true) := by
  let T := fun k : K => Equiv.prodCongr (Equiv.refl Bool) (Equiv.mulRight k)
  have pres (k : K) : Respects (lane tr x false) (lane tr y true) (T k) (byK k) :=
    ⟨fun i => Prod.ext rfl (slot_translate tr x i k),fun i => Prod.ext rfl (slot_translate tr y i k)⟩
  have sep : ∃ c : Bool × K → Bool, (∀ i, c (lane tr x false i) = false) ∧
      ∀ i, c (lane tr y true i) = true := ⟨Prod.fst,fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun i e => Bool.false_ne_true (congrArg Prod.fst e),?_,
    fun k => ⟨_,fun i => Or.inl ⟨(pres k).left i,(pres k).right i⟩⟩,fun _ _ => rfl,?_,?_⟩
  · exact shape.imp_left fun h => ⟨thin_of_shores sep (fun i _ j _ => h.1 i j),h.2⟩
  · rintro i ⟨_|_,k⟩
    · let j := (slot tr x i)⁻¹*k
      exact ⟨j,.inl (Prod.ext rfl ((slot_translate tr x i j).trans (mul_inv_cancel_left _ _)))⟩
    let j := (slot tr y i)⁻¹*k
    exact ⟨j,.inr (Prod.ext rfl ((slot_translate tr y i j).trans (mul_inv_cancel_left _ _)))⟩
  intro b i
  simp_rw [hit_slot]
  exact same_hit _ _

lemma trellis (count : Nat.card S = 4) (one : Function.Injective (offset tr x y)) :
    Panels (byK (K:=K)) (fun v => v.1) (lane tr x false) (lane tr y true) := by
  exact trellis_from_shape tr x y (Or.inl ⟨coordinates_unique tr x y one,
    lane_degree tr x y count⟩)

lemma byK_moves : Moves (byK (G:=G) (S:=S) (K:=K)) := by
  intro k j v
  obtain ⟨g,hg⟩ := pt_covers v
  have t := translate_hit (k*j : K).val (v:=v) (x:=g) hg
  have e := translate_hit j.val (translate_hit k.val (v:=v) (x:=g) hg)
  change point v.1 (g*k.val*j.val) = _ at e
  rw [mul_assoc] at e
  exact Eq.trans (Eq.symm t) e

lemma byK_share (k : K) (u v : Vertex G S) :
    (∃ z, hit (byK k u) z ∧ hit (byK k v) z) ↔ ∃ z, hit u z ∧ hit v z := by
  constructor
  · rintro ⟨z,a,b⟩
    have e (i : Vertex G S) (h : hit (byK k i) z) : hit i (z*k.val⁻¹) := by
      apply translate_injective k.val
      have t := translate_hit k.val (v:=point i.1 (z*k.val⁻¹)) (x:=z*k.val⁻¹) rfl
      change point i.1 (z*k.val⁻¹*k.val) = _ at t
      rw [inv_mul_cancel_right] at t
      exact Eq.trans t.symm h
    exact ⟨_,e u a,e v b⟩
  rintro ⟨z,a,b⟩
  exact ⟨_,translate_hit _ a,translate_hit _ b⟩

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

open Gillibert.Core Gillibert.Clique OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y : G)


variable [Finite G]

lemma lane_weave [Fintype (Vertex G S)] (hc : (gGraph G S).Connected)
    (p : Panels (byK (K:=K)) (fun v => v.1) (lane tr x false) (lane tr y true)) :
    Weave (byK (K:=K)) (mark (lane tr x false) (lane tr y true)) (fun v => v.1) hit := by
  refine ⟨byK_moves,?_,p.fixed,p.cover,p.have_all,byK_share,fun z i => same_hit i z,?_⟩
  · intro k
    obtain ⟨g,hg⟩ := p.per k
    exact ⟨_,markMove _ _ hg⟩
  intro f hf a b
  have : Nonempty (Vertex G S) := hc.nonempty
  obtain ⟨u,rfl⟩ := p.onto a
  obtain ⟨v,rfl⟩ := p.onto b
  have t := hc.preconnected u v
  rw [SimpleGraph.reachable_eq_reflTransGen] at t
  induction t with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨_,z,h₁,h₂⟩ := e
    exact ih.trans (hf z _ _ (hit_iff.mpr h₁) (hit_iff.mpr h₂))

/-- Any two layers with injective offsets suffice. No condition on their span. -/
theorem path_of_offsets (hc : (gGraph G S).Connected) (count : Nat.card S = 4)
    (one : Function.Injective (offset tr x y)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Nonempty (Vertex G S) := hc.nonempty
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite S
  have tags : 3 ≤ Fintype.card S := by rw [←Nat.card_eq_fintype_card,count]; decide
  have p := trellis tr x y count one
  exact p.path tags (lane_weave tr x y hc p) pt_covers (gGraph G S)
    (fun z i j a b => hit_adj _ i j ((hit_slot _ _ _ _ _).mp a) ((hit_slot _ _ _ _ _).mp b))
    hit_adj



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

open Gillibert.Core Gillibert.Clique OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y : G)


variable [Finite G] [Fintype (Vertex G S)]

def parcel {I : Type} (t : I → S) := (univ : Finset (Vertex G S)).filter fun v => ∃ i, v.1 = t i

@[simp] lemma mem_parcel {I : Type} {t : I → S} {v : Vertex G S} :
    v ∈ parcel t ↔ ∃ i, v.1 = t i := by simp [parcel]

lemma bundle_degree {I : Type} [Fintype I] (t : I → S) (inj : Function.Injective t)
    (b : Bool × K) :
    Fintype.card I ≤ (atSite (lane tr x false) (lane tr y true)
      (parcel t) b).card := by
  let z := (if b.1 then y else x) * b.2
  let p : I → Vertex G S := fun i => point (t i) z
  have one : Function.Injective p := fun _ _ e => inj (congrArg Sigma.fst e)
  rw [← card_univ,← card_image_of_injective _ one]
  apply card_le_card
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_atSite.mpr ⟨mem_parcel.mpr ⟨i,rfl⟩,(hit_slot _ _ _ _ _).mpr rfl⟩

lemma trellis_extra (count : 5 ≤ Nat.card S)
    (t : Fin 4 → S) (one : Function.Injective (offset tr x y ∘ t)) :
    Panels (byK (K:=K)) (fun v => v.1) (lane tr x false) (lane tr y true) := by
  have inj : Function.Injective t := fun _ _ e => one (congrArg (offset tr x y) e)
  apply trellis_from_shape
  right
  refine ⟨⟨parcel t,⟨fun i e => Bool.false_ne_true (congrArg Prod.fst e),
    thin_of_shores ⟨Prod.fst,fun _ => rfl,fun _ => rfl⟩ ?_,fun b => by simpa only [Fintype.card_fin] using bundle_degree tr x y t inj b⟩⟩,?_⟩
  · intro i hi j hj hl hr
    obtain ⟨a,ha⟩ := mem_parcel.mp hi
    obtain ⟨b,hb⟩ := mem_parcel.mp hj
    have le : slot tr x i = slot tr x j := congrArg Prod.snd hl
    have re : slot tr y i = slot tr y j := congrArg Prod.snd hr
    rw [read tr x y i,read tr x y j,le,ha,hb] at re
    have d := one (show (offset tr x y ∘ t) a = (offset tr x y ∘ t) b from mul_right_cancel re)
    calc
      i = point i.1 (x*slot tr x i) := (slot_hit tr x i).symm
      _ = point j.1 (x*slot tr x j) := by rw [le,ha,d,hb]
      _ = j := slot_hit tr x j
  intro b
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at count
  exact count.trans ((bundle_degree tr x y id Function.injective_id b).trans
    (card_le_card (fun i hi => (mem_sites _ _).mpr (mem_atSite.mp hi).2)))

omit [Fintype (Vertex G S)] in
/-- Four distinct offsets suffice for any number of tags. -/
theorem path_four_distinct (hc : (gGraph G S).Connected)
    (t : Fin 4 → S) (one : Function.Injective (offset tr x y ∘ t)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have : Nonempty (Vertex G S) := hc.nonempty
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite S
  have inj : Function.Injective t := fun _ _ e => one (congrArg (offset tr x y) e)
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at size
  by_cases e : Fintype.card S = 4
  · have sur := (Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,by simp [e]⟩
    apply path_of_offsets tr x y hc (by rw [Nat.card_eq_fintype_card,e])
    intro u v eq
    obtain ⟨i,rfl⟩ := sur.2 u
    obtain ⟨j,rfl⟩ := sur.2 v
    exact congrArg t (one (show (offset tr x y ∘ t) i = (offset tr x y ∘ t) j from eq))
  have p := trellis_extra tr x y (by rw [Nat.card_eq_fintype_card]; omega) t one
  exact p.path (by omega) (lane_weave tr x y hc p) pt_covers (gGraph G S)
    (fun z i j a b => hit_adj _ i j ((hit_slot _ _ _ _ _).mp a) ((hit_slot _ _ _ _ _).mp b))
    hit_adj



end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

open Gillibert.Core Gillibert.Clique OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y : G)
open Cover

include tr in
lemma coset_bijective (s : S) :
    Function.Bijective (fun g : Subgroup.zpowers (s:G) => (g.val : G ⧸ K)) := by
  constructor
  · intro a b h
    have e : a.val⁻¹*b.val ∈ K := QuotientGroup.eq.mp h
    have p : point s 1 = point s (a.val⁻¹*b.val) := by
      rw [pt_eq,inv_one,mul_one]
      exact (Subgroup.zpowers (s:G)).mul_mem
        ((Subgroup.zpowers (s:G)).inv_mem a.property) b.property
    exact Subtype.ext (inv_mul_eq_one.mp (tr.unique s K.one_mem e p).symm)
  intro x
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,ha,b,hb,rfl⟩ := transversal_mul tr s z
  exact ⟨⟨a,ha⟩,(QuotientGroup.mk_mul_of_mem _ hb).symm⟩

include tr in
lemma coset_wheel [Fintype (G ⧸ K)] (s : S) :
    Wheel (Subgroup.zpowers (s:G)) (G ⧸ K) := by
  have b := coset_bijective tr s
  refine ⟨inferInstance,(Nat.card_congr (Equiv.ofBijective _ b)).trans Nat.card_eq_fintype_card,?_⟩
  intro u a c ha hc e
  obtain ⟨z,hz⟩ := b.2 u
  change (z.val : G ⧸ K) = u at hz
  subst u
  have g : a*z.val = c*z.val := congrArg Subtype.val
    (@b.1 ⟨_,(Subgroup.zpowers (s:G)).mul_mem ha z.property⟩
      ⟨_,(Subgroup.zpowers (s:G)).mul_mem hc z.property⟩ e)
  exact mul_right_cancel g

lemma off_point (s : S) (k : K) (e : offset tr x y s = k) :
    y*k*x⁻¹ ∈ Subgroup.zpowers (s:G) := by
  have p := (slot_eq tr y (point s x) k).mp e
  exact (pt_eq s _ _).mp (Eq.symm p)

lemma off_share [Finite G] [Fintype (G ⧸ K)] {a b : S} (e : offset tr x y a = offset tr x y b) :
    (y : G ⧸ K) ∈ block (Subgroup.zpowers (a:G) ⊓ Subgroup.zpowers (b:G)) (x : G ⧸ K) := by
  let k := offset tr x y b
  refine mem_block.mpr ⟨y*k*x⁻¹,⟨off_point tr x y a k e,off_point tr x y b k rfl⟩,?_⟩
  change ((y*k*x⁻¹*x : G) : G ⧸ K) = _
  rw [inv_mul_cancel_right]
  exact QuotientGroup.mk_mul_of_mem y k.property

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence
open Finset Mosaic Gillibert.Relief
open scoped Classical
noncomputable section

open Gillibert.Core Gillibert.Clique OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}
variable (tr : Transversal S K) (x y : G)
open Cover
variable [Finite G]

include tr in
lemma four_layers (t : Fin 4 → S) (one : Function.Injective t)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) :
    ∃ x y, Function.Injective (offset tr x y ∘ t) := by
  let _ := Fintype.ofFinite (G ⧸ K)
  obtain ⟨a,b,e⟩ := uncoupled (Ω:=G ⧸ K) (fun i => Subgroup.zpowers (t i : G))
    (inj.comp one) (fun i => coset_wheel tr _)
  obtain ⟨u,rfl⟩ := Quotient.exists_rep a
  obtain ⟨v,rfl⟩ := Quotient.exists_rep b
  refine ⟨u,v,?_⟩
  intro i j h
  exact by_contra fun hn => e _ _ hn (off_share tr u v (a:=t i) (b:=t j) h)

include tr in
/-- The common subgroup transversal theorem for four or more distinct directions. -/
theorem path_of_transversal (hc : (gGraph G S).Connected)
    (count : 4 ≤ Nat.card S)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite S
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,←Nat.card_eq_fintype_card]; exact count :
      Fintype.card (Fin 4) ≤ Fintype.card S)
  obtain ⟨u,v,h⟩ := four_layers tr t t.injective inj
  exact path_four_distinct tr u v hc t h



end
end Gillibert.Confluence
end

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro G grp fin S hc count inj comp
  obtain ⟨K,uniq⟩ := comp
  have tr : Core.Transversal S K := by
    constructor
    · intro s x
      obtain ⟨k,hk,_⟩ := uniq s x
      exact ⟨k,k.property,(pt_eq s _ _).mpr hk⟩
    · intro s x y hx hy e
      have ex : x*((⟨x,hx⟩ : K):G)⁻¹ ∈ Subgroup.zpowers (s:G) := by simp
      have ey : x*((⟨y,hy⟩ : K):G)⁻¹ ∈ Subgroup.zpowers (s:G) := (pt_eq s y x).mp e.symm
      exact congrArg Subtype.val ((uniq s x).unique ex ey)
  exact Confluence.path_of_transversal tr hc count inj

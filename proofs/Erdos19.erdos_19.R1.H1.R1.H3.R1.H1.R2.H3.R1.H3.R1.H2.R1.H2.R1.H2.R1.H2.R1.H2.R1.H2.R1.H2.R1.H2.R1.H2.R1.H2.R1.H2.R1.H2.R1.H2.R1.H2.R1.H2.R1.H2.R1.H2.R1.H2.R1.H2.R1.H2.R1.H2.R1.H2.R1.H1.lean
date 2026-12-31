import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`D_b = 5` Wave `mdGp`)
via Upgraded Non-Uniform Hall-First (`color_G_hall_first_nonunif`) and
Generalized M-Dirac `G^(p)` (`color_G_mdirac_gP`). -/

/- Part 1: Galvin kernel engine,two-tier rank list-edge-coloring,and Hall matching helpers. -/
open Finset
open scoped Classical
namespace E19PairwiseBCollision
private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1=f.1∨e.2=f.2
private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e=>e.1=x)
private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e=>e.2=y)
private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e∈M,∀ f∈M,e≠f → ¬ adjacent e f
private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a∈S,f a∈T) :
    S.card ≤ T.card∧(S.card=T.card → ∀ b∈T,∃ a∈S,f a=b):=by
  classical
  have hsub : S.image f⊆T:=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hb
    exact hmap a ha
  have hc:=card_image_of_injOn hinj
  refine ⟨hc ▸ card_le_card hsub,?_⟩
  intro he b hb
  have heq : S.image f=T:=eq_of_subset_of_card_le hsub (by omega)
  exact mem_image.mp (heq.symm ▸ hb)
private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E⊆X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card=Y.card → ∀ y∈Y,(x,y)∈E):=by
  obtain ⟨hle,hall⟩:=card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h=>Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
    (fun a ha=>(mem_product.mp (hE (mem_filter.mp ha).1)).2)
  refine ⟨hle,fun hc y hy=>?_⟩
  obtain ⟨⟨v,w⟩,hp,hw⟩:=hall hc y hy
  obtain ⟨hp,hv⟩:=mem_filter.mp hp
  change v=x at hv;change w=y at hw
  simpa [hv,hw] using hp
private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E⊆X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card=X.card → ∀ x∈X,(x,y)∈E):=by
  obtain ⟨hle,hall⟩:=card_fiber (col E y) X Prod.fst
    (fun a ha b hb h=>Prod.ext h
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    (fun a ha=>(mem_product.mp (hE (mem_filter.mp ha).1)).1)
  refine ⟨hle,fun hc x hx=>?_⟩
  obtain ⟨⟨v,w⟩,hp,hv⟩:=hall hc x hx
  obtain ⟨hp,hw⟩:=mem_filter.mp hp
  change v=x at hv;change w=y at hw
  simpa [hv,hw] using hp
private theorem hall_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β)
    (hhall : ∀ A⊆S,A.card ≤ (A.biUnion N).card) :
    ∃ f : S → β,(∀ x : S,f x∈N x.1)∧Function.Injective f:=by
  classical
  have hcond : ∀ A : Finset S,A.card ≤ (A.biUnion fun x : S=>N x.1).card:=by
    intro A
    have himg : A.image Subtype.val⊆S:=fun x hx=>by
      obtain ⟨y,_,rfl⟩:=mem_image.mp hx;exact y.2
    have hcard : (A.image Subtype.val).card=A.card :=
      card_image_of_injective A Subtype.val_injective
    have hbi : (A.image Subtype.val).biUnion N=A.biUnion (fun x : S=>N x.1):=by
      ext b;simp only [mem_biUnion,mem_image]
      constructor
      · rintro ⟨a,⟨x,hxA,rfl⟩,hb⟩;exact ⟨x,hxA,hb⟩
      · rintro ⟨x,hxA,hb⟩;exact ⟨x.1,⟨x,hxA,rfl⟩,hb⟩
    rw [← hcard,← hbi]
    exact hhall (A.image Subtype.val) himg
  obtain ⟨f,hfinj,hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : S=>N x.1)).mp hcond
  exact ⟨f,hfmem,hfinj⟩
end E19PairwiseBCollision
/- Part 3A: Linear-space setup,assembly bridge,grid helpers,and reserved matching lemmas. -/
open Finset
open scoped Classical
namespace E19PairwiseBCollision
private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n):={e.1,e.2}
private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n):=Finset.univ \ B
private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e=>2 ≤ (e∩U_of B).card)
private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e=>pairOf e∈L)
private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a=>a.card=2)
private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a=>v∈a)
private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a=>(a∩B).Nonempty)
private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a=>y∈a∧(a∩B).Nonempty)).card
private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x=>(T_of F x).card=0)
private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x=>(T_of F x).card=1)
private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x=>(T_of F x).card=2)
private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y=>hitB_of F B y=0)
private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y=>hitB_of F B y=0∧(T_of F y).card=(U_of B).card - 1)
private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y∈U_of B↔y∉B:=by
  simp [U_of]
private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card=n:=by
  have h:=card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,Fintype.card_fin] at h
  exact h
private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a∈L) (hc : c∈L)
    {x y : Fin n} (hxy : x≠y) (hxa : x∈a) (hya : y∈a) (hxc : x∈c) (hyc : y∈c) :
    a=c:=by
  by_contra hne
  have hsub : ({x,y} : Finset (Fin n))⊆a∩c:=by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_inter.mpr (by constructor <;> assumption)
  have h1:=card_le_card hsub
  rw [card_pair hxy] at h1
  have h2:=hlin a ha c hc hne
  omega
private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a∈H2_of L B) : Disjoint a B:=by
  obtain ⟨haLU,hacard⟩:=mem_filter.mp ha
  have h2:=(mem_filter.mp haLU).2
  have hsub : a∩U_of B⊆a:=inter_subset_left
  have heq : a∩U_of B=a:=eq_of_subset_of_card_le hsub (by omega)
  refine disjoint_left.mpr fun x hxa hxB=>?_
  have:=mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB
private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a∩B).card + (a∩U_of B).card=a.card:=by
  have hun : (a∩B)∪(a∩U_of B)=a:=by
    ext x;simp only [mem_union,mem_inter,mem_U_iff];tauto
  have hdisj : Disjoint (a∩B) (a∩U_of B):=disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (mem_inter.mp h2).2 (mem_inter.mp h1).2
  rw [← card_union_of_disjoint hdisj,hun]
private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B∈L) (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (ha : a∈LU_of L B) : (a∩B).card ≤ 1:=by
  have haE:=(mem_filter.mp ha).1
  exact hlin a (mem_erase.mp haE).2 B hB (mem_erase.mp haE).1
private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L) (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    {y z : Fin n} (hy : y∈U_of B) (hz : z∈U_of B) (hyz : y≠z) :
    ({y,z} : Finset (Fin n))∈H2_of L B↔({y,z} : Finset (Fin n))∈L:=by
  constructor
  · intro h
    exact (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y,z} : Finset (Fin n))≠B:=fun h=>mem_U_iff.mp hy (h ▸ mem_insert_self y {z})
    have hinter : ({y,z} : Finset (Fin n))∩U_of B={y,z}:=by
      ext w;simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl);exact ⟨Or.inl rfl,hy⟩;exact ⟨Or.inr rfl,hz⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hL⟩,?_⟩,card_pair hyz⟩
    rw [hinter,card_pair hyz]
private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a∈L) {y z : Fin n} (hy : y∈U_of B) (hz : z∈U_of B) (hyz : y≠z)
    (hya : y∈a) (hza : z∈a) : a∈LU_of L B:=by
  have hne : a≠B:=fun h=>mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y,z} : Finset (Fin n))⊆a∩U_of B:=by
    intro w hw;simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hya,hy⟩
    · exact mem_inter.mpr ⟨hza,hz⟩
  have hc:=card_le_card hsub
  rw [card_pair hyz] at hc
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,haL⟩,hc⟩
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈U_of B) :
    (T_of (LU_of L B) y).sum (fun a=>(a∩U_of B).card - 1)=(U_of B).card - 1:=by
  let F:=LU_of L B
  let T:=T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a=>(a∩U_of B).erase y):=by
    intro a ha c hc hne
    refine disjoint_left.mpr fun w hwa hwc=>?_
    obtain ⟨hwy,hwai⟩:=mem_erase.mp hwa
    obtain ⟨_,hwci⟩:=mem_erase.mp hwc
    have haL:=(mem_erase.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    have hcL:=(mem_erase.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (mem_inter.mp hwai).1 (mem_filter.mp ha).2
      (mem_inter.mp hwci).1 (mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a=>(a∩U_of B).erase y)=(U_of B).erase y:=by
    ext w
    simp only [mem_biUnion,mem_erase,mem_inter]
    constructor
    · rintro ⟨a,_,hwy,_,hwU⟩;exact ⟨hwy,hwU⟩
    · rintro ⟨hwy,hwU⟩
      obtain ⟨a,haL,hwa,hya⟩:=hcov w y hwy
      have haF : a∈F:=mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a,mem_filter.mpr ⟨haF,hya⟩,hwy,hwa,hwU⟩
  have hcard:=card_biUnion hdisj
  rw [hbiu,card_erase_of_mem hy] at hcard
  rw [hcard]
  refine sum_congr rfl fun a ha=>?_
  have hya : y∈a∩U_of B:=mem_inter.mpr ⟨(mem_filter.mp ha).2,hy⟩
  exact (card_erase_of_mem hya).symm
private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1:=by
  have hsum:=sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _=>1) ≤ (T_of (LU_of L B) y).sum (fun a=>(a∩U_of B).card - 1) :=
    sum_le_sum fun a ha=>by
      have h2:=(mem_filter.mp (mem_filter.mp ha).1).2
      omega
  rw [sum_const,smul_eq_mul,mul_one,hsum] at hle
  exact hle
private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈U_of B) :
    (T_of (LU_of L B) y).card=(U_of B).card - 1 ↔
      ∀ a∈T_of (LU_of L B) y,(a∩U_of B).card=2:=by
  have hsum:=sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c∈T_of (LU_of L B) y,1 ≤ (c∩U_of B).card - 1:=fun c hc=>by
      have:=(mem_filter.mp (mem_filter.mp hc).1).2;omega
    have hlt : ¬ (2 ≤ (a∩U_of B).card - 1):=by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c=>(c∩U_of B).card - 1):=by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card:=(card_erase_of_mem ha).symm
          _=((T_of (LU_of L B) y).erase a).sum (fun _=>1):=by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c=>(c∩U_of B).card - 1) :=
              sum_le_sum fun c hc=>hge c (mem_of_mem_erase hc)
      have hadd:=Finset.add_sum_erase (T_of (LU_of L B) y) (fun c=>(c∩U_of B).card - 1) ha
      omega
    have h2a:=(mem_filter.mp (mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a=>(a∩U_of B).card - 1)=(T_of (LU_of L B) y).card:=by
      calc (T_of (LU_of L B) y).sum (fun a=>(a∩U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _=>1):=sum_congr rfl fun a ha=>by rw [hall a ha]
        _=(T_of (LU_of L B) y).card:=by simp
    omega
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card=(U_of B).card - 2) :
    ∃ a₀∈T_of (LU_of L B) y,(a₀∩U_of B).card=3 ∧
      ∀ a∈T_of (LU_of L B) y,a≠a₀ → (a∩U_of B).card=2:=by
  let T:=T_of (LU_of L B) y
  have hsum : T.sum (fun a=>(a∩U_of B).card - 1)=(U_of B).card - 1:=sum_T_card_sub_one hlin hcov hy
  have hT' : T.card=(U_of B).card - 2:=hT
  have hge : ∀ c∈T,1 ≤ (c∩U_of B).card - 1:=fun c hc=>by
    have:=(mem_filter.mp (mem_filter.mp hc).1).2;omega
  have hex : ∃ a₀∈T,3 ≤ (a₀∩U_of B).card:=by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a=>(a∩U_of B).card - 1)=T.card:=by
      calc T.sum (fun a=>(a∩U_of B).card - 1)
          = T.sum (fun _=>1):=sum_congr rfl fun a ha=>by
            have:=hall a ha;have:=hge a ha;omega
        _=T.card:=by simp
    omega
  obtain ⟨a₀,ha₀,h3⟩:=hex
  have hadd:=Finset.add_sum_erase T (fun c=>(c∩U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c=>(c∩U_of B).card - 1):=by
    calc T.card - 1=(T.erase a₀).card:=(card_erase_of_mem ha₀).symm
      _=(T.erase a₀).sum (fun _=>1):=by simp
      _ ≤ (T.erase a₀).sum (fun c=>(c∩U_of B).card - 1) :=
          sum_le_sum fun c hc=>hge c (mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card:=card_pos.mpr ⟨a₀,ha₀⟩
  have h3eq : (a₀∩U_of B).card=3:=by omega
  refine ⟨a₀,ha₀,h3eq,fun a ha hne=>?_⟩
  have ha_er : a∈T.erase a₀:=mem_erase.mpr ⟨hne,ha⟩
  have hadd2:=Finset.add_sum_erase (T.erase a₀) (fun c=>(c∩U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c=>(c∩U_of B).card - 1):=by
    calc (T.erase a₀).card - 1=((T.erase a₀).erase a).card:=(card_erase_of_mem ha_er).symm
      _=((T.erase a₀).erase a).sum (fun _=>1):=by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c=>(c∩U_of B).card - 1) :=
          sum_le_sum fun c hc=>hge c (mem_of_mem_erase (mem_of_mem_erase hc))
  have hce : (T.erase a₀).card=T.card - 1:=card_erase_of_mem ha₀
  have h2a:=(mem_filter.mp (mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card:=card_pos.mpr ⟨a,ha_er⟩
  omega
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L) (hsize : ∀ a∈L,2 ≤ a.card)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y=B.card:=by
  let F:=LU_of L B
  let G:=crossG L B
  let B_miss:=B.filter (fun x=>(x,y)∉G)
  let B_hit:=B.filter (fun x=>(x,y)∈G)
  have hpart:=card_filter_add_card_filter_not (s:=B) (fun x=>(x,y)∈G)
  have hcol_eq : (col G y).card=B_hit.card:=by
    have himg : B_hit.image (fun x=>(x,y))=col G y:=by
      ext e
      simp only [mem_image,mem_filter,B_hit,col]
      constructor
      · rintro ⟨x,⟨_,hG⟩,rfl⟩;exact ⟨hG,rfl⟩
      · rintro ⟨hG,hey⟩
        have hxB:=(mem_product.mp (mem_filter.mp hG).1).1
        exact ⟨e.1,⟨hxB,hey ▸ hG⟩,Prod.ext rfl hey.symm⟩
    rw [← himg,card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card=hitB_of F B y:=by
    let Fhit_y:=F.filter (fun a=>y∈a∧(a∩B).Nonempty)
    refine card_bij (fun x hx=>(hcov x y (fun h=>mem_U_iff.mp hy (h ▸ (mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB,hnG⟩:=mem_filter.mp hx
      have hxy : x≠y:=fun h=>mem_U_iff.mp hy (h ▸ hxB)
      have ha:=(hcov x y hxy).choose_spec
      set a:=(hcov x y hxy).choose
      have haB : a≠B:=fun h=>mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a∩U_of B).card:=by
        have hleB:=hlin a ha.1 B hB haB
        have hadd:=block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a∩B).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨ha.2.1,hxB⟩⟩
        have h1U : 1 ≤ (a∩U_of B).card:=card_pos.mpr ⟨y,mem_inter.mpr ⟨ha.2.2,hy⟩⟩
        by_contra hlt
        have hcB : (a∩B).card=1:=by omega
        have hcU : (a∩U_of B).card=1:=by omega
        have hpair : a=pairOf (x,y):=by
          have hs : pairOf (x,y)⊆a:=by
            intro w hw;simp only [pairOf,mem_insert,mem_singleton] at hw
            rcases hw with rfl | rfl;exact ha.2.1;exact ha.2.2
          exact (eq_of_subset_of_card_le hs (by rw [pairOf,card_pair hxy];omega)).symm
        exact hnG (mem_filter.mpr ⟨mem_product.mpr ⟨hxB,hy⟩,hpair ▸ ha.1⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨haB,ha.1⟩,h2U⟩,
        ha.2.2,⟨x,mem_inter.mpr ⟨ha.2.1,hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B:=(mem_filter.mp hx₁).1
      have hx₂B:=(mem_filter.mp hx₂).1
      have h1:=(hcov x₁ y (fun h=>mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2:=(hcov x₂ y (fun h=>mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a:=(hcov x₁ y (fun h=>mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a≠B:=fun h=>mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1:=hlin a h1.1 B hB haB
      have h1m : x₁∈a∩B:=mem_inter.mpr ⟨h1.2.1,hx₁B⟩
      have h2m : x₂∈a∩B:=mem_inter.mpr ⟨heq ▸ h2.2.1,hx₂B⟩
      exact card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF,hya,⟨x,hx⟩⟩:=mem_filter.mp ha
      obtain ⟨hxa,hxB⟩:=mem_inter.mp hx
      have hxy : x≠y:=fun h=>mem_U_iff.mp hy (h ▸ hxB)
      have haL:=(mem_erase.mp (mem_filter.mp haF).1).2
      have h2U:=(mem_filter.mp haF).2
      have hnG : (x,y)∉G:=by
        intro hG
        have hpL:=(mem_filter.mp hG).2
        have hpeq:=unique_block_of_two hlin haL hpL hxy hxa hya
          (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
        have hadd:=block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a∩B).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hxB⟩⟩
        have hacard : a.card=2:=by rw [hpeq,pairOf,card_pair hxy]
        omega
      refine ⟨x,mem_filter.mpr ⟨hxB,hnG⟩,?_⟩
      have hsp:=(hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq,← hmiss_eq]
  exact hpart
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {x : Fin n} (hx : x∈B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a=>(a∩U_of B).card)=(U_of B).card:=by
  let F:=LU_of L B
  let G:=crossG L B
  let U_hit:=(U_of B).filter (fun y=>(x,y)∈G)
  let U_miss:=(U_of B).filter (fun y=>(x,y)∉G)
  have hpart:=card_filter_add_card_filter_not (s:=U_of B) (fun y=>(x,y)∈G)
  have hrow_eq : (row G x).card=U_hit.card:=by
    have himg : U_hit.image (fun y=>(x,y))=row G x:=by
      ext e;simp only [mem_image,mem_filter,U_hit,row]
      constructor
      · rintro ⟨y,⟨_,hG⟩,rfl⟩;exact ⟨hG,rfl⟩
      · rintro ⟨hG,hex⟩
        have hyU:=(mem_product.mp (mem_filter.mp hG).1).2
        exact ⟨e.2,⟨hyU,hex ▸ hG⟩,Prod.ext hex.symm rfl⟩
    rw [← himg,card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a=>a∩U_of B):=by
    intro a ha c hc hne
    refine disjoint_left.mpr fun y hya hyc=>?_
    have hyU:=(mem_inter.mp hya).2
    have hxy : x≠y:=fun h=>mem_U_iff.mp hyU (h ▸ hx)
    have haL:=(mem_erase.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    have hcL:=(mem_erase.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (mem_filter.mp ha).2 (mem_inter.mp hya).1
      (mem_filter.mp hc).2 (mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a=>a∩U_of B)=U_miss:=by
    ext y
    simp only [mem_biUnion,mem_inter,mem_filter,U_miss]
    constructor
    · rintro ⟨a,haT,hya,hyU⟩
      have hxy : x≠y:=fun h=>mem_U_iff.mp hyU (h ▸ hx)
      have haF:=(mem_filter.mp haT).1
      have hxa:=(mem_filter.mp haT).2
      have haL:=(mem_erase.mp (mem_filter.mp haF).1).2
      have h2U:=(mem_filter.mp haF).2
      refine ⟨hyU,fun hG=>?_⟩
      have hpL:=(mem_filter.mp hG).2
      have hpeq:=unique_block_of_two hlin haL hpL hxy hxa hya
        (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
      have hadd:=block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a∩B).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hx⟩⟩
      have hacard : a.card=2:=by rw [hpeq,pairOf,card_pair hxy]
      omega
    · rintro ⟨hyU,hnG⟩
      have hxy : x≠y:=fun h=>mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a,haL,hxa,hya⟩:=hcov x y hxy
      have haB : a≠B:=fun h=>mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a∩U_of B).card:=by
        have hleB:=hlin a haL B hB haB
        have hadd:=block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a∩B).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hx⟩⟩
        have h1U : 1 ≤ (a∩U_of B).card:=card_pos.mpr ⟨y,mem_inter.mpr ⟨hya,hyU⟩⟩
        by_contra hlt
        have hpair : a=pairOf (x,y):=by
          have hs : pairOf (x,y)⊆a:=by
            intro w hw;simp only [pairOf,mem_insert,mem_singleton] at hw
            rcases hw with rfl | rfl;exact hxa;exact hya
          exact (eq_of_subset_of_card_le hs (by rw [pairOf,card_pair hxy];omega)).symm
        exact hnG (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hyU⟩,hpair ▸ haL⟩)
      exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨haB,haL⟩,h2U⟩,hxa⟩,hya,hyU⟩
  have hsum_eq : (T_of F x).sum (fun a=>(a∩U_of B).card)=U_miss.card:=by
    rw [← hbiu,card_biUnion hdisj]
  rw [hrow_eq,hsum_eq]
  exact hpart
private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {x : Fin n} (hx : x∈B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card:=by
  have h:=row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a=>(a∩U_of B).card):=by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _=>2):=by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a=>(a∩U_of B).card) :=
          sum_le_sum fun a ha=>(mem_filter.mp (mem_filter.mp ha).1).2
  omega
private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {x : Fin n} (hx : x∈B0_of (LU_of L B) B) {y : Fin n} (hy : y∈U_of B) :
    (x,y)∈crossG L B:=by
  obtain ⟨hxB,hx0⟩:=mem_filter.mp hx
  have h:=row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x=∅:=card_eq_zero.mp hx0
  rw [hTempty,sum_empty,add_zero] at h
  exact (row_bound (filter_subset _ _ : crossG L B⊆B ×ˢ U_of B) x).2 h y hy
private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B∈L) (hsize : ∀ a∈L,2 ≤ a.card)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    {y : Fin n} (hy : y∈D0_of (LU_of L B) B) {x : Fin n} (hx : x∈B) :
    (x,y)∈crossG L B:=by
  obtain ⟨hyU,hy0⟩:=mem_filter.mp hy
  have h:=col_crossG_card hB hsize hlin hcov hyU
  rw [hy0,add_zero] at h
  exact (col_bound (filter_subset _ _ : crossG L B⊆B ×ˢ U_of B) y).2 h x hx
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B):=by
  let F:=LU_of L B
  let Fh:=Fhit_of F B
  let U1:=U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a=>(a∩U1).card):=by
    calc 2 * Fh.card=Fh.sum (fun _=>2):=by simp [mul_comm]
      _ ≤ Fh.sum (fun a=>(a∩U1).card):=sum_le_sum fun a ha=>by
        obtain ⟨haF,haB⟩:=mem_filter.mp ha
        have hsub : a∩U_of B⊆a∩U1:=by
          intro y hy
          obtain ⟨hya,hyU⟩:=mem_inter.mp hy
          refine mem_inter.mpr ⟨hya,mem_sdiff.mpr ⟨hyU,fun hyD=>?_⟩⟩
          have h0:=(mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y:=card_pos.mpr ⟨a,mem_filter.mpr ⟨haF,hya,haB⟩⟩
          omega
        exact (mem_filter.mp haF).2.trans (card_le_card hsub)
  have h2 : Fh.sum (fun a=>(a∩U1).card)=U1.sum (hitB_of F B):=by
    have lhs : Fh.sum (fun a=>(a∩U1).card)=((Fh ×ˢ U1).filter (fun p=>p.2∈p.1)).card:=by
      rw [card_eq_sum_ones,sum_filter,sum_product]
      refine sum_congr rfl fun a _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1;ext y;simp [mem_inter,and_comm]
    have rhs : U1.sum (hitB_of F B)=((U1 ×ˢ Fh).filter (fun p=>p.1∈p.2)).card:=by
      rw [card_eq_sum_ones,sum_filter,sum_product]
      refine sum_congr rfl fun y _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      unfold hitB_of;congr 1;ext a;simp only [Fh,Fhit_of,mem_filter];tauto
    rw [lhs,rhs]
    refine card_bij (fun p _=>(p.2,p.1))
      (fun p hp=>by
        obtain ⟨hpP,hmem⟩:=mem_filter.mp hp
        obtain ⟨h1,h2⟩:=mem_product.mp hpP
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hmem⟩)
      (fun p1 _ p2 _ h=>Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq=>by
        obtain ⟨hqP,hmem⟩:=mem_filter.mp hq
        obtain ⟨h1,h2⟩:=mem_product.mp hqP
        exact ⟨(q.2,q.1),mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hmem⟩,rfl⟩)
  exact h1.trans (le_of_eq h2)
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B∈L)
    (hsize : ∀ a∈L,2 ≤ a.card)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M⊆LU_of L B)
    (hMd : ∀ a∈M,Disjoint a B)
    (hMM : ∀ a∈M,∀ c∈M,a≠c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a∈LU_of L B \ M,∀ c∈LU_of L B \ M,a≠c → (a∩c).Nonempty → d a≠d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e∈crossG L B,
      cG e∉((LU_of L B \ M).filter (fun a=>e.1∈a)).image d ∪
             ((LU_of L B \ M).filter (fun a=>e.2∈a)).image d)
    (hcG : ∀ e∈crossG L B,∀ f∈crossG L B,e≠f → adjacent e f → cG e≠cG f) :
    ∃ c : L → Fin n,∀ A C : L,A≠C → (A.val∩C.val).Nonempty → c A≠c C:=by
  let U:=U_of B
  let F:=LU_of L B
  let G:=crossG L B
  have hxy : ∀ {x y : Fin n},x∈B → y∈U → x≠y:=fun hx hy h=>mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x∈B,∀ y∈U,pairOf (x,y)∉F:=by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x,y)∩U).card:=(mem_filter.mp h).2
    have hsub : pairOf (x,y)∩U⊆{y}:=by
      intro w hw
      obtain ⟨hwp,hwU⟩:=mem_inter.mp hw
      simp only [pairOf,mem_insert,mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact mem_singleton_self _
    have:=card_le_card hsub
    rw [card_singleton] at this
    omega
  have hpairB : ∀ e∈G,pairOf e≠B:=by
    intro e he h
    have hyU:=(mem_product.mp (mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ mem_insert_of_mem (mem_singleton_self e.2))
  have hpairInj : ∀ e∈G,∀ f∈G,pairOf e=pairOf f → e=f:=by
    intro e he f hf h
    have he':=mem_product.mp (mem_filter.mp he).1
    have hf':=mem_product.mp (mem_filter.mp hf).1
    have h₁ : e.1∈pairOf f:=h ▸ mem_insert_self _ _
    have h₂ : e.2∈pairOf f:=h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [pairOf,mem_insert,mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a∈L,a≠B → a∉F → ∃ e∈G,a=pairOf e:=by
    intro a ha hab haF
    have hcB:=hlin a ha B hB hab
    have hcU : (a∩U).card ≤ 1:=by
      by_contra h
      exact haF (mem_filter.mpr ⟨mem_erase.mpr ⟨hab,ha⟩,by change 2 ≤ (a∩U).card;omega⟩)
    have hadd : (a∩B).card + (a∩U).card=a.card:=block_inter_B_add_inter_U B a
    have hs:=hsize a ha
    obtain ⟨x,hx⟩:=card_eq_one.mp (show (a∩B).card=1 by omega)
    obtain ⟨y,hy⟩:=card_eq_one.mp (show (a∩U).card=1 by omega)
    have hxB:=(mem_inter.mp (hx.symm ▸ mem_singleton_self x)).2
    have hyU:=(mem_inter.mp (hy.symm ▸ mem_singleton_self y)).2
    have hxa:=(mem_inter.mp (hx.symm ▸ mem_singleton_self x)).1
    have hya:=(mem_inter.mp (hy.symm ▸ mem_singleton_self y)).1
    have hPair : a=pairOf (x,y):=by
      have hsub : pairOf (x,y)⊆a:=by
        intro w hw;simp only [pairOf,mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl;exact hxa;exact hya
      exact (eq_of_subset_of_card_le hsub (by rw [pairOf,card_pair (hxy hxB hyU)];omega)).symm
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hxB,hyU⟩,hPair ▸ ha⟩,hPair⟩
  let zero : Fin n:=⟨0,hn⟩
  let lift (a : Fin (n - 1)) : Fin n:=⟨a.val + 1,by have:=a.isLt;omega⟩
  have hLift : Function.Injective lift:=fun a b h=>Fin.ext (by
    have hv:=congrArg Fin.val h;change a.val + 1=b.val + 1 at hv;omega)
  have hLiftZero : ∀ a,lift a≠zero:=fun a h=>by
    have hv:=congrArg Fin.val h;change a.val + 1=0 at hv;omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a=B∨a∈M then zero
    else if a∈F then lift (d a)
    else if h : ∃ e∈G,a=pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a,a=B∨a∈M → color a=zero:=fun a h=>by simp [color,h]
  have hcolorF : ∀ a∈F \ M,color a=lift (d a):=by
    intro a ha
    obtain ⟨haF,haM⟩:=mem_sdiff.mp ha
    have haB : a≠B:=(mem_erase.mp (mem_filter.mp haF).1).1
    simp [color,haB,haM,haF]
  have hcolorG : ∀ e∈G,color (pairOf e)=lift (cG e):=by
    intro e he
    have he':=mem_product.mp (mem_filter.mp he).1
    have hnF:=hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e=B∨pairOf e∈M):=fun h=>h.elim (hpairB e he) (fun h=>hnF (hMF h))
    have hex : ∃ f∈G,pairOf e=pairOf f:=⟨e,he,rfl⟩
    have hh:=hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0,if_neg hnF,dif_pos hex,← hh]
  have hkind : ∀ a∈L,(a=B∨a∈M)∨a∈F \ M∨∃ e∈G,a=pairOf e:=by
    intro a ha
    by_cases h : a=B∨a∈M
    · exact Or.inl h
    · by_cases hf : a∈F
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hf,fun hm=>h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb=>h (Or.inl hb)) hf))
  have hmix : ∀ a∈F \ M,∀ e∈G,(a∩pairOf e).Nonempty → color a≠color (pairOf e):=by
    intro a ha e he hmeet h
    rw [hcolorF a ha,hcolorG e he] at h
    have hh:=hLift h
    obtain ⟨w,hw⟩:=hmeet
    obtain ⟨hwa,hwe⟩:=mem_inter.mp hw
    simp only [pairOf,mem_insert,mem_singleton] at hwe
    have hu' : d a∈((F \ M).filter (fun c=>e.1∈c)).image d ∪
        ((F \ M).filter (fun c=>e.2∈c)).image d:=by
      rcases hwe with hwe | hwe
      · exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwe ▸ hwa⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwe ▸ hwa⟩,rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a=>color a.1,?_⟩
  intro a c hac hmeet hcol
  have hne : a.1≠c.1:=fun h=>hac (Subtype.ext h)
  change color a.1=color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e,he,hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f,hf,hcf⟩
  · have hdisj : Disjoint a.1 c.1:=by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha,hcolorF _ hc] at hcol;exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha,hcf,hcolorG _ hf] at hcol;exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha,hcolor0 _ hc] at hcol;exact hLiftZero _ hcol
  · rw [hcolorF _ ha,hcolorF _ hc] at hcol;exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae,hcolorG _ he,hcolor0 _ hc] at hcol;exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [inter_comm,← hae];exact hmeet) (by rw [← hae];exact hcol.symm)
  · rw [hae,hcf,hcolorG _ he,hcolorG _ hf] at hcol
    have hpne : e≠f:=fun h=>hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w,hw⟩:=hmeet
    obtain ⟨hw₁,hw₂⟩:=mem_inter.mp hw
    rw [hae] at hw₁;rw [hcf] at hw₂
    simp only [pairOf,mem_insert,mem_singleton] at hw₁ hw₂
    have h₁:=mem_product.mp (mem_filter.mp he).1
    have h₂:=mem_product.mp (mem_filter.mp hf).1
    have hadj : adjacent e f:=by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)
private def Vcov {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n):=M.biUnion id
private lemma mem_Vcov_iff {n : ℕ} {M : Finset (Finset (Fin n))} {v : Fin n} :
    v∈Vcov M↔∃ a∈M,v∈a:=by
  simp [Vcov]
private lemma card_Vcov_two {n : ℕ} {M : Finset (Finset (Fin n))}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h2 : ∀ e∈M,e.card=2) :
    (Vcov M).card=2 * M.card:=by
  rw [Vcov,card_biUnion hpd]
  calc M.sum (fun e=>e.card)=M.sum (fun _=>2):=sum_congr rfl h2
    _=2 * M.card:=by simp [mul_comm]
private lemma matching_insert_pair {n : ℕ} {M : Finset (Finset (Fin n))} {u v : Fin n}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hu : u∉Vcov M) (hv : v∉Vcov M) :
    ((insert ({u,v} : Finset (Fin n)) M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id:=by
  intro a ha b hb hne
  have hdisj_new : ∀ c∈M,Disjoint ({u,v} : Finset (Fin n)) c:=fun c hc =>
    disjoint_left.mpr fun w hw hwc=>by
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu (mem_Vcov_iff.mpr ⟨c,hc,hwc⟩)
      · exact hv (mem_Vcov_iff.mpr ⟨c,hc,hwc⟩)
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact hdisj_new b hb'
  · exact (hdisj_new a ha').symm
  · exact hpd ha' hb' hne
private lemma pair_eq_of_card_two {n : ℕ} {e : Finset (Fin n)} (h2 : e.card=2) :
    ∃ a b : Fin n,a≠b∧e={a,b}:=card_eq_two.mp h2
end E19PairwiseBCollision
/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`,`kernel₂`,`color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀∪B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/
open Finset
open scoped Classical
namespace E19H2R1H1
open E19PairwiseBCollision
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1=f.1∧r₁ f < r₁ e)∨(e.2=f.2∧r₂ f < r₂ e)
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e∈E,∀ f∈E,e≠f → e.1=f.1 → r₁ e≠r₁ f)
    (hr₂ : ∀ e∈E,∀ f∈E,e≠f → e.2=f.2 → r₂ e≠r₂ f) :
    ∀ T⊆E,∃ K⊆T,
      (∀ e∈K,∀ f∈K,e≠f → ¬ adjacent e f) ∧
      (∀ e∈T,e∉K → ∃ f∈K,directs₂ r₁ r₂ e f):=by
  classical
  have aux : ∀ m : ℕ,∀ T⊆E,T.card ≤ m → ∃ K⊆T,
      (∀ e∈K,∀ f∈K,e≠f → ¬ adjacent e f) ∧
      (∀ e∈T,e∉K → ∃ f∈K,directs₂ r₁ r₂ e f):=by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T=∅:=card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅,by simp,by simp,by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A:=T.filter (fun e=>∀ f∈T,f.1=e.1 → r₁ e ≤ r₁ f)
      have hA : A⊆T:=filter_subset _ _
      by_cases hbad : ∃ e∈A,∃ f∈T,f.2=e.2∧r₂ e < r₂ f
      · obtain ⟨e,he,f,hf,hfe,hlt⟩:=hbad
        have hef : e≠f:=fun h=>by rw [h] at hlt;omega
        have hcard : (T.erase f).card ≤ m:=by
          have:=card_erase_add_one hf
          omega
        obtain ⟨K,hK,hki,hkd⟩ :=
          ih (T.erase f) ((erase_subset _ _).trans hTE) hcard
        refine ⟨K,hK.trans (erase_subset _ _),hki,?_⟩
        intro g hg hgK
        by_cases hgf : g=f
        · subst g
          by_cases heK : e∈K
          · exact ⟨e,heK,Or.inr ⟨hfe,hlt⟩⟩
          · obtain ⟨u,hu,hd⟩:=hkd e (mem_erase.mpr ⟨hef,hA he⟩) heK
            rcases hd with ⟨h,h'⟩ | ⟨h,h'⟩
            · have hh:=(mem_filter.mp he).2 u
                (erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u,hu,Or.inr ⟨hfe.trans h,h'.trans hlt⟩⟩
        · exact hkd g (mem_erase.mpr ⟨hgf,hg⟩) hgK
      · refine ⟨A,hA,?_,?_⟩
        · intro e he f hf hne hadj
          rcases hadj with h | h
          · have hdiff:=hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
            have h₁:=(mem_filter.mp he).2 f (hA hf) h.symm
            have h₂:=(mem_filter.mp hf).2 e (hA he) h
            omega
          · have hdiff:=hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
            rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨e,he,f,hA hf,h.symm,hlt⟩
            · exact hbad ⟨f,hf,e,hA he,h,hlt⟩
        · intro e he heA
          let S:=T.filter (fun f=>f.1=e.1)
          have heS : e∈S:=mem_filter.mpr ⟨he,rfl⟩
          obtain ⟨f,hf,hmin⟩:=Finset.exists_min_image S r₁ ⟨e,heS⟩
          obtain ⟨hfT,hfe⟩:=mem_filter.mp hf
          have hfA : f∈A:=mem_filter.mpr ⟨hfT,fun g hg hgf =>
            hmin g (mem_filter.mpr ⟨hg,hgf.trans hfe⟩)⟩
          have hne : e≠f:=fun h=>heA (h.symm ▸ hfA)
          have hdiff:=hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
          exact ⟨f,hfA,Or.inl ⟨hfe.symm,lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e∈E,∀ f∈E,e≠f → e.1=f.1 → r₁ e≠r₁ f)
    (hr₂ : ∀ e∈E,∀ f∈E,e≠f → e.2=f.2 → r₂ e≠r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e∈E,(E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ,(∀ e∈E,c e∈lists e) ∧
      ∀ e∈E,∀ f∈E,e≠f → adjacent e f → c e≠c f:=by
  classical
  have aux : ∀ m : ℕ,∀ T⊆E,T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e∈T,(T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ,(∀ e∈T,c e∈ls e) ∧
        ∀ e∈T,∀ f∈T,e≠f → adjacent e f → c e≠c f:=by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T=∅:=card_eq_zero.mp (by omega)
      exact ⟨fun _=>defaultColor,by simp [ht],by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e,he⟩:=ht
        obtain ⟨a,ha⟩:=card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W:=T.filter (fun f=>a∈ls f)
        have heW : e∈W:=mem_filter.mpr ⟨he,ha⟩
        obtain ⟨K,hKW,hki,hkd⟩:=kernel₂ E r₁ r₂ hr₁ hr₂ W
          ((filter_subset _ _).trans hTE)
        have hKT : K⊆T:=hKW.trans (filter_subset _ _)
        have hKpos : 0 < K.card:=by
          by_cases heK : e∈K
          · exact card_pos.mpr ⟨e,heK⟩
          · obtain ⟨f,hf,_⟩:=hkd e heW heK
            exact card_pos.mpr ⟨f,hf⟩
        let R:=T \ K
        have hR : R⊆T:=sdiff_subset
        have hRc : R.card ≤ m:=by
          have hh : R.card + K.card=T.card:=card_sdiff_add_card_eq_card hKT
          omega
        let ls' : α × β → Finset γ:=fun f=>(ls f).erase a
        have hRls : ∀ f∈R,(R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card:=by
          intro f hfR
          have hfT : f∈T:=hR hfR
          have hfK : f∉K:=(mem_sdiff.mp hfR).2
          have hfbound:=hs f hfT
          by_cases ha_in : a∈ls f
          · have hfW : f∈W:=mem_filter.mpr ⟨hfT,ha_in⟩
            obtain ⟨g,hgK,hdir⟩:=hkd f hfW hfK
            have hgT : g∈T:=hKT hgK
            have hg_in_Tfilt : g∈T.filter (directs₂ r₁ r₂ f):=mem_filter.mpr ⟨hgT,hdir⟩
            have hsub : R.filter (directs₂ r₁ r₂ f)⊆(T.filter (directs₂ r₁ r₂ f)).erase g:=by
              intro u hu
              obtain ⟨huR,hud⟩:=mem_filter.mp hu
              refine mem_erase.mpr ⟨fun hug=>(mem_sdiff.mp huR).2 (hug ▸ hgK),
                mem_filter.mpr ⟨hR huR,hud⟩⟩
            have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
              card_le_card hsub
            have hc2:=card_erase_add_one hg_in_Tfilt
            have hc3:=card_erase_add_one ha_in
            dsimp only [ls'];omega
          · have hsub : R.filter (directs₂ r₁ r₂ f)⊆T.filter (directs₂ r₁ r₂ f) :=
              filter_subset_filter _ hR
            have hc1:=card_le_card hsub
            have hc2 : (ls' f).card=(ls f).card:=by
              dsimp only [ls'];rw [erase_eq_of_notMem ha_in]
            omega
        obtain ⟨cR,hcR_mem,hcR_prop⟩:=ih R (hR.trans hTE) hRc ls' hRls
        let c : α × β → γ:=fun f=>if f∈K then a else cR f
        refine ⟨c,?_,?_⟩
        · intro f hfT
          by_cases hfK : f∈K
          · dsimp only [c];rw [if_pos hfK];exact (mem_filter.mp (hKW hfK)).2
          · dsimp only [c];rw [if_neg hfK]
            exact mem_of_mem_erase (hcR_mem f (mem_sdiff.mpr ⟨hfT,hfK⟩))
        · intro f₁ hf₁ f₂ hf₂ hne hadj
          by_cases h1 : f₁∈K <;> by_cases h2 : f₂∈K
          · exact (hki f₁ h1 f₂ h2 hne hadj).elim
          · dsimp only [c];rw [if_pos h1,if_neg h2]
            have hmem:=hcR_mem f₂ (mem_sdiff.mpr ⟨hf₂,h2⟩)
            exact (mem_erase.mp hmem).1.symm
          · dsimp only [c];rw [if_neg h1,if_pos h2]
            have hmem:=hcR_mem f₁ (mem_sdiff.mpr ⟨hf₁,h1⟩)
            exact (mem_erase.mp hmem).1
          · dsimp only [c];rw [if_neg h1,if_neg h2]
            exact hcR_prop f₁ (mem_sdiff.mpr ⟨hf₁,h1⟩) f₂ (mem_sdiff.mpr ⟨hf₂,h2⟩) hne hadj
      · rw [not_nonempty_iff_eq_empty] at ht
        exact ⟨fun _=>defaultColor,by simp [ht],by simp [ht]⟩
  exact aux E.card E Subset.rfl le_rfl lists hl
private lemma greedy_match_into {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (P : Finset α) (Q : Finset β) (adj : α → β → Prop)
    (hdeg : ∀ p∈P,P.card ≤ (Q.filter (fun q=>adj p q)).card) :
    ∃ f : α → β,(∀ p∈P,f p∈Q∧adj p (f p))∧Set.InjOn f P:=by
  classical
  have aux : ∀ (S : Finset α),S⊆P →
      ∃ f : α → β,(∀ p∈S,f p∈Q∧adj p (f p))∧Set.InjOn f S:=by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      by_cases hQ : Q.Nonempty
      · obtain ⟨q0,_⟩:=hQ
        exact ⟨fun _=>q0,by simp,by simp⟩
      · rw [not_nonempty_iff_eq_empty] at hQ
        by_cases hP : P.Nonempty
        · obtain ⟨p0,hp0⟩:=hP
          have h:=hdeg p0 hp0
          rw [hQ,filter_empty,card_empty] at h
          have : 0 < P.card:=card_pos.mpr ⟨p0,hp0⟩
          omega
        · rw [not_nonempty_iff_eq_empty] at hP
          exact ⟨fun _=>Classical.arbitrary β,by simp,by simp⟩
    | @insert x s hx ih =>
      intro hsub
      have hsP : s⊆P:=(subset_insert x s).trans hsub
      obtain ⟨f,hf_mem,hf_inj⟩:=ih hsP
      have hxP : x∈P:=hsub (mem_insert_self x s)
      let used:=s.image f
      have hused_lt : used.card < (Q.filter (fun q=>adj x q)).card:=by
        have h1 : used.card ≤ s.card:=card_image_le
        have h2 : s.card + 1=(insert x s).card:=(card_insert_of_notMem hx).symm
        have h3 : (insert x s).card ≤ P.card:=card_le_card hsub
        have h4:=hdeg x hxP
        omega
      have hpos : 0 < ((Q.filter (fun q=>adj x q)) \ used).card:=by
        have h:=card_sdiff_add_card_inter (Q.filter (fun q=>adj x q)) used
        have hi : ((Q.filter (fun q=>adj x q))∩used).card ≤ used.card :=
          card_le_card inter_subset_right
        omega
      obtain ⟨q,hq⟩:=card_pos.mp hpos
      obtain ⟨hqF,hq_not⟩:=mem_sdiff.mp hq
      obtain ⟨hqQ,hq_adj⟩:=mem_filter.mp hqF
      refine ⟨fun p=>if p=x then q else f p,?_,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hps
        · simp [hqQ,hq_adj]
        · have hne : p≠x:=fun h=>hx (h ▸ hps)
          simp [hne,hf_mem p hps]
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp1 : p₁∈insert x s:=mem_coe.mp hp₁
        have hp2 : p₂∈insert x s:=mem_coe.mp hp₂
        rcases mem_insert.mp hp1 with h1eq | h1 <;>
        rcases mem_insert.mp hp2 with h2eq | h2
        · exact h1eq.trans h2eq.symm
        · have hne : p₂≠x:=fun h=>hx (h ▸ h2)
          rw [if_pos h1eq,if_neg hne] at heq
          exact (hq_not (mem_image.mpr ⟨p₂,h2,heq.symm⟩)).elim
        · have hne : p₁≠x:=fun h=>hx (h ▸ h1)
          rw [if_neg hne,if_pos h2eq] at heq
          exact (hq_not (mem_image.mpr ⟨p₁,h1,heq⟩)).elim
        · have hne1 : p₁≠x:=fun h=>hx (h ▸ h1)
          have hne2 : p₂≠x:=fun h=>hx (h ▸ h2)
          rw [if_neg hne1,if_neg hne2] at heq
          exact hf_inj (mem_coe.mpr h1) (mem_coe.mpr h2) heq
  exact aux P Subset.rfl
private lemma greedy_color_extra_blocks {n : ℕ}
    (F₀ : Finset (Finset (Fin n))) (d₀ : Finset (Fin n) → Fin (n - 1))
    (hd₀ : ∀ a∈F₀,∀ c∈F₀,a≠c → (a∩c).Nonempty → d₀ a≠d₀ c)
    (es : List (Finset (Fin n))) (hnd : es.Nodup) (hdisj : ∀ e∈es,e∉F₀)
    (hdeg : ∀ e∈es,(((F₀∪es.toFinset).erase e).filter (fun a=>(a∩e).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a∈F₀,d a=d₀ a) ∧
      (∀ a∈F₀∪es.toFinset,∀ c∈F₀∪es.toFinset,a≠c → (a∩c).Nonempty → d a≠d c):=by
  classical
  induction es with
  | nil =>
    exact ⟨d₀,fun _ _=>rfl,by simpa using hd₀⟩
  | cons e rest ih =>
    have hnd_r : rest.Nodup:=(List.nodup_cons.mp hnd).2
    have he_not_r : e∉rest:=(List.nodup_cons.mp hnd).1
    have hdisj_r : ∀ a∈rest,a∉F₀:=fun a ha=>hdisj a (List.mem_cons_of_mem e ha)
    have hsub_tot : F₀∪rest.toFinset⊆F₀∪(e :: rest).toFinset :=
      union_subset_union_right (fun a ha=>List.mem_toFinset.mpr
        (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hdeg_r : ∀ a∈rest,
        (((F₀∪rest.toFinset).erase a).filter (fun c=>(c∩a).Nonempty)).card < n - 1:=by
      intro a ha
      have h1:=hdeg a (List.mem_cons_of_mem e ha)
      have hsub : ((F₀∪rest.toFinset).erase a).filter (fun c=>(c∩a).Nonempty) ⊆
          ((F₀∪(e :: rest).toFinset).erase a).filter (fun c=>(c∩a).Nonempty) :=
        filter_subset_filter _ (erase_subset_erase a hsub_tot)
      exact lt_of_le_of_lt (card_le_card hsub) h1
    obtain ⟨d,hd_F0,hd_prop⟩:=ih hnd_r hdisj_r hdeg_r
    let neigh:=(F₀∪rest.toFinset).filter (fun a=>(a∩e).Nonempty)
    have hneigh_sub : neigh⊆((F₀∪(e :: rest).toFinset).erase e).filter (fun a=>(a∩e).Nonempty):=by
      intro a ha
      obtain ⟨haU,hmeet⟩:=mem_filter.mp ha
      have hae : a≠e:=fun h=>by
        rw [h] at haU
        rcases mem_union.mp haU with h1 | h2
        · exact hdisj e List.mem_cons_self h1
        · exact he_not_r (List.mem_toFinset.mp h2)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hae,hsub_tot haU⟩,hmeet⟩
    have hforb_lt : (neigh.image d).card < (Finset.univ : Finset (Fin (n - 1))).card:=by
      rw [card_univ,Fintype.card_fin]
      calc (neigh.image d).card ≤ neigh.card:=card_image_le
        _ ≤ (((F₀∪(e :: rest).toFinset).erase e).filter (fun a=>(a∩e).Nonempty)).card :=
            card_le_card hneigh_sub
        _ < n - 1:=hdeg e List.mem_cons_self
    obtain ⟨col,hcol_mem⟩:=card_pos.mp (by
      have h:=card_sdiff_add_card_eq_card (subset_univ (neigh.image d))
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ neigh.image d).card)
    have hcol_not : col∉neigh.image d:=(mem_sdiff.mp hcol_mem).2
    let d' (a : Finset (Fin n)) : Fin (n - 1):=if a=e then col else d a
    have he_not_F0 : e∉F₀:=hdisj e List.mem_cons_self
    refine ⟨d',?_,?_⟩
    · intro a ha
      have hae : a≠e:=fun h=>he_not_F0 (h ▸ ha)
      dsimp only [d'];rw [if_neg hae];exact hd_F0 a ha
    · intro a ha c hc hne hmeet
      have hunion_eq : F₀∪(e :: rest).toFinset=insert e (F₀∪rest.toFinset):=by
        ext z;simp only [mem_union,List.mem_toFinset,List.mem_cons,mem_insert]
        tauto
      rw [hunion_eq] at ha hc
      rcases mem_insert.mp ha with rfl | har <;>
      rcases mem_insert.mp hc with rfl | hcr
      · exact (hne rfl).elim
      · have hce : c≠a:=hne.symm
        dsimp only [d'];rw [if_pos rfl,if_neg hce]
        exact fun h=>hcol_not (mem_image.mpr
          ⟨c,mem_filter.mpr ⟨hcr,by rwa [inter_comm]⟩,h.symm⟩)
      · have hae : a≠c:=hne
        dsimp only [d'];rw [if_neg hae,if_pos rfl]
        exact fun h=>hcol_not (mem_image.mpr
          ⟨a,mem_filter.mpr ⟨har,hmeet⟩,h⟩)
      · have hae : a≠e:=fun h=>by
          rw [h] at har
          rcases mem_union.mp har with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        have hce : c≠e:=fun h=>by
          rw [h] at hcr
          rcases mem_union.mp hcr with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        dsimp only [d'];rw [if_neg hae,if_neg hce]
        exact hd_prop a har c hcr hne hmeet
private lemma nonunif_row_edge_coloring {n : ℕ}
    (B U_high : Finset (Fin n)) (H : Finset (Fin n × Fin n))
    (d : Fin n → ℕ) (b K L0 : ℕ)
    (hKL : K + L0 ≤ b)
    (hH_sub : ∀ e∈H,e.1∈B∧e.2∈U_high)
    (hdb : ∀ x∈B,d x ≤ K)
    (hrow : ∀ x∈B,(H.filter (fun e=>e.1=x)).card ≤ b - d x - L0)
    (hcol : ∀ y∈U_high,(H.filter (fun e=>e.2=y)).card ≤ b - K - L0) :
    ∃ c : Fin n × Fin n → ℕ,
      (∀ e∈H,c e < b - d e.1 - L0) ∧
      (∀ e∈H,∀ f∈H,e≠f → (e.1=f.1∨e.2=f.2) → c e≠c f):=by
  classical
  have hstep : ∀ j ≤ K,∃ (Hj : Finset (Fin n × Fin n)) (cj : Fin n × Fin n → ℕ),
      Hj⊆H ∧
      (∀ x∈B,(Hj.filter (fun e=>e.1=x)).card ≤ b - L0 - j) ∧
      (∀ e∈H \ Hj,b - L0 - j ≤ cj e∧cj e < b - d e.1 - L0) ∧
      (∀ e∈H \ Hj,∀ f∈H \ Hj,e≠f → (e.1=f.1∨e.2=f.2) → cj e≠cj f):=by
    intro j hjK
    induction j with
    | zero =>
      refine ⟨H,fun _=>0,subset_rfl,fun x hx=>?_,fun e he=>by simp at he,fun e he=>by simp at he⟩
      have:=hrow x hx;omega
    | succ j ih =>
      obtain ⟨Hj,cj,hHj_sub,hHj_row,hcj_rng,hcj_prop⟩:=ih (by omega)
      set Δj:=b - L0 - j
      have hΔj_pos : 1 ≤ Δj:=by dsimp only [Δj];omega
      set Aj:=B.filter (fun x=>(Hj.filter (fun e=>e.1=x)).card=Δj)
      let Nbr (x : Fin n) : Finset (Fin n):=(Hj.filter (fun e=>e.1=x)).image Prod.snd
      have hhall : ∀ S⊆Aj,S.card ≤ (S.biUnion Nbr).card:=by
        intro S hSA
        let NS:=S.biUnion Nbr
        let ES:=Hj.filter (fun e=>e.1∈S)
        have hES_lo : S.card * Δj ≤ ES.card:=by
          have hpart : ES.card=S.sum (fun x=>(Hj.filter (fun e=>e.1=x)).card):=by
            rw [← card_biUnion (fun x₁ _ x₂ _ hne=>disjoint_left.mpr fun e h1 h2 =>
              hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
            congr 1;ext e;simp only [ES,mem_filter,mem_biUnion]
            exact ⟨fun ⟨h1,h2⟩=>⟨e.1,h2,h1,rfl⟩,fun ⟨x,hx,h1,h2⟩=>⟨h1,h2 ▸ hx⟩⟩
          rw [hpart]
          calc S.card * Δj=S.sum (fun _=>Δj):=by rw [sum_const,smul_eq_mul]
            _ ≤ S.sum (fun x=>(Hj.filter (fun e=>e.1=x)).card) :=
              sum_le_sum fun x hx=>le_of_eq (mem_filter.mp (hSA hx)).2.symm
        have hES_sub : ES⊆NS.biUnion (fun y=>Hj.filter (fun e=>e.2=y)):=fun e he=>by
          obtain ⟨heHj,he1S⟩:=mem_filter.mp he
          have he2NS : e.2∈NS:=mem_biUnion.mpr ⟨e.1,he1S,mem_image.mpr ⟨e,mem_filter.mpr ⟨heHj,rfl⟩,rfl⟩⟩
          exact mem_biUnion.mpr ⟨e.2,he2NS,mem_filter.mpr ⟨heHj,rfl⟩⟩
        have hES_hi : ES.card ≤ NS.card * Δj:=by
          calc ES.card ≤ (NS.biUnion (fun y=>Hj.filter (fun e=>e.2=y))).card:=card_le_card hES_sub
            _ ≤ NS.sum (fun y=>(Hj.filter (fun e=>e.2=y)).card):=card_biUnion_le
            _ ≤ NS.sum (fun _=>Δj):=sum_le_sum fun y hy=>by
              obtain ⟨x,_,hyN⟩:=mem_biUnion.mp hy
              obtain ⟨e,he,rfl⟩:=mem_image.mp hyN
              have hyU:=(hH_sub e (hHj_sub (mem_filter.mp he).1)).2
              have h1 : (Hj.filter (fun f=>f.2=e.2)).card ≤ (H.filter (fun f=>f.2=e.2)).card :=
                card_le_card (filter_subset_filter _ hHj_sub)
              have h2:=hcol e.2 hyU
              dsimp only [Δj];omega
            _=NS.card * Δj:=by rw [sum_const,smul_eq_mul]
        exact Nat.le_of_mul_le_mul_right (hES_lo.trans hES_hi) (by omega)
      obtain ⟨fj,hfj_mem,hfj_inj⟩:=hall_inj Aj Nbr hhall
      let Mj : Finset (Fin n × Fin n):=Aj.attach.image (fun x=>(x.1,fj x))
      have hMj_sub : Mj⊆Hj:=fun e he=>by
        obtain ⟨x,_,rfl⟩:=mem_image.mp he
        obtain ⟨f,hf,hfe⟩:=mem_image.mp (hfj_mem x)
        obtain ⟨hfHj,hf1⟩:=mem_filter.mp hf
        have : f=(x.1,fj x):=Prod.ext hf1 hfe
        exact this ▸ hfHj
      have hMj_row : ∀ e∈Mj,∀ f∈Mj,e.1=f.1 → e=f:=by
        intro e he f hf h1
        obtain ⟨x,_,rfl⟩:=mem_image.mp he
        obtain ⟨y,_,rfl⟩:=mem_image.mp hf
        dsimp only at h1;have : x=y:=Subtype.ext h1;subst this;rfl
      have hMj_col : ∀ e∈Mj,∀ f∈Mj,e.2=f.2 → e=f:=by
        intro e he f hf h2
        obtain ⟨x,_,rfl⟩:=mem_image.mp he
        obtain ⟨y,_,rfl⟩:=mem_image.mp hf
        dsimp only at h2;have : x=y:=hfj_inj h2;subst this;rfl
      let Hj':=Hj \ Mj
      let col_val:=b - L0 - (j + 1)
      let cj' (e : Fin n × Fin n) : ℕ:=if e∈Mj then col_val else cj e
      have hMj_disj_prev : Disjoint Mj (H \ Hj) :=
        disjoint_left.mpr fun e heM heD=>(mem_sdiff.mp heD).2 (hMj_sub heM)
      have hsdiff_eq : H \ Hj'=(H \ Hj)∪Mj:=by
        ext e;simp only [Hj',mem_sdiff,mem_union]
        constructor
        · rintro ⟨heH,hnot⟩
          by_cases heHj : e∈Hj
          · exact Or.inr (by by_contra hM;exact hnot ⟨heHj,hM⟩)
          · exact Or.inl ⟨heH,heHj⟩
        · rintro (⟨heH,hnot⟩ | heM)
          · exact ⟨heH,fun ⟨h1,_⟩=>hnot h1⟩
          · exact ⟨hHj_sub (hMj_sub heM),fun ⟨_,hnot⟩=>hnot heM⟩
      refine ⟨Hj',cj',sdiff_subset.trans hHj_sub,?_,?_,?_⟩
      · intro x hxB
        by_cases hxA : x∈Aj
        · have heM : (x,fj ⟨x,hxA⟩)∈Mj:=mem_image.mpr ⟨⟨x,hxA⟩,mem_attach _ _,rfl⟩
          have heIn : (x,fj ⟨x,hxA⟩)∈Hj.filter (fun e=>e.1=x):=mem_filter.mpr ⟨hMj_sub heM,rfl⟩
          have hsub : Hj'.filter (fun e=>e.1=x)⊆(Hj.filter (fun e=>e.1=x)).erase (x,fj ⟨x,hxA⟩):=fun e he=>by
            obtain ⟨he',he1⟩:=mem_filter.mp he
            obtain ⟨heHj,heNotM⟩:=mem_sdiff.mp he'
            exact mem_erase.mpr ⟨fun heq=>heNotM (heq ▸ heM),mem_filter.mpr ⟨heHj,he1⟩⟩
          have h1:=card_le_card hsub
          have h2:=card_erase_add_one heIn
          have h3:=(mem_filter.mp hxA).2
          dsimp only [Δj] at h3;omega
        · have hne : (Hj.filter (fun e=>e.1=x)).card≠Δj:=fun h=>hxA (mem_filter.mpr ⟨hxB,h⟩)
          have h1 : (Hj'.filter (fun e=>e.1=x)).card ≤ (Hj.filter (fun e=>e.1=x)).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have h2:=hHj_row x hxB;dsimp only [Δj] at hne;omega
      · intro e he
        rw [hsdiff_eq] at he
        rcases mem_union.mp he with heP | heM
        · have hnotM : e∉Mj:=disjoint_right.mp hMj_disj_prev heP
          dsimp only [cj'];rw [if_neg hnotM]
          have:=hcj_rng e heP;omega
        · dsimp only [cj'];rw [if_pos heM]
          obtain ⟨x,_,rfl⟩:=mem_image.mp heM
          have hxB:=(mem_filter.mp x.2).1
          have hdeg_eq:=(mem_filter.mp x.2).2
          have h1 : (Hj.filter (fun e=>e.1=x.1)).card ≤ (H.filter (fun e=>e.1=x.1)).card :=
            card_le_card (filter_subset_filter _ hHj_sub)
          have h2:=hrow x.1 hxB
          dsimp only [col_val,Δj] at *;omega
      · intro e he f hf hne hadj
        rw [hsdiff_eq] at he hf
        rcases mem_union.mp he with heP | heM <;> rcases mem_union.mp hf with hfP | hfM
        · dsimp only [cj'];rw [if_neg (disjoint_right.mp hMj_disj_prev heP),if_neg (disjoint_right.mp hMj_disj_prev hfP)]
          exact hcj_prop e heP f hfP hne hadj
        · dsimp only [cj'];rw [if_neg (disjoint_right.mp hMj_disj_prev heP),if_pos hfM]
          have:=hcj_rng e heP;dsimp only [col_val];omega
        · dsimp only [cj'];rw [if_pos heM,if_neg (disjoint_right.mp hMj_disj_prev hfP)]
          have:=hcj_rng f hfP;dsimp only [col_val];omega
        · rcases hadj with h1 | h2
          · exact (hne (hMj_row e heM f hfM h1)).elim
          · exact (hne (hMj_col e heM f hfM h2)).elim
  obtain ⟨HK,cK,hHK_sub,hHK_row,hcK_rng,hcK_prop⟩:=hstep K (le_refl K)
  have hHK_row_all : ∀ x : Fin n,(HK.filter (fun e=>e.1=x)).card ≤ b - K - L0:=fun x=>by
    by_cases hxB : x∈B
    · have:=hHK_row x hxB;omega
    · convert Nat.zero_le _
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h1=>hxB (h1 ▸ (hH_sub e (hHK_sub he)).1))
  have hHK_col_all : ∀ y : Fin n,(HK.filter (fun e=>e.2=y)).card ≤ b - K - L0:=fun y=>by
    by_cases hyU : y∈U_high
    · exact (card_le_card (filter_subset_filter _ hHK_sub)).trans (hcol y hyU)
    · convert Nat.zero_le _
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h2=>hyU (h2 ▸ (hH_sub e (hHK_sub he)).2))
  obtain ⟨cBase,hcB_row,hcB_col⟩:=E19AsympBlock.bipartite_edge_coloring HK (b - K - L0) hHK_row_all hHK_col_all
  let c (e : Fin n × Fin n) : ℕ:=if h : e∈HK then (cBase ⟨e,h⟩).val else cK e
  refine ⟨c,?_,?_⟩
  · intro e heH
    by_cases heK : e∈HK
    · dsimp only [c];rw [dif_pos heK]
      have h1:=(cBase ⟨e,heK⟩).isLt
      have h2:=hdb e.1 (hH_sub e heH).1
      omega
    · dsimp only [c];rw [dif_neg heK]
      exact (hcK_rng e (mem_sdiff.mpr ⟨heH,heK⟩)).2
  · intro e heH f hfH hne hadj
    by_cases heK : e∈HK <;> by_cases hfK : f∈HK
    · dsimp only [c];rw [dif_pos heK,dif_pos hfK]
      intro heq
      rcases hadj with h1 | h2
      · exact hcB_row ⟨e,heK⟩ ⟨f,hfK⟩ (fun h=>hne (congrArg Subtype.val h)) h1 (Fin.ext heq)
      · exact hcB_col ⟨e,heK⟩ ⟨f,hfK⟩ (fun h=>hne (congrArg Subtype.val h)) h2 (Fin.ext heq)
    · dsimp only [c];rw [dif_pos heK,dif_neg hfK]
      have h1:=(cBase ⟨e,heK⟩).isLt
      have h2:=(hcK_rng f (mem_sdiff.mpr ⟨hfH,hfK⟩)).1;omega
    · dsimp only [c];rw [dif_neg heK,dif_pos hfK]
      have h1:=(hcK_rng e (mem_sdiff.mpr ⟨heH,heK⟩)).1
      have h2:=(cBase ⟨f,hfK⟩).isLt;omega
    · dsimp only [c];rw [dif_neg heK,dif_neg hfK]
      exact hcK_prop e (mem_sdiff.mpr ⟨heH,heK⟩) f (mem_sdiff.mpr ⟨hfH,hfK⟩) hne hadj
set_option maxHeartbeats 1200000 in
private lemma color_G_hall_first_nonunif {n : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B∈L) (hsize : ∀ a∈L,2 ≤ a.card)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    (K : ℕ) (hK3 : 3 ≤ K) (h2B : n ≤ 2 * B.card) (hKu : 2 * K ≤ (U_of B).card)
    (hdb : ∀ x∈B,(T_of (LU_of L B) x).card ≤ K)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd_prop : ∀ a∈LU_of L B,∀ c∈LU_of L B,a≠c → (a∩c).Nonempty → d a≠d c)
    (t : ℕ)
    (h_hall : ((U_of B).card - (D0_of (LU_of L B) B).card) / 2 +
      2 * ((U_of B).filter (fun y=>hitB_of (LU_of L B) B y < t)).card + K ≤ B.card + 2)
    (h_col : K + ((U_of B).filter (fun y=>hitB_of (LU_of L B) B y < t)).card ≤ t)
    (h_row : ∀ x∈B,
      (U_of B).card + (T_of (LU_of L B) x).card ≤ B.card ∨
      (U_of B).card + ((U_of B).filter (fun y=>hitB_of (LU_of L B) B y < t)).card ≤
        B.card + (D0_of (LU_of L B) B).card + (T_of (LU_of L B) x).card) :
    ∃ c : L → Fin n,∀ A C : L,A≠C → (A.1∩C.1).Nonempty → c A≠c C:=by
  classical
  set U:=U_of B
  set F:=LU_of L B
  set G:=crossG L B
  set D0:=D0_of F B
  have hUn : U.card + B.card=n:=card_U_add_card_B B
  have hub : U.card ≤ B.card:=by omega
  have ht_pos : 1 ≤ t:=by omega
  set U_low:=U.filter (fun y=>hitB_of F B y < t)
  set U_high:=U.filter (fun y=>t ≤ hitB_of F B y)
  set L0:=U_low.card
  have hU_disj : Disjoint U_low U_high:=disjoint_filter.mpr fun _ _ h1 h2=>by omega
  have hU_union : U_low∪U_high=U:=by
    ext y;simp only [U_low,U_high,mem_union,mem_filter]
    constructor
    · rintro (⟨hy,_⟩ | ⟨hy,_⟩) <;> exact hy
    · intro hy;by_cases h : hitB_of F B y < t;exact Or.inl ⟨hy,h⟩;exact Or.inr ⟨hy,by omega⟩
  have hD0_sub_Ulow : D0⊆U_low:=fun y hy=>by
    obtain ⟨hyU,hy0⟩:=mem_filter.mp hy;exact mem_filter.mpr ⟨hyU,by omega⟩
  have hG_sub : ∀ e∈G,e.1∈B∧e.2∈U:=fun e he=>mem_product.mp (mem_filter.mp he).1
  let G_low:=G.filter (fun e=>e.2∈U_low)
  let G_high:=G.filter (fun e=>e.2∈U_high)
  let z0 : Fin (n - 1):=⟨0,by omega⟩
  have hmult_row : ∀ γ : Fin (n - 1),
      (B.filter (fun x=>γ∈(T_of F x).image d)).card ≤ (U.card - D0.card) / 2:=by
    intro γ
    let Fγ:=F.filter (fun a=>(a∩B).Nonempty∧d a=γ)
    have hB_le_Fγ : (B.filter (fun x=>γ∈(T_of F x).image d)).card ≤ Fγ.card:=by
      let pick (x : Fin n) : Finset (Fin n) :=
        if h : ∃ a∈T_of F x,d a=γ then h.choose else ∅
      have hpick_mem : ∀ x∈B.filter (fun x=>γ∈(T_of F x).image d),pick x∈Fγ∧x∈pick x:=by
        intro x hx
        obtain ⟨hxB,hγ⟩:=mem_filter.mp hx
        obtain ⟨a,haT,haγ⟩:=mem_image.mp hγ
        have hex : ∃ a∈T_of F x,d a=γ:=⟨a,haT,haγ⟩
        dsimp only [pick];rw [dif_pos hex]
        obtain ⟨hT,hd⟩:=hex.choose_spec
        obtain ⟨hF,hxin⟩:=mem_filter.mp hT
        exact ⟨mem_filter.mpr ⟨hF,⟨x,mem_inter.mpr ⟨hxin,hxB⟩⟩,hd⟩,hxin⟩
      have hpick_inj : Set.InjOn pick (B.filter (fun x=>γ∈(T_of F x).image d) : Set (Fin n)):=by
        intro x₁ h1 x₂ h2 heq
        have hx1:=mem_coe.mp h1;have hx2:=mem_coe.mp h2
        have hp1:=hpick_mem x₁ hx1;have hp2:=hpick_mem x₂ hx2
        have hle1 : (pick x₁∩B).card ≤ 1:=by
          have haF:=(mem_filter.mp hp1.1).1
          exact hlin (pick x₁) (mem_erase.mp (mem_filter.mp haF).1).2 B hB
            (mem_erase.mp (mem_filter.mp haF).1).1
        by_contra hne
        have hsub : ({x₁,x₂} : Finset (Fin n))⊆pick x₁∩B:=fun z hz=>by
          simp only [mem_insert,mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hp1.2,(mem_filter.mp hx1).1⟩
          · exact mem_inter.mpr ⟨heq ▸ hp2.2,(mem_filter.mp hx2).1⟩
        have h2c : 2 ≤ (pick x₁∩B).card:=(card_pair hne).symm.trans_le (card_le_card hsub)
        omega
      have himg_sub : (B.filter (fun x=>γ∈(T_of F x).image d)).image pick⊆Fγ:=fun a ha=>by
        obtain ⟨x,hx,rfl⟩:=mem_image.mp ha;exact (hpick_mem x hx).1
      exact (card_image_of_injOn hpick_inj).symm.trans_le (card_le_card himg_sub)
    have hpd : (Fγ : Set (Finset (Fin n))).PairwiseDisjoint (fun a=>a∩U):=by
      intro a ha c hc hne
      have haF:=(mem_filter.mp ha).1;have hcF:=(mem_filter.mp hc).1
      have hda:=(mem_filter.mp ha).2.2;have hdc:=(mem_filter.mp hc).2.2
      refine disjoint_left.mpr fun z hza hzc=>?_
      exact hd_prop a haF c hcF hne ⟨z,mem_inter.mpr ⟨(mem_inter.mp hza).1,(mem_inter.mp hzc).1⟩⟩ (hda.trans hdc.symm)
    have hsub_UD0 : Fγ.biUnion (fun a=>a∩U)⊆U \ D0:=fun y hy=>by
      obtain ⟨a,haγ,hyau⟩:=mem_biUnion.mp hy
      obtain ⟨haF,hBne,_⟩:=mem_filter.mp haγ
      obtain ⟨hya,hyU⟩:=mem_inter.mp hyau
      refine mem_sdiff.mpr ⟨hyU,fun hyD=>?_⟩
      have h0:=(mem_filter.mp hyD).2
      have hpos : 0 < hitB_of F B y:=card_pos.mpr ⟨a,mem_filter.mpr ⟨haF,hya,hBne⟩⟩
      omega
    have hsum_le : 2 * Fγ.card ≤ (U \ D0).card:=by
      calc 2 * Fγ.card=Fγ.sum (fun _=>2):=by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ Fγ.sum (fun a=>(a∩U).card):=sum_le_sum fun a ha=>(mem_filter.mp (mem_filter.mp ha).1).2
        _=(Fγ.biUnion (fun a=>a∩U)).card:=(card_biUnion hpd).symm
        _ ≤ (U \ D0).card:=card_le_card hsub_UD0
    have hUD0 : (U \ D0).card=U.card - D0.card:=by
      have h:=card_sdiff_add_card_eq_card (show D0⊆U from filter_subset _ U);omega
    omega
  let eL : Fin L0 ≃ {y // y∈U_low}:=(Fintype.equivFinOfCardEq (by simp [L0])).symm
  let y_at (i : ℕ) (hi : i < L0) : Fin n:=(eL ⟨i,hi⟩).1
  have hphase1 : ∀ k (hkL : k ≤ L0),∃ cL : Fin n × Fin n → Fin (n - 1),
      (∀ i (hi : i < k),∀ e∈G,e.2=y_at i (by omega) →
        cL e∉(T_of F e.1).image d∪(T_of F e.2).image d) ∧
      (∀ i₁ (hi₁ : i₁ < k),∀ i₂ (hi₂ : i₂ < k),∀ e∈G,∀ f∈G,
        e.2=y_at i₁ (by omega) → f.2=y_at i₂ (by omega) → e≠f → (e.1=f.1∨e.2=f.2) → cL e≠cL f):=by
    intro k hkL
    induction k with
    | zero=>exact ⟨fun _=>z0,fun _ h=>by omega,fun _ h=>by omega⟩
    | succ k ih =>
      obtain ⟨cL,hcL_forb,hcL_prop⟩:=ih (by omega)
      let yk:=y_at k (by omega)
      have hykU : yk∈U:=(mem_filter.mp (eL ⟨k,by omega⟩).2).1
      let Bk:=B.filter (fun x=>(x,yk)∈G)
      let Ck : Finset (Fin (n - 1)):=Finset.univ \ (T_of F yk).image d
      have hCk_card : B.card ≤ Ck.card:=by
        have h1:=card_sdiff_add_card_eq_card (subset_univ ((T_of F yk).image d))
        rw [card_univ,Fintype.card_fin] at h1
        have h2 : ((T_of F yk).image d).card ≤ U.card - 1:=card_image_le.trans (deg_LU_u_le hlin hcov hykU)
        dsimp only [Ck];omega
      let Prev (x : Fin n) : Finset (Fin (n - 1)) :=
        (Finset.range k).biUnion fun i =>
          if hi : i < k then
            if (x,y_at i (by omega))∈G then {cL (x,y_at i (by omega))} else ∅
          else ∅
      have hPrev_card : ∀ x,(Prev x).card ≤ k:=fun x=>by
        calc (Prev x).card ≤ (Finset.range k).sum (fun i =>
              (if hi : i < k then if (x,y_at i (by omega))∈G then ({cL (x,y_at i (by omega))} : Finset (Fin (n - 1))) else ∅ else ∅).card) :=
              card_biUnion_le
          _ ≤ (Finset.range k).sum (fun _=>1):=sum_le_sum fun i _=>by split_ifs <;> simp
          _=k:=by simp
      have hPrev_mult : ∀ γ : Fin (n - 1),(B.filter (fun x=>γ∈Prev x)).card ≤ k:=fun γ=>by
        let hit (i : ℕ) : Finset (Fin n) :=
          if hi : i < k then B.filter (fun x=>(x,y_at i (by omega))∈G∧cL (x,y_at i (by omega))=γ) else ∅
        have hsub : B.filter (fun x=>γ∈Prev x)⊆(Finset.range k).biUnion hit:=fun x hx=>by
          obtain ⟨hxB,hγP⟩:=mem_filter.mp hx
          obtain ⟨i,hiR,hγi⟩:=mem_biUnion.mp hγP
          have hik : i < k:=mem_range.mp hiR
          rw [dif_pos hik] at hγi
          by_cases hG' : (x,y_at i (by omega))∈G
          · rw [if_pos hG',mem_singleton] at hγi
            refine mem_biUnion.mpr ⟨i,hiR,?_⟩
            dsimp only [hit];rw [dif_pos hik];exact mem_filter.mpr ⟨hxB,hG',hγi.symm⟩
          · rw [if_neg hG'] at hγi;simp at hγi
        calc (B.filter (fun x=>γ∈Prev x)).card ≤ ((Finset.range k).biUnion hit).card:=card_le_card hsub
          _ ≤ (Finset.range k).sum (fun i=>(hit i).card):=card_biUnion_le
          _ ≤ (Finset.range k).sum (fun _=>1):=sum_le_sum fun i _=>by
              dsimp only [hit];split_ifs with hik
              · exact card_le_one.mpr fun x₁ hx₁ x₂ hx₂=>by
                  obtain ⟨_,hG1,hc1⟩:=mem_filter.mp hx₁
                  obtain ⟨_,hG2,hc2⟩:=mem_filter.mp hx₂
                  by_contra hne
                  exact hcL_prop i hik i hik (x₁,y_at i (by omega)) hG1 (x₂,y_at i (by omega)) hG2
                    rfl rfl (fun h=>hne (Prod.mk.inj h).1) (Or.inr rfl) (hc1.trans hc2.symm)
              · simp
          _=k:=by simp
      let Avail (x : Fin n) : Finset (Fin (n - 1)):=Ck \ ((T_of F x).image d∪Prev x)
      have hhall : ∀ S⊆Bk,S.card ≤ (S.biUnion Avail).card:=by
        intro S hSBk
        by_cases hS0 : S=∅
        · simp [hS0]
        by_cases hsmall : S.card ≤ B.card - K - k
        · obtain ⟨x,hxS⟩:=nonempty_iff_ne_empty.mpr hS0
          have hxB:=(mem_filter.mp (hSBk hxS)).1
          have hAv : B.card - K - k ≤ (Avail x).card:=by
            have h1:=card_sdiff_add_card_inter Ck ((T_of F x).image d∪Prev x)
            have hi : (Ck∩((T_of F x).image d∪Prev x)).card ≤ ((T_of F x).image d∪Prev x).card :=
              card_le_card inter_subset_right
            have hu:=card_union_le ((T_of F x).image d) (Prev x)
            have hT : ((T_of F x).image d).card ≤ K:=card_image_le.trans (hdb x hxB)
            have hP:=hPrev_card x;dsimp only [Avail];omega
          exact hsmall.trans (hAv.trans (card_le_card (subset_biUnion_of_mem Avail hxS)))
        · have hS_le_B : S.card ≤ B.card:=card_le_card (hSBk.trans (filter_subset _ _))
          have hCk_sub : Ck⊆S.biUnion Avail:=fun γ hγC=>by
            by_contra hnot
            have hsub : S⊆B.filter (fun x=>γ∈(T_of F x).image d)∪B.filter (fun x=>γ∈Prev x):=fun x hxS=>by
              have hxB:=(mem_filter.mp (hSBk hxS)).1
              have hnotA : γ∉Avail x:=fun hA=>hnot (mem_biUnion.mpr ⟨x,hxS,hA⟩)
              have hmemU : γ∈(T_of F x).image d∪Prev x:=by
                by_contra hn;exact hnotA (mem_sdiff.mpr ⟨hγC,hn⟩)
              rcases mem_union.mp hmemU with h1 | h2
              · exact mem_union_left _ (mem_filter.mpr ⟨hxB,h1⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hxB,h2⟩)
            have h1:=(card_le_card hsub).trans (card_union_le _ _)
            have h2:=hmult_row γ;have h3:=hPrev_mult γ;omega
          exact hS_le_B.trans (hCk_card.trans (card_le_card hCk_sub))
      obtain ⟨fk,hfk_mem,hfk_inj⟩:=hall_inj Bk Avail hhall
      let cL' (e : Fin n × Fin n) : Fin (n - 1) :=
        if h : e.2=yk∧e.1∈Bk then fk ⟨e.1,h.2⟩ else cL e
      have hy_ne_prev : ∀ i (hi : i < k),y_at i (by omega)≠yk:=fun i hi heq=>by
        have h1 : (⟨i,by omega⟩ : Fin L0)=⟨k,by omega⟩:=eL.injective (Subtype.ext heq)
        have h2 : i=k:=congrArg Fin.val h1;omega
      refine ⟨cL',?_,?_⟩
      · intro i hi e heG he2
        by_cases hik : i=k
        · subst hik
          have hxBk : e.1∈Bk:=mem_filter.mpr ⟨(hG_sub e heG).1,by dsimp only [yk];rw [← he2];exact heG⟩
          dsimp only [cL'];rw [dif_pos ⟨he2,hxBk⟩]
          obtain ⟨hγC,hnotRP⟩:=mem_sdiff.mp (hfk_mem ⟨e.1,hxBk⟩)
          have hnotY:=(mem_sdiff.mp hγC).2
          intro hU;rcases mem_union.mp hU with h1 | h2
          · exact hnotRP (mem_union_left _ h1)
          · exact hnotY (by dsimp only [yk];rw [← he2];exact h2)
        · have hne : e.2≠yk:=he2 ▸ hy_ne_prev i (by omega)
          dsimp only [cL'];rw [dif_neg (fun h=>hne h.1)];exact hcL_forb i (by omega) e heG he2
      · intro i₁ hi₁ i₂ hi₂ e heG f hfG he2 hf2 hne hadj
        by_cases h1 : i₁=k <;> by_cases h2 : i₂=k
        · subst h1;subst h2
          have hx1 : e.1∈Bk:=mem_filter.mpr ⟨(hG_sub e heG).1,by dsimp only [yk];rw [← he2];exact heG⟩
          have hx2 : f.1∈Bk:=mem_filter.mpr ⟨(hG_sub f hfG).1,by dsimp only [yk];rw [← hf2];exact hfG⟩
          dsimp only [cL'];rw [dif_pos ⟨he2,hx1⟩,dif_pos ⟨hf2,hx2⟩]
          intro heq;exact hne (Prod.ext (congrArg Subtype.val (hfk_inj heq)) (he2.trans hf2.symm))
        · subst h1
          have hx1 : e.1∈Bk:=mem_filter.mpr ⟨(hG_sub e heG).1,by dsimp only [yk];rw [← he2];exact heG⟩
          have hne2 : f.2≠yk:=hf2 ▸ hy_ne_prev i₂ (by omega)
          dsimp only [cL'];rw [dif_pos ⟨he2,hx1⟩,dif_neg (fun h=>hne2 h.1)]
          rcases hadj with hrow' | hcol'
          · intro heq
            have hnotRP:=(mem_sdiff.mp (hfk_mem ⟨e.1,hx1⟩)).2
            have hmemP : cL f∈Prev e.1:=mem_biUnion.mpr ⟨i₂,mem_range.mpr (by omega),by
              rw [dif_pos (by omega : i₂ < i₁)]
              have hfG' : (e.1,y_at i₂ (by omega))∈G:=by rw [hrow',← hf2];exact hfG
              rw [if_pos hfG',mem_singleton];exact congrArg cL (Prod.ext hrow'.symm hf2)⟩
            exact hnotRP (mem_union_right _ (heq ▸ hmemP))
          · exact (hne2 (hcol'.symm.trans he2)).elim
        · subst h2
          have hx2 : f.1∈Bk:=mem_filter.mpr ⟨(hG_sub f hfG).1,by dsimp only [yk];rw [← hf2];exact hfG⟩
          have hne1 : e.2≠yk:=he2 ▸ hy_ne_prev i₁ (by omega)
          dsimp only [cL'];rw [dif_neg (fun h=>hne1 h.1),dif_pos ⟨hf2,hx2⟩]
          rcases hadj with hrow' | hcol'
          · intro heq
            have hnotRP:=(mem_sdiff.mp (hfk_mem ⟨f.1,hx2⟩)).2
            have hmemP : cL e∈Prev f.1:=mem_biUnion.mpr ⟨i₁,mem_range.mpr (by omega),by
              rw [dif_pos (by omega : i₁ < i₂)]
              have heG' : (f.1,y_at i₁ (by omega))∈G:=by rw [← hrow',← he2];exact heG
              rw [if_pos heG',mem_singleton];exact congrArg cL (Prod.ext hrow' he2)⟩
            exact hnotRP (mem_union_right _ (heq.symm ▸ hmemP))
          · exact (hne1 (hcol'.trans hf2)).elim
        · have hne1 : e.2≠yk:=he2 ▸ hy_ne_prev i₁ (by omega)
          have hne2 : f.2≠yk:=hf2 ▸ hy_ne_prev i₂ (by omega)
          dsimp only [cL'];rw [dif_neg (fun h=>hne1 h.1),dif_neg (fun h=>hne2 h.1)]
          exact hcL_prop i₁ (by omega) i₂ (by omega) e heG f hfG he2 hf2 hne hadj
  obtain ⟨cL,hcL_forb,hcL_prop⟩:=hphase1 L0 (le_refl L0)
  have hcL_forb' : ∀ e∈G_low,cL e∉(T_of F e.1).image d∪(T_of F e.2).image d:=fun e he=>by
    obtain ⟨heG,heLow⟩:=mem_filter.mp he
    let i:=eL.symm ⟨e.2,heLow⟩
    have hyi : y_at i.val i.isLt=e.2:=congrArg Subtype.val (eL.apply_symm_apply ⟨e.2,heLow⟩)
    exact hcL_forb i.val i.isLt e heG hyi.symm
  have hcL_prop' : ∀ e∈G_low,∀ f∈G_low,e≠f → (e.1=f.1∨e.2=f.2) → cL e≠cL f:=fun e he f hf hne hadj=>by
    obtain ⟨heG,heLow⟩:=mem_filter.mp he;obtain ⟨hfG,hfLow⟩:=mem_filter.mp hf
    let i₁:=eL.symm ⟨e.2,heLow⟩;let i₂:=eL.symm ⟨f.2,hfLow⟩
    have hy1 : y_at i₁.val i₁.isLt=e.2:=congrArg Subtype.val (eL.apply_symm_apply ⟨e.2,heLow⟩)
    have hy2 : y_at i₂.val i₂.isLt=f.2:=congrArg Subtype.val (eL.apply_symm_apply ⟨f.2,hfLow⟩)
    exact hcL_prop i₁.val i₁.isLt i₂.val i₂.isLt e heG f hfG hy1.symm hy2.symm hne hadj
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ (((T_of F e.1).image d∪(T_of F e.2).image d)∪(G_low.filter (fun f=>f.1=e.1)).image cL)
  have hphase2 : ∃ cH : Fin n × Fin n → Fin (n - 1),
      (∀ e∈G_high,cH e∈lists e) ∧
      (∀ e∈G_high,∀ f∈G_high,e≠f → (e.1=f.1∨e.2=f.2) → cH e≠cH f):=by
    by_cases hHemp : G_high=∅
    · exact ⟨fun _=>z0,fun e he=>by simp [hHemp] at he,fun e he=>by simp [hHemp] at he⟩
    obtain ⟨e0,he0⟩:=nonempty_iff_ne_empty.mpr hHemp
    have he0_high:=(mem_filter.mp he0).2
    have hKL_le_b : K + L0 ≤ B.card:=by
      have hcol0:=col_crossG_card hB hsize hlin hcov (mem_filter.mp he0_high).1
      have ht0:=(mem_filter.mp he0_high).2
      change (col G e0.2).card + hitB_of F B e0.2=B.card at hcol0
      omega
    have hUhigh_card : U_high.card=U.card - L0:=by
      have h:=card_union_of_disjoint hU_disj;rw [hU_union] at h;omega
    have hGh_row : ∀ x∈B,(G_high.filter (fun e=>e.1=x)).card ≤ B.card - (T_of F x).card - L0:=by
      intro x hxB
      rcases h_row x hxB with h1 | h2
      · have hsub : (G_high.filter (fun e=>e.1=x)).image Prod.snd⊆U_high:=fun y hy=>by
          obtain ⟨e,he,rfl⟩:=mem_image.mp hy;exact (mem_filter.mp (mem_filter.mp he).1).2
        have hinj : Set.InjOn Prod.snd (G_high.filter (fun e=>e.1=x) : Set (Fin n × Fin n)):=fun e₁ h1' e₂ h2' heq=>by
          have a1 : e₁.1=x:=(mem_filter.mp (mem_coe.mp h1')).2
          have a2 : e₂.1=x:=(mem_filter.mp (mem_coe.mp h2')).2
          exact Prod.ext (a1.trans a2.symm) heq
        have hc:=(card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)
        have:=hdb x hxB;omega
      · have hD0_edges : D0.image (fun y=>(x,y))⊆G.filter (fun e=>e.1=x):=fun e he=>by
          obtain ⟨y,hyD,rfl⟩:=mem_image.mp he
          exact mem_filter.mpr ⟨D0_complete_crossG hB hsize hlin hcov hyD hxB,rfl⟩
        have hdisj : Disjoint (G_high.filter (fun e=>e.1=x)) (D0.image (fun y=>(x,y))) :=
          disjoint_left.mpr fun e h1' h2'=>by
            obtain ⟨y,hyD,rfl⟩:=mem_image.mp h2'
            exact disjoint_left.mp hU_disj (hD0_sub_Ulow hyD) (mem_filter.mp (mem_filter.mp h1').1).2
        have hsub : G_high.filter (fun e=>e.1=x)∪D0.image (fun y=>(x,y))⊆G.filter (fun e=>e.1=x) :=
          union_subset (filter_subset_filter _ (filter_subset _ _)) hD0_edges
        have hc:=(card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
        have himg : (D0.image (fun y=>(x,y))).card=D0.card :=
          card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)
        have hrb:=row_crossG_le_sub_two_mul hB hlin hcov hxB
        change (G.filter (fun e=>e.1=x)).card + 2 * (T_of F x).card ≤ U.card at hrb
        have:=hdb x hxB;omega
    have hGh_col : ∀ y∈U_high,(G_high.filter (fun e=>e.2=y)).card ≤ B.card - K - L0:=by
      intro y hyH
      have hcol:=col_crossG_card hB hsize hlin hcov (mem_filter.mp hyH).1
      have hyt:=(mem_filter.mp hyH).2
      have h1 : (G_high.filter (fun e=>e.2=y)).card ≤ (G.filter (fun e=>e.2=y)).card :=
        card_le_card (filter_subset_filter _ (filter_subset _ G))
      change (G.filter (fun e=>e.2=y)).card + hitB_of F B y=B.card at hcol;omega
    obtain ⟨cH_val,hcH_lt,hcH_prop⟩:=nonunif_row_edge_coloring B U_high G_high
      (fun x=>(T_of F x).card) B.card K L0 hKL_le_b
      (fun e he=>⟨(hG_sub e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)
      hdb hGh_row hGh_col
    let r₁ (e : Fin n × Fin n) : ℕ:=(B.card - L0 - 1) - cH_val e
    let r₂ (e : Fin n × Fin n) : ℕ:=cH_val e
    have hout_lt : ∀ e∈G_high,(G_high.filter (directs₂ r₁ r₂ e)).card < (lists e).card:=by
      intro e heH
      have heG:=(mem_filter.mp heH).1
      obtain ⟨hxB,hyU⟩:=hG_sub e heG
      have hlt_e:=hcH_lt e heH
      have hsplit : (G_high.filter (directs₂ r₁ r₂ e)).card ≤
          (G_high.filter (fun f=>f.1=e.1∧cH_val e < cH_val f)).card +
          (G_high.filter (fun f=>f.2=e.2∧cH_val f < cH_val e)).card:=by
        have hsub : G_high.filter (directs₂ r₁ r₂ e) ⊆
            G_high.filter (fun f=>f.1=e.1∧cH_val e < cH_val f) ∪
            G_high.filter (fun f=>f.2=e.2∧cH_val f < cH_val e):=by
          intro f hf;obtain ⟨hfH,hd⟩:=mem_filter.mp hf
          have hlt_f:=hcH_lt f hfH
          rcases hd with ⟨h1,hlt⟩ | ⟨h2,hlt⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨hfH,h1.symm,by dsimp only [r₁] at hlt;omega⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hfH,h2.symm,hlt⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hout1 : (G_high.filter (fun f=>f.1=e.1∧cH_val e < cH_val f)).card ≤
          (B.card - (T_of F e.1).card - L0 - 1) - cH_val e:=by
        let S:=(G_high.filter (fun f=>f.1=e.1∧cH_val e < cH_val f)).image cH_val
        have hcard : S.card=(G_high.filter (fun f=>f.1=e.1∧cH_val e < cH_val f)).card :=
          card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
            have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
            by_contra hne;exact hcH_prop f₁ a1.1 f₂ a2.1 hne (Or.inl (a1.2.1.trans a2.2.1.symm)) heq
        rw [← hcard]
        have hI : S⊆Ico (cH_val e + 1) (B.card - (T_of F e.1).card - L0):=fun k hk=>by
          obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfH,hf1,hlt⟩:=mem_filter.mp hf
          have:=hcH_lt f hfH;rw [hf1] at this;exact mem_Ico.mpr ⟨by omega,this⟩
        exact (card_le_card hI).trans (by rw [Nat.card_Ico];omega)
      have hout2 : (G_high.filter (fun f=>f.2=e.2∧cH_val f < cH_val e)).card ≤ cH_val e:=by
        let S:=(G_high.filter (fun f=>f.2=e.2∧cH_val f < cH_val e)).image cH_val
        have hcard : S.card=(G_high.filter (fun f=>f.2=e.2∧cH_val f < cH_val e)).card :=
          card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
            have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
            by_contra hne;exact hcH_prop f₁ a1.1 f₂ a2.1 hne (Or.inr (a1.2.1.trans a2.2.1.symm)) heq
        rw [← hcard]
        have hI : S⊆Finset.range (cH_val e):=fun k hk=>by
          obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;exact mem_range.mpr (mem_filter.mp hf).2.2
        exact (card_le_card hI).trans (by rw [card_range])
      have hL : B.card - (T_of F e.1).card - L0 ≤ (lists e).card:=by
        have h1:=card_sdiff_add_card_eq_card (subset_univ
          (((T_of F e.1).image d∪(T_of F e.2).image d)∪(G_low.filter (fun f=>f.1=e.1)).image cL))
        rw [card_univ,Fintype.card_fin] at h1
        have hu1:=card_union_le ((T_of F e.1).image d∪(T_of F e.2).image d) ((G_low.filter (fun f=>f.1=e.1)).image cL)
        have hu2:=card_union_le ((T_of F e.1).image d) ((T_of F e.2).image d)
        have hTx : ((T_of F e.1).image d).card ≤ (T_of F e.1).card:=card_image_le
        have hTy : ((T_of F e.2).image d).card ≤ U.card - 1:=card_image_le.trans (deg_LU_u_le hlin hcov hyU)
        have hLow : ((G_low.filter (fun f=>f.1=e.1)).image cL).card ≤ L0:=by
          have hsub : (G_low.filter (fun f=>f.1=e.1)).image Prod.snd⊆U_low:=fun y hy=>by
            obtain ⟨f,hf,rfl⟩:=mem_image.mp hy;exact (mem_filter.mp (mem_filter.mp hf).1).2
          have hinj : Set.InjOn Prod.snd (G_low.filter (fun f=>f.1=e.1) : Set (Fin n × Fin n)):=fun f₁ h1 f₂ h2 heq=>by
            have a1 : f₁.1=e.1:=(mem_filter.mp (mem_coe.mp h1)).2
            have a2 : f₂.1=e.1:=(mem_filter.mp (mem_coe.mp h2)).2
            exact Prod.ext (a1.trans a2.symm) heq
          exact card_image_le.trans ((card_image_of_injOn hinj).symm.trans_le (card_le_card hsub))
        dsimp only [lists];omega
      omega
    exact color_from_two_ranks G_high r₁ r₂ z0
      (fun e he f hf hne h1 heq=>by
        have:=hcH_lt e he;have:=hcH_lt f hf
        exact hcH_prop e he f hf hne (Or.inl h1) (by dsimp only [r₁] at heq;omega))
      (fun e he f hf hne h2 heq=>hcH_prop e he f hf hne (Or.inr h2) heq)
      lists hout_lt
  obtain ⟨cH,hcH_mem,hcH_prop⟩:=hphase2
  let cG (e : Fin n × Fin n) : Fin (n - 1):=if e.2∈U_low then cL e else cH e
  have hG_or : ∀ e∈G,e∈G_low∨e∈G_high:=fun e heG=>by
    have hyU:=(hG_sub e heG).2;rw [← hU_union] at hyU
    rcases mem_union.mp hyU with h1 | h2
    · exact Or.inl (mem_filter.mpr ⟨heG,h1⟩)
    · exact Or.inr (mem_filter.mpr ⟨heG,h2⟩)
  have hcG_forb : ∀ e∈G,cG e∉((F \ ∅).filter (fun a=>e.1∈a)).image d∪((F \ ∅).filter (fun a=>e.2∈a)).image d:=by
    intro e heG;rw [sdiff_empty]
    rcases hG_or e heG with heL | heH
    · dsimp only [cG];rw [if_pos (mem_filter.mp heL).2];exact hcL_forb' e heL
    · have hnotL : e.2∉U_low:=disjoint_right.mp hU_disj (mem_filter.mp heH).2
      dsimp only [cG];rw [if_neg hnotL]
      have hnot:=(mem_sdiff.mp (hcH_mem e heH)).2
      exact fun hU=>hnot (mem_union_left _ hU)
  have hcG_prop : ∀ e∈G,∀ f∈G,e≠f → (e.1=f.1∨e.2=f.2) → cG e≠cG f:=by
    intro e heG f hfG hne hadj
    rcases hG_or e heG with heL | heH <;> rcases hG_or f hfG with hfL | hfH
    · dsimp only [cG];rw [if_pos (mem_filter.mp heL).2,if_pos (mem_filter.mp hfL).2];exact hcL_prop' e heL f hfL hne hadj
    · have h1:=(mem_filter.mp heL).2;have h2 : f.2∉U_low:=disjoint_right.mp hU_disj (mem_filter.mp hfH).2
      dsimp only [cG];rw [if_pos h1,if_neg h2]
      rcases hadj with hrow' | hcol'
      · intro heq;have hnot:=(mem_sdiff.mp (hcH_mem f hfH)).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨heL,hrow'⟩,heq⟩))
      · exact (h2 (hcol' ▸ h1)).elim
    · have h1 : e.2∉U_low:=disjoint_right.mp hU_disj (mem_filter.mp heH).2;have h2:=(mem_filter.mp hfL).2
      dsimp only [cG];rw [if_neg h1,if_pos h2]
      rcases hadj with hrow' | hcol'
      · intro heq;have hnot:=(mem_sdiff.mp (hcH_mem e heH)).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfL,hrow'.symm⟩,heq.symm⟩))
      · exact (h1 (hcol'.symm ▸ h2)).elim
    · have h1 : e.2∉U_low:=disjoint_right.mp hU_disj (mem_filter.mp heH).2
      have h2 : f.2∉U_low:=disjoint_right.mp hU_disj (mem_filter.mp hfH).2
      dsimp only [cG];rw [if_neg h1,if_neg h2];exact hcH_prop e heH f hfH hne hadj
  exact extend_from_coloring (by omega) L B hB hsize hlin ∅ (empty_subset _) (by simp)
    (by simp) d (fun a ha c hc hne hmeet=>hd_prop a (mem_sdiff.mp ha).1 c (mem_sdiff.mp hc).1 hne hmeet)
    cG hcG_forb hcG_prop
private lemma mendelsohn_dulmage {n : ℕ} (L R A C : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hA_sub : A⊆L) (hC_sub : C⊆R)
    (f₁ : Fin n → Fin n) (hf₁_mem : ∀ x∈A,f₁ x∈R∧(x,f₁ x)∈E) (hf₁_inj : Set.InjOn f₁ A)
    (g₂ : Fin n → Fin n) (hg₂_mem : ∀ y∈C,g₂ y∈L∧(g₂ y,y)∈E) (hg₂_inj : Set.InjOn g₂ C) :
    ∃ N⊆E,
      (∀ e∈N,e.1∈L∧e.2∈R) ∧
      (∀ e∈N,∀ f∈N,e≠f → ¬ adjacent e f) ∧
      (∀ x∈A,∃ e∈N,e.1=x) ∧
      (∀ y∈C,∃ e∈N,e.2=y):=by
  classical
  let step : Finset (Fin n) → Finset (Fin n):=fun S =>
    S∪(((S∩A).image f₁)∩C).image g₂
  have hstep_sub : ∀ S : Finset (Fin n),S⊆step S:=fun _=>subset_union_left
  have hstep_L : ∀ S : Finset (Fin n),S⊆L → step S⊆L:=fun S hSL =>
    union_subset hSL fun x hx=>by
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
      exact (hg₂_mem y (mem_inter.mp hy).2).1
  let S₀ : Finset (Fin n):=A \ C.image g₂
  have hS0_sub_L : S₀⊆L:=sdiff_subset.trans hA_sub
  have hiter_L : ∀ k,(step^[k] S₀)⊆L:=by
    intro k;induction k with
    | zero=>exact hS0_sub_L
    | succ k ih=>rw [Function.iterate_succ_apply'];exact hstep_L _ ih
  have hiter_mono : ∀ k,(step^[k] S₀)⊆(step^[k + 1] S₀):=fun k=>by
    rw [Function.iterate_succ_apply'];exact hstep_sub _
  have hiter_fix : ∀ k,step (step^[k] S₀)=step^[k] S₀ → ∀ j,step^[k + j] S₀=step^[k] S₀:=by
    intro k hk j;induction j with
    | zero=>simp
    | succ j ih =>
      rw [show k + (j + 1)=(k + j) + 1 by omega,Function.iterate_succ_apply',ih,hk]
  have hfix : step (step^[L.card] S₀)=step^[L.card] S₀:=by
    by_contra hne
    have hstrict : ∀ k ≤ L.card,(step^[k] S₀).card + 1 ≤ (step^[k + 1] S₀).card:=by
      intro k hk
      have hne_k : step^[k] S₀≠step^[k + 1] S₀:=fun heq=>by
        have hfk : step (step^[k] S₀)=step^[k] S₀:=(Function.iterate_succ_apply' step k S₀).symm.trans heq.symm
        have:=hiter_fix k hfk (L.card - k)
        rw [Nat.add_sub_cancel' hk] at this
        exact hne (by rw [this,hfk])
      have hss : step^[k] S₀ ⊂ step^[k + 1] S₀:=Finset.ssubset_iff_subset_ne.mpr ⟨hiter_mono k,hne_k⟩
      exact card_lt_card hss
    have hgrow : ∀ k ≤ L.card + 1,k ≤ (step^[k] S₀).card:=by
      intro k;induction k with
      | zero=>intro _;omega
      | succ k ih =>
        intro hk
        have h1:=ih (by omega)
        have h2:=hstrict k (by omega);omega
    have hcard : L.card + 1 ≤ (step^[L.card + 1] S₀).card:=hgrow (L.card + 1) (le_refl _)
    have hle : (step^[L.card + 1] S₀).card ≤ L.card:=card_le_card (hiter_L (L.card + 1))
    omega
  let RL:=step^[L.card] S₀
  let RR:=(RL∩A).image f₁
  have hS0_sub_RL : S₀⊆RL:=by
    have h : ∀ k,S₀⊆step^[k] S₀:=by
      intro k;induction k with
      | zero=>exact Subset.rfl
      | succ k ih=>exact ih.trans (hiter_mono k)
    exact h L.card
  have hRL_closed : ∀ y∈RR∩C,g₂ y∈RL:=fun y hy=>by
    have hmem : g₂ y∈step RL:=mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩)
    rwa [hfix] at hmem
  have hRL_char : ∀ x∈RL,x∈S₀∨∃ y∈RR∩C,g₂ y=x:=by
    have hgen : ∀ k,∀ x∈step^[k] S₀,x∈S₀∨∃ y∈(((step^[k] S₀)∩A).image f₁)∩C,g₂ y=x:=by
      intro k;induction k with
      | zero=>intro x hx;exact Or.inl hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        rcases mem_union.mp hx with h1 | h2
        · rcases ih x h1 with h0 | ⟨y,hy,hyx⟩
          · exact Or.inl h0
          · refine Or.inr ⟨y,mem_inter.mpr ⟨?_,(mem_inter.mp hy).2⟩,hyx⟩
            obtain ⟨z,hz,rfl⟩:=mem_image.mp (mem_inter.mp hy).1
            exact mem_image.mpr ⟨z,mem_inter.mpr ⟨hiter_mono k (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩,rfl⟩
        · obtain ⟨y,hy,rfl⟩:=mem_image.mp h2
          refine Or.inr ⟨y,mem_inter.mpr ⟨?_,(mem_inter.mp hy).2⟩,rfl⟩
          obtain ⟨z,hz,rfl⟩:=mem_image.mp (mem_inter.mp hy).1
          exact mem_image.mpr ⟨z,mem_inter.mpr ⟨hiter_mono k (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩,rfl⟩
    exact hgen L.card
  let N₁:=(RL∩A).image (fun x=>(x,f₁ x))
  let N₂:=(C \ RR).image (fun y=>(g₂ y,y))
  let N:=N₁∪N₂
  have hN_sub : N⊆E:=union_subset
    (fun e he=>by obtain ⟨x,hx,rfl⟩:=mem_image.mp he;exact (hf₁_mem x (mem_inter.mp hx).2).2)
    (fun e he=>by obtain ⟨y,hy,rfl⟩:=mem_image.mp he;exact (hg₂_mem y (mem_sdiff.mp hy).1).2)
  have hN_ends : ∀ e∈N,e.1∈L∧e.2∈R:=fun e he=>by
    rcases mem_union.mp he with h1 | h2
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h1;exact ⟨hA_sub (mem_inter.mp hx).2,(hf₁_mem x (mem_inter.mp hx).2).1⟩
    · obtain ⟨y,hy,rfl⟩:=mem_image.mp h2;exact ⟨(hg₂_mem y (mem_sdiff.mp hy).1).1,hC_sub (mem_sdiff.mp hy).1⟩
  refine ⟨N,hN_sub,hN_ends,?_,?_,?_⟩
  · intro e he f hf hne hadj
    rcases mem_union.mp he with he1 | he2 <;> rcases mem_union.mp hf with hf1 | hf2
    · obtain ⟨x₁,hx₁,rfl⟩:=mem_image.mp he1
      obtain ⟨x₂,hx₂,rfl⟩:=mem_image.mp hf1
      rcases hadj with h1 | h2
      · exact hne (by dsimp only at h1;subst h1;rfl)
      · exact hne (by have:=hf₁_inj (mem_inter.mp hx₁).2 (mem_inter.mp hx₂).2 h2;subst this;rfl)
    · obtain ⟨x₁,hx₁,rfl⟩:=mem_image.mp he1
      obtain ⟨y₂,hy₂,rfl⟩:=mem_image.mp hf2
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy2C : y₂∈C:=(mem_sdiff.mp hy₂).1
        rcases hRL_char x₁ (mem_inter.mp hx₁).1 with h0 | ⟨y',hy',hgy'⟩
        · exact (mem_sdiff.mp h0).2 (mem_image.mpr ⟨y₂,hy2C,h1.symm⟩)
        · have hy_eq : y'=y₂:=hg₂_inj (mem_inter.mp hy').2 hy2C (hgy'.trans h1)
          exact (mem_sdiff.mp hy₂).2 (hy_eq ▸ (mem_inter.mp hy').1)
      · dsimp only at h2
        exact (mem_sdiff.mp hy₂).2 (h2 ▸ mem_image.mpr ⟨x₁,hx₁,rfl⟩)
    · obtain ⟨y₁,hy₁,rfl⟩:=mem_image.mp he2
      obtain ⟨x₂,hx₂,rfl⟩:=mem_image.mp hf1
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy1C : y₁∈C:=(mem_sdiff.mp hy₁).1
        rcases hRL_char x₂ (mem_inter.mp hx₂).1 with h0 | ⟨y',hy',hgy'⟩
        · exact (mem_sdiff.mp h0).2 (mem_image.mpr ⟨y₁,hy1C,h1⟩)
        · have hy_eq : y'=y₁:=hg₂_inj (mem_inter.mp hy').2 hy1C (hgy'.trans h1.symm)
          exact (mem_sdiff.mp hy₁).2 (hy_eq ▸ (mem_inter.mp hy').1)
      · dsimp only at h2
        exact (mem_sdiff.mp hy₁).2 (h2.symm ▸ mem_image.mpr ⟨x₂,hx₂,rfl⟩)
    · obtain ⟨y₁,hy₁,rfl⟩:=mem_image.mp he2
      obtain ⟨y₂,hy₂,rfl⟩:=mem_image.mp hf2
      rcases hadj with h1 | h2
      · exact hne (by have:=hg₂_inj (mem_sdiff.mp hy₁).1 (mem_sdiff.mp hy₂).1 h1;subst this;rfl)
      · exact hne (by dsimp only at h2;subst h2;rfl)
  · intro x hxA
    by_cases hxRL : x∈RL
    · exact ⟨(x,f₁ x),mem_union_left _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hxRL,hxA⟩,rfl⟩),rfl⟩
    · have hximg : x∈C.image g₂:=by
        by_contra hnot;exact hxRL (hS0_sub_RL (mem_sdiff.mpr ⟨hxA,hnot⟩))
      obtain ⟨y,hyC,hgy⟩:=mem_image.mp hximg
      have hy_notRR : y∉RR:=fun hyRR=>hxRL (hgy ▸ hRL_closed y (mem_inter.mpr ⟨hyRR,hyC⟩))
      exact ⟨(g₂ y,y),mem_union_right _ (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hyC,hy_notRR⟩,rfl⟩),hgy⟩
  · intro y hyC
    by_cases hyRR : y∈RR
    · obtain ⟨x,hx,hfx⟩:=mem_image.mp hyRR
      exact ⟨(x,f₁ x),mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩),hfx⟩
    · exact ⟨(g₂ y,y),mem_union_right _ (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hyC,hyRR⟩,rfl⟩),rfl⟩
private lemma exists_mdirac_matching {n : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (_hB : B∈L) (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    (K : ℕ) (hK3 : 3 ≤ K) (hu7 : 7 ≤ (U_of B).card) (hKu : 2 * K ≤ (U_of B).card) :
    ∃ (M : Finset (Finset (Fin n))) (Zstar : Finset (Fin n)),
      M⊆LU_of L B∧(M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a∈M,Disjoint a B) ∧
      Zstar⊆U_of B∧Zstar.card ≤ 1 ∧
      (∀ z∈Zstar,z∈C0_of (LU_of L B) B → (U_of B).card % 2=1) ∧
      (U_of B).filter (fun y =>
        (hitB_of (LU_of L B) B y=0∧(U_of B).card - 2 ≤ (T_of (LU_of L B) y).card) ∨
        (1 ≤ hitB_of (LU_of L B) B y∧hitB_of (LU_of L B) B y ≤ K - 1 ∧
          (T_of (LU_of L B) y).card=(U_of B).card - 1)) \ Zstar⊆Vcov M:=by
  classical
  set U:=U_of B
  set F:=LU_of L B
  set H:=H2_of L B
  set S_univ:=U.filter (fun y =>
    (hitB_of F B y=0∧U.card - 2 ≤ (T_of F y).card) ∨
    (1 ≤ hitB_of F B y∧hitB_of F B y ≤ K - 1∧(T_of F y).card=U.card - 1))
  have hH_sub_F : H⊆F:=fun a ha=>(mem_filter.mp ha).1
  have hH_card2 : ∀ a∈H,a.card=2:=fun a ha=>(mem_filter.mp ha).2
  have hH_disjB : ∀ a∈H,Disjoint a B:=fun a ha=>by
    have haF:=hH_sub_F ha
    have h2u : 2 ≤ (a∩U).card:=(mem_filter.mp haF).2
    have hsum:=block_inter_B_add_inter_U B a
    change (a∩B).card + (a∩U).card=a.card at hsum
    have hc2:=hH_card2 a ha
    have h0 : (a∩B).card=0:=by omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
  have hH_sub_U : ∀ a∈H,a⊆U:=fun a ha v hv =>
    mem_U_iff.mpr (disjoint_left.mp (hH_disjB a ha) hv)
  let N_H (y : Fin n) : Finset (Fin n):=U.filter (fun w=>w≠y∧({y,w} : Finset (Fin n))∈H)
  have hNH_card : ∀ y∈S_univ,U.card - K ≤ (N_H y).card:=by
    intro y hyS
    obtain ⟨hyU,hdisj⟩:=mem_filter.mp hyS
    have hTy_H : ∀ a∈T_of F y,a∈H → ∃ w∈N_H y,a={y,w}:=by
      intro a haT haH
      obtain ⟨u₁,u₂,hne,haeq⟩:=pair_eq_of_card_two (hH_card2 a haH)
      have hyin : y∈({u₁,u₂} : Finset (Fin n)):=haeq ▸ (mem_filter.mp haT).2
      rcases mem_insert.mp hyin with rfl | hy2
      · exact ⟨u₂,mem_filter.mpr ⟨hH_sub_U a haH (haeq ▸ mem_insert_of_mem (mem_singleton_self u₂)),
          hne.symm,haeq ▸ haH⟩,haeq⟩
      · have heq2:=mem_singleton.mp hy2;subst heq2
        have hpair : ({u₁,y} : Finset (Fin n))={y,u₁}:=Finset.pair_comm u₁ y
        exact ⟨u₁,mem_filter.mpr ⟨hH_sub_U a haH (haeq ▸ mem_insert_self u₁ {y}),
          hne,(haeq.trans hpair) ▸ haH⟩,haeq.trans hpair⟩
    have hinj_pair : ((T_of F y).filter (·∈H)).card ≤ (N_H y).card:=by
      let f (a : Finset (Fin n)) : Fin n :=
        if h : ∃ w∈N_H y,a={y,w} then h.choose else y
      have hf_mem : ∀ a∈(T_of F y).filter (·∈H),f a∈N_H y∧a={y,f a}:=fun a ha=>by
        obtain ⟨haT,haH⟩:=mem_filter.mp ha
        have hex:=hTy_H a haT haH
        dsimp only [f];rw [dif_pos hex];exact hex.choose_spec
      have hf_inj : Set.InjOn f (((T_of F y).filter (·∈H)) : Set (Finset (Fin n))):=fun a₁ h1 a₂ h2 heq=>by
        have p1:=hf_mem a₁ (mem_coe.mp h1);have p2:=hf_mem a₂ (mem_coe.mp h2)
        rw [p1.2,p2.2,heq]
      exact (card_image_of_injOn hf_inj).symm.trans_le
        (card_le_card fun w hw=>by obtain ⟨a,ha,rfl⟩:=mem_image.mp hw;exact (hf_mem a ha).1)
    rcases hdisj with ⟨hy0,hTge⟩ | ⟨_,hyK,hTeq⟩
    · have hTle : (T_of F y).card ≤ U.card - 1:=deg_LU_u_le hlin hcov hyU
      have hdisj_all : ∀ a∈T_of F y,Disjoint a B:=fun a ha=>by
        by_contra hnd;rw [not_disjoint_iff] at hnd
        obtain ⟨x,hxa,hxB⟩:=hnd
        have hpos : 0 < hitB_of F B y:=card_pos.mpr
          ⟨a,mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,⟨x,mem_inter.mpr ⟨hxa,hxB⟩⟩⟩⟩
        omega
      by_cases hT1 : (T_of F y).card=U.card - 1
      · have hall2:=(T_card_eq_u_sub_one_iff hlin hcov hyU).mp hT1
        have hsub : T_of F y⊆(T_of F y).filter (·∈H):=fun a ha=>by
          refine mem_filter.mpr ⟨ha,mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩⟩
          have h1:=block_inter_B_add_inter_U B a
          have h0 : (a∩B).card=0:=card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hdisj_all a ha))
          have h2:=hall2 a ha;omega
        have:=(card_le_card hsub).trans hinj_pair;omega
      · have hT2 : (T_of F y).card=U.card - 2:=by omega
        obtain ⟨a₀,ha₀,_,hrest2⟩:=T_card_eq_u_sub_two_structure hlin hcov hyU (by change 2 ≤ U.card;omega) hT2
        have hsub : (T_of F y).erase a₀⊆(T_of F y).filter (·∈H):=fun a ha=>by
          obtain ⟨hne,haT⟩:=mem_erase.mp ha
          refine mem_filter.mpr ⟨haT,mem_filter.mpr ⟨(mem_filter.mp haT).1,?_⟩⟩
          have h1:=block_inter_B_add_inter_U B a
          have h0 : (a∩B).card=0:=card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hdisj_all a haT))
          have h2:=hrest2 a haT hne;omega
        have hce : ((T_of F y).erase a₀).card=(T_of F y).card - 1:=card_erase_of_mem ha₀
        have:=(card_le_card hsub).trans hinj_pair;omega
    · have hall2:=(T_card_eq_u_sub_one_iff hlin hcov hyU).mp hTeq
      have hdisj_eq : ((T_of F y).filter (fun a=>Disjoint a B)).card + hitB_of F B y=(T_of F y).card:=by
        have h:=card_filter_add_card_filter_not (s:=T_of F y) (fun a=>Disjoint a B)
        have heq : (T_of F y).filter (fun a=>¬ Disjoint a B)=F.filter (fun a=>y∈a∧(a∩B).Nonempty):=by
          ext a;simp only [T_of,mem_filter,not_disjoint_iff,Finset.Nonempty,mem_inter];tauto
        rw [heq] at h;exact h
      have hsub : (T_of F y).filter (fun a=>Disjoint a B)⊆(T_of F y).filter (·∈H):=fun a ha=>by
        obtain ⟨haT,hdisj⟩:=mem_filter.mp ha
        refine mem_filter.mpr ⟨haT,mem_filter.mpr ⟨(mem_filter.mp haT).1,?_⟩⟩
        have h1:=block_inter_B_add_inter_U B a
        have h0 : (a∩B).card=0:=card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hdisj)
        have h2:=hall2 a haT;omega
      have:=(card_le_card hsub).trans hinj_pair;omega
  let Matchings : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M : Finset (Finset (Fin n))=>(M : Set (Finset (Fin n))).PairwiseDisjoint id)
  have hM_ne : Matchings.Nonempty:=⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨M,hMM,hMmax⟩:=Finset.exists_max_image Matchings (fun M=>(Vcov M∩S_univ).card) hM_ne
  obtain ⟨hM_pow,hMpd⟩:=mem_filter.mp hMM
  have hMH : M⊆H:=mem_powerset.mp hM_pow
  have hVcov_sub_U : Vcov M⊆U:=fun v hv=>by
    obtain ⟨e,heM,hve⟩:=mem_Vcov_iff.mp hv;exact hH_sub_U e (hMH heM) hve
  set Zstar:=S_univ \ Vcov M
  have hZ_sub_U : Zstar⊆U:=sdiff_subset.trans (filter_subset _ _)
  have hZ_le1 : Zstar.card ≤ 1:=by
    by_contra hgt
    obtain ⟨y₁,hy₁Z,y₂,hy₂Z,hyne⟩:=Finset.one_lt_card.mp (by omega : 1 < Zstar.card)
    obtain ⟨hy₁S,hy₁V⟩:=mem_sdiff.mp hy₁Z
    obtain ⟨hy₂S,hy₂V⟩:=mem_sdiff.mp hy₂Z
    have hN_sub_V : ∀ y∈Zstar,N_H y⊆Vcov M:=fun y hyZ w hw=>by
      by_contra hwV
      obtain ⟨hyS,hyV⟩:=mem_sdiff.mp hyZ
      obtain ⟨_,hwy,hpair⟩:=mem_filter.mp hw
      let M':=insert ({y,w} : Finset (Fin n)) M
      have hM'H : M'⊆H:=Finset.insert_subset hpair hMH
      have hM'pd:=matching_insert_pair hMpd hyV hwV
      have hM'in : M'∈Matchings:=mem_filter.mpr ⟨mem_powerset.mpr hM'H,hM'pd⟩
      have hVcov_eq : Vcov M'=insert y (insert w (Vcov M)):=by
        ext z;simp only [M',Vcov,mem_biUnion,mem_insert,id_eq]
        constructor
        · rintro ⟨a,rfl | haM,hza⟩
          · rcases mem_insert.mp hza with hzy | hzw
            · exact Or.inl hzy
            · exact Or.inr (Or.inl (mem_singleton.mp hzw))
          · exact Or.inr (Or.inr ⟨a,haM,hza⟩)
        · rintro (hzy | hzw | ⟨a,haM,hza⟩)
          · exact ⟨{y,w},Or.inl rfl,hzy ▸ mem_insert_self _ _⟩
          · exact ⟨{y,w},Or.inl rfl,hzw ▸ mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨a,Or.inr haM,hza⟩
      have hsub : insert y (Vcov M∩S_univ)⊆Vcov M'∩S_univ:=fun z hz=>by
        rw [hVcov_eq];rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨mem_insert_self _ _,hyS⟩
        · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hz').1),(mem_inter.mp hz').2⟩
      have hnot : y∉Vcov M∩S_univ:=fun h=>hyV (mem_inter.mp h).1
      have hlt : (Vcov M∩S_univ).card < (Vcov M'∩S_univ).card:=by
        calc (Vcov M∩S_univ).card < (insert y (Vcov M∩S_univ)).card:=by rw [card_insert_of_notMem hnot];omega
          _ ≤ (Vcov M'∩S_univ).card:=card_le_card hsub
      have:=hMmax M' hM'in;omega
    have hper_e : ∀ e∈M,(e∩N_H y₁).card + (e∩N_H y₂).card ≤ 2:=by
      intro e heM
      obtain ⟨a,b,hab,heq⟩:=pair_eq_of_card_two (hH_card2 e (hMH heM))
      by_contra hgt2
      have hle2 : ∀ S : Finset (Fin n),(e∩S).card ≤ 2:=fun S=>(card_le_card inter_subset_left).trans (le_of_eq (hH_card2 e (hMH heM)))
      have h1pos : 1 ≤ (e∩N_H y₁).card:=by have:=hle2 (N_H y₂);omega
      have h2pos : 1 ≤ (e∩N_H y₂).card:=by have:=hle2 (N_H y₁);omega
      have hcross : (a∈N_H y₁∧b∈N_H y₂)∨(b∈N_H y₁∧a∈N_H y₂):=by
        by_contra hnc;push Not at hnc
        have ha_sub : (e∩N_H y₁).card + (e∩N_H y₂).card ≤ 2:=by
          rw [heq]
          by_cases ha1 : a∈N_H y₁ <;> by_cases hb1 : b∈N_H y₁
          · have hb2 : b∉N_H y₂:=hnc.1 ha1;have ha2 : a∉N_H y₂:=hnc.2 hb1
            have : ({a,b}∩N_H y₂).card=0:=card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z hz h2=>by
              rcases mem_insert.mp hz with rfl | hz';exact ha2 h2;exact hb2 (mem_singleton.mp hz' ▸ h2))
            have h1:=hle2 (N_H y₁);rw [heq] at h1;omega
          · have hb2 : b∉N_H y₂:=hnc.1 ha1
            have h1 : ({a,b}∩N_H y₁).card ≤ 1:=by
              refine (card_le_card (s:={a,b}∩N_H y₁) (t:={a}) fun z hz=>?_).trans (by simp)
              obtain ⟨hzab,hz1⟩:=mem_inter.mp hz
              rcases mem_insert.mp hzab with rfl | hz';exact mem_singleton_self _;exact (hb1 (mem_singleton.mp hz' ▸ hz1)).elim
            have h2 : ({a,b}∩N_H y₂).card ≤ 1:=by
              refine (card_le_card (s:={a,b}∩N_H y₂) (t:={a}) fun z hz=>?_).trans (by simp)
              obtain ⟨hzab,hz2⟩:=mem_inter.mp hz
              rcases mem_insert.mp hzab with rfl | hz';exact mem_singleton_self _;exact (hb2 (mem_singleton.mp hz' ▸ hz2)).elim
            omega
          · have ha2 : a∉N_H y₂:=hnc.2 hb1
            have h1 : ({a,b}∩N_H y₁).card ≤ 1:=by
              refine (card_le_card (s:={a,b}∩N_H y₁) (t:={b}) fun z hz=>?_).trans (by simp)
              obtain ⟨hzab,hz1⟩:=mem_inter.mp hz
              rcases mem_insert.mp hzab with rfl | hz';exact (ha1 hz1).elim;exact hz'
            have h2 : ({a,b}∩N_H y₂).card ≤ 1:=by
              refine (card_le_card (s:={a,b}∩N_H y₂) (t:={b}) fun z hz=>?_).trans (by simp)
              obtain ⟨hzab,hz2⟩:=mem_inter.mp hz
              rcases mem_insert.mp hzab with rfl | hz';exact (ha2 hz2).elim;exact hz'
            omega
          · have : ({a,b}∩N_H y₁).card=0:=card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z hz h1=>by
              rcases mem_insert.mp hz with rfl | hz';exact ha1 h1;exact hb1 (mem_singleton.mp hz' ▸ h1))
            have h2:=hle2 (N_H y₂);rw [heq] at h2;omega
        omega
      have haug : ∀ p q,p≠q → e={p,q} → p∈N_H y₁ → q∈N_H y₂ → False:=by
        intro p q hpq hepq hp1 hq2
        let M0:=M.erase e
        have hM0_pd : (M0 : Set (Finset (Fin n))).PairwiseDisjoint id:=hMpd.subset (erase_subset e M)
        have hnot_M0 : ∀ v∈({y₁,y₂,p,q} : Finset (Fin n)),v∉Vcov M0:=fun v hv hv0=>by
          obtain ⟨e',he'0,hve'⟩:=mem_Vcov_iff.mp hv0
          obtain ⟨hne',he'M⟩:=mem_erase.mp he'0
          have hvV : v∈Vcov M:=mem_Vcov_iff.mpr ⟨e',he'M,hve'⟩
          simp only [mem_insert,mem_singleton] at hv
          rcases hv with hv1 | hv2 | hv3 | hv4
          · exact hy₁V (hv1 ▸ hvV)
          · exact hy₂V (hv2 ▸ hvV)
          · exact disjoint_left.mp (hMpd heM he'M hne'.symm) (hepq ▸ mem_insert_self p {q}) (hv3 ▸ hve')
          · exact disjoint_left.mp (hMpd heM he'M hne'.symm) (hepq ▸ mem_insert_of_mem (mem_singleton_self q)) (hv4 ▸ hve')
        let M1:=insert ({y₁,p} : Finset (Fin n)) M0
        have hM1_pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
          matching_insert_pair hM0_pd (hnot_M0 y₁ (by simp)) (hnot_M0 p (by simp))
        have hy2_notM1 : y₂∉Vcov M1:=fun h=>by
          obtain ⟨e',he'1,hye'⟩:=mem_Vcov_iff.mp h
          rcases mem_insert.mp he'1 with rfl | he'0
          · rcases mem_insert.mp hye' with h1 | h2
            · exact hyne h1.symm
            · exact hy₂V (mem_singleton.mp h2 ▸ mem_Vcov_iff.mpr ⟨e,heM,hepq ▸ mem_insert_self p {q}⟩)
          · exact hnot_M0 y₂ (by simp) (mem_Vcov_iff.mpr ⟨e',he'0,hye'⟩)
        have hq_notM1 : q∉Vcov M1:=fun h=>by
          obtain ⟨e',he'1,hqe'⟩:=mem_Vcov_iff.mp h
          rcases mem_insert.mp he'1 with rfl | he'0
          · rcases mem_insert.mp hqe' with h1 | h2
            · exact hy₁V (h1 ▸ mem_Vcov_iff.mpr ⟨e,heM,hepq ▸ mem_insert_of_mem (mem_singleton_self q)⟩)
            · exact hpq (mem_singleton.mp h2).symm
          · exact hnot_M0 q (by simp) (mem_Vcov_iff.mpr ⟨e',he'0,hqe'⟩)
        let M':=insert ({y₂,q} : Finset (Fin n)) M1
        have hM'pd:=matching_insert_pair hM1_pd hy2_notM1 hq_notM1
        have hM'H : M'⊆H:=Finset.insert_subset (mem_filter.mp hq2).2.2
          (Finset.insert_subset (mem_filter.mp hp1).2.2 ((erase_subset e M).trans hMH))
        have hM'in : M'∈Matchings:=mem_filter.mpr ⟨mem_powerset.mpr hM'H,hM'pd⟩
        have hVcov_sub : insert y₁ (Vcov M∩S_univ)⊆Vcov M'∩S_univ:=fun z hz=>by
          rcases mem_insert.mp hz with hz1 | hz'
          · exact mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{y₁,p},mem_insert_of_mem (mem_insert_self _ _),hz1 ▸ mem_insert_self _ _⟩,hz1 ▸ hy₁S⟩
          · obtain ⟨hzV,hzS⟩:=mem_inter.mp hz'
            obtain ⟨e',he'M,hze'⟩:=mem_Vcov_iff.mp hzV
            refine mem_inter.mpr ⟨?_,hzS⟩
            by_cases he'e : e'=e
            · subst he'e;rw [hepq] at hze'
              rcases mem_insert.mp hze' with hzp | hz2
              · exact mem_Vcov_iff.mpr ⟨{y₁,p},mem_insert_of_mem (mem_insert_self _ _),hzp ▸ mem_insert_of_mem (mem_singleton_self _)⟩
              · exact mem_Vcov_iff.mpr ⟨{y₂,q},mem_insert_self _ _,(mem_singleton.mp hz2) ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            · exact mem_Vcov_iff.mpr ⟨e',mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨he'e,he'M⟩)),hze'⟩
        have hlt : (Vcov M∩S_univ).card < (Vcov M'∩S_univ).card:=by
          have hnot : y₁∉Vcov M∩S_univ:=fun h=>hy₁V (mem_inter.mp h).1
          calc (Vcov M∩S_univ).card < (insert y₁ (Vcov M∩S_univ)).card:=by rw [card_insert_of_notMem hnot];omega
            _ ≤ (Vcov M'∩S_univ).card:=card_le_card hVcov_sub
        have:=hMmax M' hM'in;omega
      rcases hcross with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact haug a b hab heq h1 h2
      · exact haug b a hab.symm (heq.trans (Finset.pair_comm a b)) h1 h2
    have hsum_N : ∀ y∈Zstar,(N_H y).card ≤ M.sum (fun e=>(e∩N_H y).card):=fun y hyZ=>by
      have hsub : N_H y⊆M.biUnion (fun e=>e∩N_H y):=fun w hw=>by
        obtain ⟨e,heM,hwe⟩:=mem_Vcov_iff.mp (hN_sub_V y hyZ hw)
        exact mem_biUnion.mpr ⟨e,heM,mem_inter.mpr ⟨hwe,hw⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have h1:=hsum_N y₁ hy₁Z;have h2:=hsum_N y₂ hy₂Z
    have hadd : (N_H y₁).card + (N_H y₂).card ≤ 2 * M.card:=by
      calc (N_H y₁).card + (N_H y₂).card ≤ M.sum (fun e=>(e∩N_H y₁).card) + M.sum (fun e=>(e∩N_H y₂).card):=Nat.add_le_add h1 h2
        _=M.sum (fun e=>(e∩N_H y₁).card + (e∩N_H y₂).card):=(sum_add_distrib).symm
        _ ≤ M.sum (fun _=>2):=sum_le_sum hper_e
        _=2 * M.card:=by rw [sum_const,smul_eq_mul,mul_comm]
    have hVc : (Vcov M).card=2 * M.card:=card_Vcov_two hMpd (fun e he=>hH_card2 e (hMH he))
    have hV_le : (Vcov M).card + 2 ≤ U.card:=by
      have hdisj : Disjoint (Vcov M) ({y₁,y₂} : Finset (Fin n)):=disjoint_right.mpr fun v hv=>by
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl | rfl;exact hy₁V;exact hy₂V
      have hsub : Vcov M∪{y₁,y₂}⊆U:=union_subset hVcov_sub_U
        (Finset.insert_subset (hZ_sub_U hy₁Z) (singleton_subset_iff.mpr (hZ_sub_U hy₂Z)))
      have hc:=(card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
      rw [card_pair hyne] at hc;omega
    have hd1:=hNH_card y₁ hy₁S;have hd2:=hNH_card y₂ hy₂S;omega
  have hZ_C0_odd : ∀ z∈Zstar,z∈C0_of F B → U.card % 2=1:=by
    intro z hzZ hzC0
    obtain ⟨hzS,hzV⟩:=mem_sdiff.mp hzZ
    obtain ⟨hzU,hz0,hzT⟩:=mem_filter.mp hzC0
    have hall2:=(T_card_eq_u_sub_one_iff hlin hcov hzU).mp hzT
    have hNH_eq : N_H z=U.erase z:=by
      ext w;simp only [N_H,mem_filter,mem_erase]
      refine ⟨fun ⟨hwU,hne,_⟩=>⟨hne,hwU⟩,fun ⟨hne,hwU⟩=>⟨hwU,hne,?_⟩⟩
      obtain ⟨e,heL,hze,hwe⟩:=hcov z w hne.symm
      have he_ne_B : e≠B:=fun h=>(mem_U_iff.mp hzU) (h ▸ hze)
      have he_sub : ({z,w} : Finset (Fin n))⊆e∩U:=fun v hv=>by
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl | rfl;exact mem_inter.mpr ⟨hze,hzU⟩;exact mem_inter.mpr ⟨hwe,hwU⟩
      have heF : e∈F:=mem_filter.mpr ⟨mem_erase.mpr ⟨he_ne_B,heL⟩,
        (card_pair hne.symm).symm.trans_le (card_le_card he_sub)⟩
      have heT : e∈T_of F z:=mem_filter.mpr ⟨heF,hze⟩
      have hdisj : Disjoint e B:=by
        by_contra hnd;rw [not_disjoint_iff] at hnd
        obtain ⟨x,hxe,hxB⟩:=hnd
        have hpos : 0 < hitB_of F B z:=card_pos.mpr ⟨e,mem_filter.mpr ⟨heF,hze,⟨x,mem_inter.mpr ⟨hxe,hxB⟩⟩⟩⟩
        omega
      have he2 : (e∩U).card=2:=hall2 e heT
      have hpair_eq : e={z,w}:=by
        have h1:=block_inter_B_add_inter_U B e
        change (e∩B).card + (e∩U).card=e.card at h1
        have h0 : (e∩B).card=0:=card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hdisj)
        have hsub' : ({z,w} : Finset (Fin n))⊆e:=he_sub.trans inter_subset_left
        exact (eq_of_subset_of_card_le hsub' (by rw [card_pair hne.symm];omega)).symm
      rw [← hpair_eq];exact mem_filter.mpr ⟨heF,by rw [hpair_eq,card_pair hne.symm]⟩
    have hVcov_eq : Vcov M=U.erase z:=by
      refine Finset.Subset.antisymm (fun v hv=>mem_erase.mpr ⟨fun h=>hzV (h ▸ hv),hVcov_sub_U hv⟩) ?_
      intro w hw;by_contra hwV
      have hpair : ({z,w} : Finset (Fin n))∈H:=(mem_filter.mp (hNH_eq.symm ▸ hw)).2.2
      let M':=insert ({z,w} : Finset (Fin n)) M
      have hM'in : M'∈Matchings:=mem_filter.mpr ⟨mem_powerset.mpr (Finset.insert_subset hpair hMH),
        matching_insert_pair hMpd hzV hwV⟩
      have hsub : insert z (Vcov M∩S_univ)⊆Vcov M'∩S_univ:=fun v hv=>by
        rcases mem_insert.mp hv with hvz | hv'
        · exact mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z,w},mem_insert_self _ _,hvz ▸ mem_insert_self _ _⟩,hvz ▸ hzS⟩
        · obtain ⟨hvV,hvS⟩:=mem_inter.mp hv'
          obtain ⟨e',he'M,hve'⟩:=mem_Vcov_iff.mp hvV
          exact mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨e',mem_insert_of_mem he'M,hve'⟩,hvS⟩
      have hnot : z∉Vcov M∩S_univ:=fun h=>hzV (mem_inter.mp h).1
      have hlt : (Vcov M∩S_univ).card < (Vcov M'∩S_univ).card:=by
        calc (Vcov M∩S_univ).card < (insert z (Vcov M∩S_univ)).card:=by rw [card_insert_of_notMem hnot];omega
          _ ≤ (Vcov M'∩S_univ).card:=card_le_card hsub
      have:=hMmax M' hM'in;omega
    have hVc : (Vcov M).card=2 * M.card:=card_Vcov_two hMpd (fun e he=>hH_card2 e (hMH he))
    have her : (U.erase z).card + 1=U.card:=card_erase_add_one hzU
    rw [hVcov_eq] at hVc;omega
  refine ⟨M,Zstar,hMH.trans hH_sub_F,hMpd,fun a ha=>hH_disjB a (hMH ha),hZ_sub_U,hZ_le1,hZ_C0_odd,?_⟩
  intro y hy;obtain ⟨hyS,hyNotZ⟩:=mem_sdiff.mp hy
  by_contra hnotV;exact hyNotZ (mem_sdiff.mpr ⟨hyS,hnotV⟩)
private lemma gale_ryser_slots_mono {n : ℕ}
    (U : Finset (Fin n)) (p : ℕ) (top : Fin n → ℕ) (cap : ℕ → ℕ)
    (htop : ∀ y∈U,top y ≤ p)
    (hmono : ∀ j,j + 1 < p → cap j ≤ cap (j + 1))
    (hGR : ∀ t∈Icc 1 p,U.sum (fun y=>top y - (p - t)) ≤ (Finset.range t).sum cap) :
    ∃ A : ℕ → Finset (Fin n),
      (∀ j < p,A j⊆U∧(A j).card ≤ cap j) ∧
      (∀ y∈U,((Finset.range p).filter (fun j=>y∈A j)).card=top y):=by
  classical
  induction p generalizing top cap with
  | zero =>
    refine ⟨fun _=>∅,fun _ h=>by omega,fun y hy=>?_⟩
    have:=htop y hy;simp;omega
  | succ p ih =>
    let Pos:=U.filter (fun y=>0 < top y)
    let k0:=min (cap 0) Pos.card
    let Cands:=Pos.powersetCard k0
    have hC_ne : Cands.Nonempty:=by
      obtain ⟨S,hS,hSc⟩:=exists_subset_card_eq (Nat.min_le_right (cap 0) Pos.card)
      exact ⟨S,mem_powersetCard.mpr ⟨hS,hSc⟩⟩
    obtain ⟨A0,hA0_mem,hA0_max⟩:=Finset.exists_max_image Cands (fun S=>S.sum top) hC_ne
    obtain ⟨hA0_sub_Pos,hA0_card⟩:=mem_powersetCard.mp hA0_mem
    have hA0_sub_U : A0⊆U:=hA0_sub_Pos.trans (filter_subset _ _)
    have hA0_le_cap0 : A0.card ≤ cap 0:=hA0_card.le.trans (Nat.min_le_left _ _)
    have hA0_top_ge : ∀ y∈A0,∀ z∈U \ A0,top z ≤ top y:=by
      intro y hyA z hz
      obtain ⟨hzU,hzNotA⟩:=mem_sdiff.mp hz
      by_cases hzPos : 0 < top z
      · by_contra hlt
        let S':=insert z (A0.erase y)
        have hS'sub : S'⊆Pos:=Finset.insert_subset (mem_filter.mpr ⟨hzU,hzPos⟩) ((erase_subset y A0).trans hA0_sub_Pos)
        have hz_not_er : z∉A0.erase y:=fun h=>hzNotA (mem_of_mem_erase h)
        have hS'card : S'.card=k0:=by
          rw [card_insert_of_notMem hz_not_er,card_erase_of_mem hyA,hA0_card]
          have : 0 < A0.card:=card_pos.mpr ⟨y,hyA⟩;omega
        have hS'in : S'∈Cands:=mem_powersetCard.mpr ⟨hS'sub,hS'card⟩
        have hsum1 : S'.sum top=top z + (A0.erase y).sum top:=sum_insert hz_not_er
        have hsum2 : top y + (A0.erase y).sum top=A0.sum top:=Finset.add_sum_erase A0 top hyA
        have hle:=hA0_max S' hS'in;omega
      · omega
    have hmust : ∀ y∈U,top y=p + 1 → y∈A0:=by
      intro y hyU hyP
      by_contra hyNotA
      have hA0_lt_Pos : A0.card < Pos.card:=by
        have h1 : insert y A0⊆Pos:=Finset.insert_subset (mem_filter.mpr ⟨hyU,by omega⟩) hA0_sub_Pos
        have:=card_le_card h1;rw [card_insert_of_notMem hyNotA] at this;omega
      have hA0_eq_c0 : A0.card=cap 0:=by dsimp only [k0] at hA0_card;omega
      have hall_P : ∀ x∈A0,top x=p + 1:=fun x hxA=>by
        have h1:=htop x (hA0_sub_U hxA)
        have h2:=hA0_top_ge x hxA y (mem_sdiff.mpr ⟨hyU,hyNotA⟩);omega
      have hgr1:=hGR 1 (mem_Icc.mpr ⟨le_refl _,by omega⟩)
      rw [Finset.range_one,sum_singleton] at hgr1
      have hsub : insert y A0⊆U:=Finset.insert_subset hyU hA0_sub_U
      have hsum_ge : cap 0 + 1 ≤ U.sum (fun x=>top x - (p + 1 - 1)):=by
        calc cap 0 + 1=(insert y A0).card:=by rw [card_insert_of_notMem hyNotA,hA0_eq_c0]
          _=(insert y A0).sum (fun _=>1):=by simp
          _ ≤ (insert y A0).sum (fun x=>top x - (p + 1 - 1)):=sum_le_sum fun x hx=>by
              rcases mem_insert.mp hx with rfl | hxA
              · omega
              · have:=hall_P x hxA;omega
          _ ≤ U.sum (fun x=>top x - (p + 1 - 1)):=sum_le_sum_of_subset hsub
      omega
    let top' (y : Fin n) : ℕ:=if y∈A0 then top y - 1 else top y
    have htop' : ∀ y∈U,top' y ≤ p:=fun y hyU=>by
      dsimp only [top'];split_ifs with hyA
      · have:=htop y hyU;omega
      · have h1:=htop y hyU;have hne : top y≠p + 1:=fun h=>hyA (hmust y hyU h);omega
    have hGR' : ∀ t∈Icc 1 p,U.sum (fun y=>top' y - (p - t)) ≤ (Finset.range t).sum (fun j=>cap (j + 1)):=by
      intro t ht
      obtain ⟨ht1,htp⟩:=mem_Icc.mp ht
      let θ:=p - t
      let Hθ:=U.filter (fun y=>θ + 1 ≤ top y)
      by_cases hHsub : Hθ⊆A0
      · have hsum_eq : U.sum (fun y=>top' y - θ)=U.sum (fun y=>top y - (p + 1 - t)) :=
          sum_congr rfl fun y hyU=>by
            dsimp only [top',θ]
            by_cases hyH : θ + 1 ≤ top y
            · rw [if_pos (hHsub (mem_filter.mpr ⟨hyU,hyH⟩))];dsimp only [θ] at *;omega
            · split_ifs <;> (dsimp only [θ] at *;omega)
        rw [hsum_eq]
        have hgrt:=hGR t (mem_Icc.mpr ⟨ht1,by omega⟩)
        have hmono_sum : (Finset.range t).sum cap ≤ (Finset.range t).sum (fun j=>cap (j + 1)) :=
          sum_le_sum fun j hj=>hmono j (by have:=mem_range.mp hj;omega)
        exact hgrt.trans hmono_sum
      · obtain ⟨z,hzH,hzNotA⟩:=Finset.not_subset.mp hHsub
        obtain ⟨hzU,hzge⟩:=mem_filter.mp hzH
        have hA0_sub_H : A0⊆Hθ:=fun y hyA =>
          mem_filter.mpr ⟨hA0_sub_U hyA,hzge.trans (hA0_top_ge y hyA z (mem_sdiff.mpr ⟨hzU,hzNotA⟩))⟩
        have hA0_eq_c0 : A0.card=cap 0:=by
          have hlt : A0.card < Pos.card:=by
            have h1 : insert z A0⊆Pos:=Finset.insert_subset (mem_filter.mpr ⟨hzU,by omega⟩) hA0_sub_Pos
            have:=card_le_card h1;rw [card_insert_of_notMem hzNotA] at this;omega
          dsimp only [k0] at hA0_card;omega
        have hsum_add : U.sum (fun y=>top' y - θ) + cap 0=U.sum (fun y=>top y - θ):=by
          rw [← hA0_eq_c0,← sum_sdiff hA0_sub_U,← sum_sdiff hA0_sub_U]
          have h1 : (U \ A0).sum (fun y=>top' y - θ)=(U \ A0).sum (fun y=>top y - θ) :=
            sum_congr rfl fun y hy=>by dsimp only [top'];rw [if_neg (mem_sdiff.mp hy).2]
          have h2 : A0.sum (fun y=>top' y - θ) + A0.card=A0.sum (fun y=>top y - θ):=by
            calc A0.sum (fun y=>top' y - θ) + A0.card=A0.sum (fun y=>top' y - θ) + A0.sum (fun _=>1):=by simp
              _=A0.sum (fun y=>(top' y - θ) + 1):=(sum_add_distrib).symm
              _=A0.sum (fun y=>top y - θ):=sum_congr rfl fun y hyA=>by
                  have hge:=(mem_filter.mp (hA0_sub_H hyA)).2
                  dsimp only [top'];rw [if_pos hyA];omega
          omega
        have hgrt1:=hGR (t + 1) (mem_Icc.mpr ⟨by omega,by omega⟩)
        have hθ_eq : p + 1 - (t + 1)=θ:=by dsimp only [θ];omega
        rw [hθ_eq,sum_range_succ'] at hgrt1
        dsimp only [θ] at hsum_add hgrt1;omega
    obtain ⟨A',hA'_spec,hA'_cnt⟩:=ih top' (fun j=>cap (j + 1)) htop' (fun j hj=>hmono (j + 1) (by omega)) hGR'
    let A (j : ℕ) : Finset (Fin n):=if j=0 then A0 else A' (j - 1)
    refine ⟨A,?_,?_⟩
    · intro j hj
      cases j with
      | zero=>exact ⟨hA0_sub_U,hA0_le_cap0⟩
      | succ j=>exact hA'_spec j (by omega)
    · intro y hyU
      have hfilt : (Finset.range (p + 1)).filter (fun j=>y∈A j) =
          (if y∈A0 then {0} else ∅)∪((Finset.range p).filter (fun j=>y∈A' j)).image (· + 1):=by
        ext j;simp only [mem_filter,mem_range,mem_union,mem_image]
        cases j with
        | zero =>
          simp only [A,↓reduceIte,Nat.zero_lt_succ,true_and,Nat.succ_ne_zero,and_false,exists_false,or_false]
          split_ifs with h <;> simp [h]
        | succ j =>
          simp only [A,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.add_lt_add_iff_right]
          constructor
          · intro ⟨hj,hy'⟩;exact Or.inr ⟨j,⟨hj,hy'⟩,rfl⟩
          · rintro (h0 | ⟨i,⟨hi,hy'⟩,heq⟩)
            · split_ifs at h0 <;> simp at h0
            · have hij : i=j:=by omega
              exact ⟨hij ▸ hi,hij ▸ hy'⟩
      rw [hfilt,card_union_of_disjoint (disjoint_left.mpr fun j h1 h2=>by
        obtain ⟨i,_,rfl⟩:=mem_image.mp h2;split_ifs at h1 <;> simp at h1)]
      rw [card_image_of_injective _ (fun _ _ h=>by omega),hA'_cnt y hyU]
      dsimp only [top'];split_ifs with hyA
      · have hpos:=(mem_filter.mp (hA0_sub_Pos hyA)).2;simp;omega
      · simp
private lemma gale_ryser_slots {n : ℕ}
    (U : Finset (Fin n)) (p : ℕ) (top : Fin n → ℕ) (cap : ℕ → ℕ)
    (htop : ∀ y∈U,top y ≤ p)
    (hGR : ∀ S⊆Finset.range p,S.Nonempty →
      U.sum (fun y=>top y - (p - S.card)) ≤ S.sum cap) :
    ∃ A : ℕ → Finset (Fin n),
      (∀ j < p,A j⊆U∧(A j).card ≤ cap j) ∧
      (∀ y∈U,((Finset.range p).filter (fun j=>y∈A j)).card=top y):=by
  classical
  let fcap : Fin p → ℕ:=fun i=>cap i.val
  let σ : Equiv.Perm (Fin p):=Tuple.sort fcap
  have hσ_mono : Monotone (fcap ∘ σ):=Tuple.monotone_sort fcap
  let cap' (k : ℕ) : ℕ:=if h : k < p then cap (σ ⟨k,h⟩).val else 0
  have hmono' : ∀ k,k + 1 < p → cap' k ≤ cap' (k + 1):=fun k hk=>by
    dsimp only [cap'];rw [dif_pos (by omega),dif_pos hk]
    exact hσ_mono (show (⟨k,by omega⟩ : Fin p) ≤ ⟨k + 1,hk⟩ from Nat.le_succ k)
  have hGR' : ∀ t∈Icc 1 p,U.sum (fun y=>top y - (p - t)) ≤ (Finset.range t).sum cap':=by
    intro t ht
    obtain ⟨ht1,htp⟩:=mem_Icc.mp ht
    let S : Finset ℕ:=(Finset.range t).attach.image (fun k=>(σ ⟨k.1,by have:=mem_range.mp k.2;omega⟩).val)
    have hS_sub : S⊆Finset.range p:=fun j hj=>by
      obtain ⟨k,_,rfl⟩:=mem_image.mp hj;exact mem_range.mpr (σ _).isLt
    have hS_inj : Function.Injective (fun k : {x // x∈Finset.range t}=>(σ ⟨k.1,by have:=mem_range.mp k.2;omega⟩).val) :=
      fun k₁ k₂ heq=>by
        have h1 : σ ⟨k₁.1,_⟩=σ ⟨k₂.1,_⟩:=Fin.ext heq
        have h2:=σ.injective h1
        exact Subtype.ext (congrArg Fin.val h2)
    have hS_card : S.card=t:=by
      rw [card_image_of_injective _ hS_inj,card_attach,card_range]
    have hS_sum : S.sum cap=(Finset.range t).sum cap':=by
      rw [sum_image (fun a _ b _ h=>hS_inj h)]
      calc (Finset.range t).attach.sum (fun k=>cap (σ ⟨k.1,_⟩).val)
          = (Finset.range t).attach.sum (fun k=>cap' k.1):=sum_congr rfl fun k _=>by
              dsimp only [cap'];rw [dif_pos (by have:=mem_range.mp k.2;omega)]
        _=(Finset.range t).sum cap':=sum_attach (Finset.range t) cap'
    have h1:=hGR S hS_sub (card_pos.mp (by omega))
    rwa [hS_card,hS_sum] at h1
  obtain ⟨A',hA'_spec,hA'_cnt⟩:=gale_ryser_slots_mono U p top cap' htop hmono' hGR'
  let A (j : ℕ) : Finset (Fin n):=if h : j < p then A' (σ.symm ⟨j,h⟩).val else ∅
  refine ⟨A,?_,?_⟩
  · intro j hj
    dsimp only [A];rw [dif_pos hj]
    obtain ⟨hsub,hle⟩:=hA'_spec (σ.symm ⟨j,hj⟩).val (σ.symm ⟨j,hj⟩).isLt
    dsimp only [cap'] at hle;rw [dif_pos (σ.symm ⟨j,hj⟩).isLt] at hle
    have hinv : (σ (σ.symm ⟨j,hj⟩)).val=j:=congrArg Fin.val (σ.apply_symm_apply ⟨j,hj⟩)
    rw [hinv] at hle;exact ⟨hsub,hle⟩
  · intro y hyU
    rw [← hA'_cnt y hyU]
    refine card_bij (fun j hj=>(σ.symm ⟨j,mem_range.mp (mem_filter.mp hj).1⟩).val) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjR,hyA⟩:=mem_filter.mp hj
      have hjp : j < p:=mem_range.mp hjR
      dsimp only [A] at hyA;rw [dif_pos hjp] at hyA
      exact mem_filter.mpr ⟨mem_range.mpr (σ.symm ⟨j,hjp⟩).isLt,hyA⟩
    · intro j₁ h1 j₂ h2 heq
      have h1':=Fin.ext heq
      have h2':=σ.symm.injective h1'
      exact congrArg Fin.val h2'
    · intro k hk
      obtain ⟨hkR,hyA'⟩:=mem_filter.mp hk
      have hkp : k < p:=mem_range.mp hkR
      refine ⟨(σ ⟨k,hkp⟩).val,mem_filter.mpr ⟨mem_range.mpr (σ ⟨k,hkp⟩).isLt,?_⟩,?_⟩
      · dsimp only [A];rw [dif_pos (σ ⟨k,hkp⟩).isLt]
        have : (σ.symm (σ ⟨k,hkp⟩)).val=k:=congrArg Fin.val (σ.symm_apply_apply ⟨k,hkp⟩)
        rwa [this]
      · exact congrArg Fin.val (σ.symm_apply_apply ⟨k,hkp⟩)
private lemma konig_dc_hall_gP {n : ℕ}
    (B U : Finset (Fin n)) (G_final : Finset (Fin n × Fin n))
    (Tcard rowCap C : Fin n → ℕ) (Cbound : ℕ → ℕ)
    (p K : ℕ) (hp3 : 3 ≤ p) (hpK : p ≤ K) (hKb : K < B.card)
    (hG_sub : ∀ e∈G_final,e.1∈B∧e.2∈U)
    (hG_row : ∀ x∈B,(G_final.filter (fun e=>e.1=x)).card ≤ B.card - p)
    (hG_col : ∀ y∈U,(G_final.filter (fun e=>e.2=y)).card ≤ B.card - p)
    (hrow_cap : ∀ x∈B,(G_final.filter (fun e=>e.1=x)).card ≤ rowCap x)
    (hrow_Bf_lt : ∀ k∈Finset.Ioc p K,∀ x∈B,k ≤ Tcard x →
      (G_final.filter (fun e=>e.1=x)).card < B.card + 1 - k)
    (hC_card : ∀ k∈Finset.Ioc p K,
      (U.filter (fun y=>B.card + 1 - k ≤ (G_final.filter (fun e=>e.2=y)).card)).card ≤ Cbound k)
    (hDC : ∀ k∈Finset.Ioc p K,
      (B.filter (fun x=>k ≤ Tcard x)).card + Cbound k ≤ B.card ∧
      ∀ S∈Icc 1 (Cbound k),
        B.card - (B.filter (fun x=>k ≤ Tcard x)).card + 2 ≤ S + k →
        (B.filter (fun x=>k ≤ Tcard x)).sum (fun x=>min S (rowCap x)) < S * (B.card - k + 2 - S)) :
    ∃ c : Fin n × Fin n → Fin (B.card - p),
      (∀ e∈G_final,∀ f∈G_final,e≠f → (e.1=f.1∨e.2=f.2) → c e≠c f) ∧
      (∀ s < K - p,∀ e∈G_final,p + 1 + s ≤ Tcard e.1 → (c e).val≠B.card - p - 1 - s):=by
  classical
  have _:=C
  have hstep : ∀ s ≤ K - p,∃ (Hs : Finset (Fin n × Fin n)) (cs : Fin n × Fin n → Fin (B.card - p)),
      Hs⊆G_final ∧
      (∀ x∈B,(Hs.filter (fun e=>e.1=x)).card ≤ B.card - p - s) ∧
      (∀ y∈U,(Hs.filter (fun e=>e.2=y)).card ≤ B.card - p - s) ∧
      (∀ e∈G_final \ Hs,B.card - p - s ≤ (cs e).val) ∧
      (∀ e∈G_final \ Hs,∀ f∈G_final \ Hs,e≠f → (e.1=f.1∨e.2=f.2) → cs e≠cs f) ∧
      (∀ r < s,∀ e∈G_final \ Hs,p + 1 + r ≤ Tcard e.1 → (cs e).val≠B.card - p - 1 - r):=by
    intro s hsK
    induction s with
    | zero =>
      let z0 : Fin (B.card - p):=⟨0,by omega⟩
      refine ⟨G_final,fun _=>z0,subset_rfl,
        fun x hx=>by simpa using hG_row x hx,
        fun y hy=>by simpa using hG_col y hy,
        fun e he=>by simp at he,fun e he=>by simp at he,fun _ h=>by omega⟩
    | succ s ih =>
      obtain ⟨Hs,cs,hHs_sub,hHs_row,hHs_col,hcs_lo,hcs_prop,hcs_av⟩:=ih (by omega)
      set k:=p + 1 + s
      have hk_in : k∈Finset.Ioc p K:=mem_Ioc.mpr ⟨by omega,by omega⟩
      set Δs:=B.card - p - s
      have hΔs_eq : Δs=B.card + 1 - k:=by dsimp only [Δs,k];omega
      have hΔs_pos : 1 ≤ Δs:=by dsimp only [Δs];omega
      set Bf:=B.filter (fun x=>k ≤ Tcard x)
      set B':=B \ Bf
      have hBf_sub : Bf⊆B:=filter_subset _ _
      have hB'_card : B'.card=B.card - Bf.card:=by
        have h:=card_sdiff_add_card_eq_card hBf_sub;dsimp only [B'];omega
      set Cs:=U.filter (fun y=>(Hs.filter (fun e=>e.2=y)).card=Δs)
      have hCs_le : Cs.card ≤ Cbound k:=by
        have hsub : Cs⊆U.filter (fun y=>B.card + 1 - k ≤ (G_final.filter (fun e=>e.2=y)).card):=fun y hy=>by
          obtain ⟨hyU,hyEq⟩:=mem_filter.mp hy
          have h1 : (Hs.filter (fun e=>e.2=y)).card ≤ (G_final.filter (fun e=>e.2=y)).card :=
            card_le_card (filter_subset_filter _ hHs_sub)
          exact mem_filter.mpr ⟨hyU,by omega⟩
        exact (card_le_card hsub).trans (hC_card k hk_in)
      set Rs:=B'.filter (fun x=>(Hs.filter (fun e=>e.1=x)).card=Δs)
      have hhall_L : ∀ S⊆Rs,S.card ≤ (S.biUnion fun x=>U.filter (fun y=>(x,y)∈Hs)).card:=by
        intro S hSR
        let NS:=S.biUnion fun x=>U.filter (fun y=>(x,y)∈Hs)
        let ES:=Hs.filter (fun e=>e.1∈S)
        have hES_lo : S.card * Δs ≤ ES.card:=by
          have hpart : ES.card=S.sum (fun x=>(Hs.filter (fun e=>e.1=x)).card):=by
            rw [← card_biUnion (fun x₁ _ x₂ _ hne=>disjoint_left.mpr fun e h1 h2 =>
              hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
            congr 1;ext e;simp only [ES,mem_filter,mem_biUnion]
            exact ⟨fun ⟨h1,h2⟩=>⟨e.1,h2,h1,rfl⟩,fun ⟨x,hx,h1,h2⟩=>⟨h1,h2 ▸ hx⟩⟩
          rw [hpart];calc S.card * Δs=S.sum (fun _=>Δs):=by rw [sum_const,smul_eq_mul]
            _ ≤ S.sum (fun x=>(Hs.filter (fun e=>e.1=x)).card) :=
              sum_le_sum fun x hx=>le_of_eq (mem_filter.mp (hSR hx)).2.symm
        have hES_sub : ES⊆NS.biUnion (fun y=>Hs.filter (fun e=>e.2=y)):=fun e he=>by
          obtain ⟨heHs,he1S⟩:=mem_filter.mp he
          have he2NS : e.2∈NS:=mem_biUnion.mpr ⟨e.1,he1S,
            mem_filter.mpr ⟨(hG_sub e (hHs_sub heHs)).2,heHs⟩⟩
          exact mem_biUnion.mpr ⟨e.2,he2NS,mem_filter.mpr ⟨heHs,rfl⟩⟩
        have hES_hi : ES.card ≤ NS.card * Δs:=by
          calc ES.card ≤ (NS.biUnion (fun y=>Hs.filter (fun e=>e.2=y))).card:=card_le_card hES_sub
            _ ≤ NS.sum (fun y=>(Hs.filter (fun e=>e.2=y)).card):=card_biUnion_le
            _ ≤ NS.sum (fun _=>Δs):=sum_le_sum fun y hy=>by
              obtain ⟨_,_,hyU⟩:=mem_biUnion.mp hy
              exact hHs_col y (mem_filter.mp hyU).1
            _=NS.card * Δs:=by rw [sum_const,smul_eq_mul]
        exact Nat.le_of_mul_le_mul_right (hES_lo.trans hES_hi) (by omega)
      have hhall_R : ∀ S⊆Cs,S.card ≤ (S.biUnion fun y=>B'.filter (fun x=>(x,y)∈Hs)).card:=by
        intro S hSC
        by_cases hS0 : S=∅
        · simp [hS0]
        by_cases hsmall : S.card + k ≤ B.card - Bf.card + 1
        · obtain ⟨y,hyS⟩:=nonempty_iff_ne_empty.mpr hS0
          have hyEq : (Hs.filter (fun e=>e.2=y)).card=Δs:=(mem_filter.mp (hSC hyS)).2
          let col_y:=(Hs.filter (fun e=>e.2=y)).image Prod.fst
          have hcol_y_card : col_y.card=Δs:=by
            rw [card_image_of_injOn (fun e₁ h1 e₂ h2 heq=>Prod.ext heq
              ((mem_filter.mp (mem_coe.mp h1)).2.trans (mem_filter.mp (mem_coe.mp h2)).2.symm)),hyEq]
          have hsub : col_y⊆B'.filter (fun x=>(x,y)∈Hs)∪Bf:=fun x hx=>by
            obtain ⟨e,he,rfl⟩:=mem_image.mp hx
            obtain ⟨heHs,he2⟩:=mem_filter.mp he
            have hxB:=(hG_sub e (hHs_sub heHs)).1
            by_cases hxBf : e.1∈Bf
            · exact mem_union_right _ hxBf
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxB,hxBf⟩,by rwa [← he2]⟩)
          have hle:=(card_le_card hsub).trans (card_union_le _ _)
          have h1 : (B'.filter (fun x=>(x,y)∈Hs)).card ≤ (S.biUnion fun y=>B'.filter (fun x=>(x,y)∈Hs)).card :=
            card_le_card (subset_biUnion_of_mem (fun y=>B'.filter (fun x=>(x,y)∈Hs)) hyS)
          omega
        · have hS_pos : 1 ≤ S.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
          have hS_in : S.card∈Icc 1 (Cbound k):=mem_Icc.mpr ⟨hS_pos,(card_le_card hSC).trans hCs_le⟩
          have hDC_lt:=(hDC k hk_in).2 S.card hS_in (by change B.card - Bf.card + 2 ≤ S.card + k;omega)
          change Bf.sum (fun x=>min S.card (rowCap x)) < S.card * (B.card - k + 2 - S.card) at hDC_lt
          by_contra hlt
          let NS:=S.biUnion fun y=>B'.filter (fun x=>(x,y)∈Hs)
          have hNS_le : NS.card ≤ S.card - 1:=by change ¬ S.card ≤ NS.card at hlt;omega
          let ES:=Hs.filter (fun e=>e.2∈S)
          have hES_lo : S.card * Δs ≤ ES.card:=by
            have hpart : ES.card=S.sum (fun y=>(Hs.filter (fun e=>e.2=y)).card):=by
              rw [← card_biUnion (fun y₁ _ y₂ _ hne=>disjoint_left.mpr fun e h1 h2 =>
                hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
              congr 1;ext e;simp only [ES,mem_filter,mem_biUnion]
              exact ⟨fun ⟨h1,h2⟩=>⟨e.2,h2,h1,rfl⟩,fun ⟨y,hy,h1,h2⟩=>⟨h1,h2 ▸ hy⟩⟩
            rw [hpart];calc S.card * Δs=S.sum (fun _=>Δs):=by rw [sum_const,smul_eq_mul]
              _ ≤ S.sum (fun y=>(Hs.filter (fun e=>e.2=y)).card) :=
                sum_le_sum fun y hy=>le_of_eq (mem_filter.mp (hSC hy)).2.symm
          have hNS_disj : Disjoint NS Bf:=disjoint_left.mpr fun x hxN hxBf=>by
            obtain ⟨_,_,hxF⟩:=mem_biUnion.mp hxN
            exact (mem_sdiff.mp (mem_filter.mp hxF).1).2 hxBf
          have hES_sub : ES⊆(NS∪Bf).biUnion (fun x=>ES.filter (fun e=>e.1=x)):=fun e he=>by
            obtain ⟨heHs,he2S⟩:=mem_filter.mp he
            have hxB:=(hG_sub e (hHs_sub heHs)).1
            by_cases hxBf : e.1∈Bf
            · exact mem_biUnion.mpr ⟨e.1,mem_union_right _ hxBf,mem_filter.mpr ⟨he,rfl⟩⟩
            · have hxNS : e.1∈NS:=mem_biUnion.mpr ⟨e.2,he2S,
                mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxB,hxBf⟩,heHs⟩⟩
              exact mem_biUnion.mpr ⟨e.1,mem_union_left _ hxNS,mem_filter.mpr ⟨he,rfl⟩⟩
          have hrow_le_S : ∀ x,(ES.filter (fun e=>e.1=x)).card ≤ S.card:=fun x=>by
            have hsubS : (ES.filter (fun e=>e.1=x)).image Prod.snd⊆S:=fun y hy=>by
              obtain ⟨e,he,rfl⟩:=mem_image.mp hy;exact (mem_filter.mp (mem_filter.mp he).1).2
            have hinj : Set.InjOn Prod.snd (ES.filter (fun e=>e.1=x) : Set (Fin n × Fin n)):=fun e₁ h1 e₂ h2 heq=>by
              have a1 : e₁.1=x:=(mem_filter.mp (mem_coe.mp h1)).2
              have a2 : e₂.1=x:=(mem_filter.mp (mem_coe.mp h2)).2
              exact Prod.ext (a1.trans a2.symm) heq
            exact (card_image_of_injOn hinj).symm.trans_le (card_le_card hsubS)
          have hES_hi : ES.card ≤ (S.card - 1) * S.card + Bf.sum (fun x=>min S.card (rowCap x)):=by
            calc ES.card ≤ ((NS∪Bf).biUnion (fun x=>ES.filter (fun e=>e.1=x))).card:=card_le_card hES_sub
              _ ≤ (NS∪Bf).sum (fun x=>(ES.filter (fun e=>e.1=x)).card):=card_biUnion_le
              _=NS.sum (fun x=>(ES.filter (fun e=>e.1=x)).card) + Bf.sum (fun x=>(ES.filter (fun e=>e.1=x)).card) :=
                  sum_union hNS_disj
              _ ≤ (S.card - 1) * S.card + Bf.sum (fun x=>min S.card (rowCap x)):=by
                refine Nat.add_le_add ?_ ?_
                · calc NS.sum (fun x=>(ES.filter (fun e=>e.1=x)).card) ≤ NS.sum (fun _=>S.card):=sum_le_sum fun x _=>hrow_le_S x
                    _=NS.card * S.card:=by rw [sum_const,smul_eq_mul]
                    _ ≤ (S.card - 1) * S.card:=Nat.mul_le_mul_right _ hNS_le
                · refine sum_le_sum fun x hxBf=>le_min (hrow_le_S x) ?_
                  have hsubG : ES.filter (fun e=>e.1=x)⊆G_final.filter (fun e=>e.1=x):=fun e he=>by
                    obtain ⟨heES,he1⟩:=mem_filter.mp he
                    exact mem_filter.mpr ⟨hHs_sub (mem_filter.mp heES).1,he1⟩
                  exact (card_le_card hsubG).trans (hrow_cap x (hBf_sub hxBf))
          have hS_le_q : S.card ≤ Δs:=by
            by_contra hgt
            have h0 : B.card - k + 2 - S.card=0:=by omega
            rw [h0,Nat.mul_zero] at hDC_lt;omega
          have hprod : (S.card - 1) * S.card + S.card * (B.card - k + 2 - S.card)=S.card * Δs:=by
            have h1 : (S.card - 1) * S.card=S.card * (S.card - 1):=Nat.mul_comm _ _
            rw [h1,← Nat.mul_add];congr 1;omega
          omega
      obtain ⟨fL,hfL_mem,hfL_inj⟩:=hall_inj Rs (fun x=>U.filter (fun y=>(x,y)∈Hs)) hhall_L
      obtain ⟨fR,hfR_mem,hfR_inj⟩:=hall_inj Cs (fun y=>B'.filter (fun x=>(x,y)∈Hs)) hhall_R
      let f₁ (x : Fin n) : Fin n:=if h : x∈Rs then fL ⟨x,h⟩ else x
      let g₂ (y : Fin n) : Fin n:=if h : y∈Cs then fR ⟨y,h⟩ else y
      obtain ⟨Ms,hMs_sub_Hs,hMs_ends,hMs_adj,hMs_covL,hMs_covR⟩:=mendelsohn_dulmage B' U Rs Cs Hs
        (filter_subset _ _) (filter_subset _ _)
        f₁ (fun x hx=>by dsimp only [f₁];rw [dif_pos hx];exact mem_filter.mp (hfL_mem ⟨x,hx⟩))
        (fun x₁ h1 x₂ h2 heq=>by
          have a1:=mem_coe.mp h1;have a2:=mem_coe.mp h2
          dsimp only [f₁] at heq;rw [dif_pos a1,dif_pos a2] at heq
          exact congrArg Subtype.val (hfL_inj heq))
        g₂ (fun y hy=>by dsimp only [g₂];rw [dif_pos hy];exact mem_filter.mp (hfR_mem ⟨y,hy⟩))
        (fun y₁ h1 y₂ h2 heq=>by
          have a1:=mem_coe.mp h1;have a2:=mem_coe.mp h2
          dsimp only [g₂] at heq;rw [dif_pos a1,dif_pos a2] at heq
          exact congrArg Subtype.val (hfR_inj heq))
      have hMs_B' : ∀ e∈Ms,e.1∈B':=fun e he=>(hMs_ends e he).1
      have hMs_row : ∀ e∈Ms,∀ f∈Ms,e.1=f.1 → e=f:=fun e he f hf h1=>by
        by_contra hne;exact hMs_adj e he f hf hne (Or.inl h1)
      have hMs_col : ∀ e∈Ms,∀ f∈Ms,e.2=f.2 → e=f:=fun e he f hf h2=>by
        by_contra hne;exact hMs_adj e he f hf hne (Or.inr h2)
      let Hs':=Hs \ Ms
      let col_s : Fin (B.card - p):=⟨B.card - p - 1 - s,by omega⟩
      let cs' (e : Fin n × Fin n) : Fin (B.card - p):=if e∈Ms then col_s else cs e
      have hMs_disj_prev : Disjoint Ms (G_final \ Hs) :=
        disjoint_left.mpr fun e heM heD=>(mem_sdiff.mp heD).2 (hMs_sub_Hs heM)
      have hsdiff_eq : G_final \ Hs'=(G_final \ Hs)∪Ms:=by
        ext e;simp only [Hs',mem_sdiff,mem_union]
        constructor
        · rintro ⟨heG,hnot⟩
          by_cases heHs : e∈Hs
          · exact Or.inr (by by_contra hM;exact hnot ⟨heHs,hM⟩)
          · exact Or.inl ⟨heG,heHs⟩
        · rintro (⟨heG,hnot⟩ | heM)
          · exact ⟨heG,fun ⟨h1,_⟩=>hnot h1⟩
          · exact ⟨hHs_sub (hMs_sub_Hs heM),fun ⟨_,hnot⟩=>hnot heM⟩
      refine ⟨Hs',cs',sdiff_subset.trans hHs_sub,?_,?_,?_,?_,?_⟩
      · intro x hxB
        by_cases hxBf : x∈Bf
        · have h1 : (Hs'.filter (fun e=>e.1=x)).card ≤ (G_final.filter (fun e=>e.1=x)).card :=
            card_le_card (filter_subset_filter _ (sdiff_subset.trans hHs_sub))
          have h2:=hrow_Bf_lt k hk_in x hxB (mem_filter.mp hxBf).2;omega
        · have hxB' : x∈B':=mem_sdiff.mpr ⟨hxB,hxBf⟩
          by_cases hxR : x∈Rs
          · obtain ⟨eM,heMM,heM1⟩:=hMs_covL x hxR
            have heIn : eM∈Hs.filter (fun e=>e.1=x):=mem_filter.mpr ⟨hMs_sub_Hs heMM,heM1⟩
            have hsub : Hs'.filter (fun e=>e.1=x)⊆(Hs.filter (fun e=>e.1=x)).erase eM:=fun e he=>by
              obtain ⟨he',he1⟩:=mem_filter.mp he;obtain ⟨heHs,heNotM⟩:=mem_sdiff.mp he'
              exact mem_erase.mpr ⟨fun heq=>heNotM (heq ▸ heMM),mem_filter.mpr ⟨heHs,he1⟩⟩
            have h1:=card_le_card hsub;have h2:=card_erase_add_one heIn
            have h3:=(mem_filter.mp hxR).2;dsimp only [Δs] at h3;omega
          · have hne : (Hs.filter (fun e=>e.1=x)).card≠Δs:=fun h=>hxR (mem_filter.mpr ⟨hxB',h⟩)
            have h1 : (Hs'.filter (fun e=>e.1=x)).card ≤ (Hs.filter (fun e=>e.1=x)).card :=
              card_le_card (filter_subset_filter _ sdiff_subset)
            have h2:=hHs_row x hxB;dsimp only [Δs] at hne;omega
      · intro y hyU
        by_cases hyC : y∈Cs
        · obtain ⟨eM,heMM,heM2⟩:=hMs_covR y hyC
          have heIn : eM∈Hs.filter (fun e=>e.2=y):=mem_filter.mpr ⟨hMs_sub_Hs heMM,heM2⟩
          have hsub : Hs'.filter (fun e=>e.2=y)⊆(Hs.filter (fun e=>e.2=y)).erase eM:=fun e he=>by
            obtain ⟨he',he2⟩:=mem_filter.mp he;obtain ⟨heHs,heNotM⟩:=mem_sdiff.mp he'
            exact mem_erase.mpr ⟨fun heq=>heNotM (heq ▸ heMM),mem_filter.mpr ⟨heHs,he2⟩⟩
          have h1:=card_le_card hsub;have h2:=card_erase_add_one heIn
          have h3:=(mem_filter.mp hyC).2;dsimp only [Δs] at h3;omega
        · have hne : (Hs.filter (fun e=>e.2=y)).card≠Δs:=fun h=>hyC (mem_filter.mpr ⟨hyU,h⟩)
          have h1 : (Hs'.filter (fun e=>e.2=y)).card ≤ (Hs.filter (fun e=>e.2=y)).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have h2:=hHs_col y hyU;dsimp only [Δs] at hne;omega
      · intro e he;rw [hsdiff_eq] at he
        rcases mem_union.mp he with heP | heM
        · dsimp only [cs'];rw [if_neg (disjoint_right.mp hMs_disj_prev heP)]
          have:=hcs_lo e heP;omega
        · dsimp only [cs'];rw [if_pos heM];dsimp only [col_s];omega
      · intro e he f hf hne hadj;rw [hsdiff_eq] at he hf
        rcases mem_union.mp he with heP | heM <;> rcases mem_union.mp hf with hfP | hfM
        · dsimp only [cs'];rw [if_neg (disjoint_right.mp hMs_disj_prev heP),if_neg (disjoint_right.mp hMs_disj_prev hfP)]
          exact hcs_prop e heP f hfP hne hadj
        · dsimp only [cs'];rw [if_neg (disjoint_right.mp hMs_disj_prev heP),if_pos hfM]
          intro heq;have h1:=hcs_lo e heP;have h2:=congrArg Fin.val heq;dsimp only [col_s] at h2;omega
        · dsimp only [cs'];rw [if_pos heM,if_neg (disjoint_right.mp hMs_disj_prev hfP)]
          intro heq;have h1:=hcs_lo f hfP;have h2:=congrArg Fin.val heq;dsimp only [col_s] at h2;omega
        · rcases hadj with h1 | h2
          · exact (hne (hMs_row e heM f hfM h1)).elim
          · exact (hne (hMs_col e heM f hfM h2)).elim
      · intro r hr e he hTr;rw [hsdiff_eq] at he
        rcases mem_union.mp he with heP | heM
        · dsimp only [cs'];rw [if_neg (disjoint_right.mp hMs_disj_prev heP)]
          by_cases hrs : r < s
          · exact hcs_av r hrs e heP hTr
          · have:=hcs_lo e heP;omega
        · dsimp only [cs'];rw [if_pos heM]
          by_cases hrs : r=s
          · subst hrs
            have hxB':=hMs_B' e heM
            exact ((mem_sdiff.mp hxB').2 (mem_filter.mpr ⟨(mem_sdiff.mp hxB').1,hTr⟩)).elim
          · dsimp only [col_s];omega
  obtain ⟨HK,cK,hHK_sub,hHK_row,hHK_col,hcK_lo,hcK_prop,hcK_av⟩:=hstep (K - p) (le_refl (K - p))
  have hHK_row_all : ∀ x : Fin n,(HK.filter (fun e=>e.1=x)).card ≤ B.card - K:=fun x=>by
    by_cases hxB : x∈B
    · have:=hHK_row x hxB;omega
    · convert Nat.zero_le _
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h1=>hxB (h1 ▸ (hG_sub e (hHK_sub he)).1))
  have hHK_col_all : ∀ y : Fin n,(HK.filter (fun e=>e.2=y)).card ≤ B.card - K:=fun y=>by
    by_cases hyU : y∈U
    · have:=hHK_col y hyU;omega
    · convert Nat.zero_le _
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h2=>hyU (h2 ▸ (hG_sub e (hHK_sub he)).2))
  obtain ⟨cBase,hcB_row,hcB_col⟩:=E19AsympBlock.bipartite_edge_coloring HK (B.card - K) hHK_row_all hHK_col_all
  let c (e : Fin n × Fin n) : Fin (B.card - p) :=
    if h : e∈HK then ⟨(cBase ⟨e,h⟩).val,by have:=(cBase ⟨e,h⟩).isLt;omega⟩ else cK e
  refine ⟨c,?_,?_⟩
  · intro e heG f hfG hne hadj
    by_cases heK : e∈HK <;> by_cases hfK : f∈HK
    · dsimp only [c];rw [dif_pos heK,dif_pos hfK];intro heq
      have hval:=congrArg Fin.val heq;dsimp only at hval
      rcases hadj with h1 | h2
      · exact hcB_row ⟨e,heK⟩ ⟨f,hfK⟩ (fun h=>hne (congrArg Subtype.val h)) h1 (Fin.ext hval)
      · exact hcB_col ⟨e,heK⟩ ⟨f,hfK⟩ (fun h=>hne (congrArg Subtype.val h)) h2 (Fin.ext hval)
    · dsimp only [c];rw [dif_pos heK,dif_neg hfK];intro heq
      have h1:=(cBase ⟨e,heK⟩).isLt;have h2:=hcK_lo f (mem_sdiff.mpr ⟨hfG,hfK⟩)
      have hval:=congrArg Fin.val heq;dsimp only at hval;omega
    · dsimp only [c];rw [dif_neg heK,dif_pos hfK];intro heq
      have h1:=hcK_lo e (mem_sdiff.mpr ⟨heG,heK⟩);have h2:=(cBase ⟨f,hfK⟩).isLt
      have hval:=congrArg Fin.val heq;dsimp only at hval;omega
    · dsimp only [c];rw [dif_neg heK,dif_neg hfK]
      exact hcK_prop e (mem_sdiff.mpr ⟨heG,heK⟩) f (mem_sdiff.mpr ⟨hfG,hfK⟩) hne hadj
  · intro s hs e heG hTs
    by_cases heK : e∈HK
    · dsimp only [c];rw [dif_pos heK];dsimp only;have:=(cBase ⟨e,heK⟩).isLt;omega
    · dsimp only [c];rw [dif_neg heK];exact hcK_av s hs e (mem_sdiff.mpr ⟨heG,heK⟩) hTs
private lemma extend_F0_to_F_C0 {n q0 : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (_hB : B∈L) (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    (h2B : n ≤ 2 * B.card) (hu4 : 4 ≤ (U_of B).card) (hq0 : q0 ≤ n - 1)
    (d0 : Finset (Fin n) → Fin q0)
    (hd0 : ∀ a∈(LU_of L B).filter (fun a=>Disjoint a (C0_of (LU_of L B) B)),
      ∀ c∈(LU_of L B).filter (fun a=>Disjoint a (C0_of (LU_of L B) B)),
      a≠c → (a∩c).Nonempty → d0 a≠d0 c) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      ∀ a∈LU_of L B,∀ c∈LU_of L B,a≠c → (a∩c).Nonempty → d a≠d c:=by
  classical
  set U:=U_of B
  set F:=LU_of L B
  set C0:=C0_of F B
  set F0:=F.filter (fun a=>Disjoint a C0)
  have hUn : U.card + B.card=n:=card_U_add_card_B B
  let lift (a : Finset (Fin n)) : Fin (n - 1):=⟨(d0 a).val,by have:=(d0 a).isLt;omega⟩
  have hlift : ∀ a∈F0,∀ c∈F0,a≠c → (a∩c).Nonempty → lift a≠lift c :=
    fun a ha c hc hne hmeet heq=>by
      have hv : (lift a).val=(lift c).val:=congrArg Fin.val heq
      exact hd0 a ha c hc hne hmeet (Fin.ext hv)
  let Fextra:=F \ F0
  let es:=Fextra.toList
  have hF_eq : F0∪es.toFinset=F:=by
    ext a;simp only [es,Fextra,F0,mem_union,List.mem_toFinset,mem_toList,mem_sdiff,mem_filter]
    exact ⟨fun h=>h.elim (fun h1=>h1.1) (fun h2=>h2.1),
      fun h=>by by_cases hd : Disjoint a C0;exact Or.inl ⟨h,hd⟩;exact Or.inr ⟨h,fun h'=>hd h'.2⟩⟩
  obtain ⟨d,_,hd_prop⟩:=greedy_color_extra_blocks F0 lift hlift es (Finset.nodup_toList _)
    (fun e he=>(mem_sdiff.mp (mem_toList.mp he)).2)
    (fun e he=>by
      rw [hF_eq]
      obtain ⟨heF,heNot0⟩:=mem_sdiff.mp (mem_toList.mp he)
      have hnd : ¬ Disjoint e C0:=fun h=>heNot0 (mem_filter.mpr ⟨heF,h⟩)
      obtain ⟨y,hye,hyC0⟩:=not_disjoint_iff.mp hnd
      obtain ⟨hyU,hy0,hyT⟩:=mem_filter.mp hyC0
      have hall2:=(T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT
      have he_disjB : Disjoint e B:=by
        by_contra hndB;obtain ⟨x,hxe,hxB⟩:=not_disjoint_iff.mp hndB
        have hpos : 0 < hitB_of F B y:=card_pos.mpr ⟨e,mem_filter.mpr ⟨heF,hye,⟨x,mem_inter.mpr ⟨hxe,hxB⟩⟩⟩⟩
        omega
      have he2 : e.card=2:=by
        have h1:=block_inter_B_add_inter_U B e
        change (e∩B).card + (e∩U).card=e.card at h1
        have h0 : (e∩B).card=0:=card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp he_disjB)
        have h2 : (e∩U).card=2:=hall2 e (mem_filter.mpr ⟨heF,hye⟩);omega
      obtain ⟨u₁,u₂,hne,heeq⟩:=pair_eq_of_card_two he2
      have hu1U : u₁∈U:=mem_U_iff.mpr (disjoint_left.mp he_disjB (heeq ▸ mem_insert_self _ _))
      have hu2U : u₂∈U:=mem_U_iff.mpr (disjoint_left.mp he_disjB (heeq ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hsub : (F.erase e).filter (fun a=>(a∩e).Nonempty)⊆(T_of F u₁).erase e∪(T_of F u₂).erase e:=fun a ha=>by
        obtain ⟨haer,⟨v,hv⟩⟩:=mem_filter.mp ha
        obtain ⟨hane,haF⟩:=mem_erase.mp haer
        obtain ⟨hva,hve⟩:=mem_inter.mp hv
        rw [heeq] at hve;rcases mem_insert.mp hve with rfl | hv2
        · exact mem_union_left _ (mem_erase.mpr ⟨hane,mem_filter.mpr ⟨haF,hva⟩⟩)
        · rw [mem_singleton.mp hv2] at hva
          exact mem_union_right _ (mem_erase.mpr ⟨hane,mem_filter.mpr ⟨haF,hva⟩⟩)
      have h1:=(card_le_card hsub).trans (card_union_le _ _)
      have heT1 : e∈T_of F u₁:=mem_filter.mpr ⟨heF,heeq ▸ mem_insert_self _ _⟩
      have heT2 : e∈T_of F u₂:=mem_filter.mpr ⟨heF,heeq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      have hc1:=card_erase_add_one heT1;have hc2:=card_erase_add_one heT2
      have hd1 : (T_of F u₁).card ≤ U.card - 1:=deg_LU_u_le hlin hcov hu1U
      have hd2 : (T_of F u₂).card ≤ U.card - 1:=deg_LU_u_le hlin hcov hu2U
      omega)
  rw [hF_eq] at hd_prop;exact ⟨d,hd_prop⟩
set_option maxHeartbeats 1600000 in
private lemma color_G_mdirac_gP {n : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B∈L) (hsize : ∀ a∈L,2 ≤ a.card)
    (hlin : ∀ a∈L,∀ c∈L,a≠c → (a∩c).card ≤ 1)
    (hcov : ∀ i j : Fin n,i≠j → ∃ e∈L,i∈e∧j∈e)
    (K p : ℕ) (hp3 : 3 ≤ p) (hpK : p ≤ K) (h2B : n ≤ 2 * B.card)
    (hu7 : 7 ≤ (U_of B).card) (hKu : 2 * K ≤ (U_of B).card)
    (hdb : ∀ x∈B,(T_of (LU_of L B) x).card ≤ K)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd_prop : ∀ a∈LU_of L B,∀ c∈LU_of L B,a≠c → (a∩c).Nonempty → d a≠d c)
    (hGR : ∀ S⊆Finset.range p,S.Nonempty →
      (if 2 ≤ S.card then
        (C0_of (LU_of L B) B).card + 1 +
          (Ico 2 S.card).sum (fun m=>((U_of B).filter (fun y=>hitB_of (LU_of L B) B y < m)).card)
      else min (C0_of (LU_of L B) B).card ((U_of B).card % 2)) ≤
      S.sum (fun j=>B.card - (B.filter (fun x=>j + 1 ≤ (T_of (LU_of L B) x).card)).card -
        min (p - 1) ((B.filter (fun x=>1 ≤ (T_of (LU_of L B) x).card)).card -
          (B.filter (fun x=>j + 1 ≤ (T_of (LU_of L B) x).card)).card + j)))
    (hDC : ∀ k∈Finset.Ioc p K,
      let C:=((U_of B).filter (fun y=>hitB_of (LU_of L B) B y < k - 1)).card + 1
      (B.filter (fun x=>k ≤ (T_of (LU_of L B) x).card)).card + C ≤ B.card ∧
      ∀ S∈Icc 1 C,
        B.card - (B.filter (fun x=>k ≤ (T_of (LU_of L B) x).card)).card + 2 ≤ S + k →
        (B.filter (fun x=>k ≤ (T_of (LU_of L B) x).card)).sum
          (fun x=>min S ((U_of B).card - 2 * (T_of (LU_of L B) x).card)) <
          S * (B.card - k + 2 - S)) :
    ∃ c : L → Fin n,∀ A C : L,A≠C → (A.1∩C.1).Nonempty → c A≠c C:=by
  classical
  set U:=U_of B
  set F:=LU_of L B
  set G:=crossG L B
  set D0:=D0_of F B
  set C0:=C0_of F B
  set B0:=B0_of F B
  have hUn : U.card + B.card=n:=card_U_add_card_B B
  have hub : U.card ≤ B.card:=by omega
  have hG_sub : ∀ e∈G,e.1∈B∧e.2∈U:=fun e he=>mem_product.mp (mem_filter.mp he).1
  have hn0 : 0 < n:=by omega
  have : Nonempty (Fin n):=⟨⟨0,hn0⟩⟩
  obtain ⟨M,Zstar,hMF,hMpd,hMdisjB,hZ_sub_U,hZ_le1,hZ_C0_odd,hScov⟩ :=
    exists_mdirac_matching L B hB hlin hcov K (by omega) hu7 hKu
  let R (v : Fin n) : Finset (Finset (Fin n)):=(F \ M).filter (fun a=>v∈a)
  let bot (y : Fin n) : ℕ :=
    if y∈D0 \ C0 then (if y∈Zstar then 1 else 2)
    else if hitB_of F B y ≤ K - 1 then (if y∈Zstar then 0 else 1)
    else 0
  have hbot_le2 : ∀ y,bot y ≤ 2:=fun y=>by dsimp only [bot];split_ifs <;> omega
  have hRy_bound : ∀ y∈U,(R y).card + bot y ≤ U.card - 1:=by
    intro y hyU
    have hTle : (T_of F y).card ≤ U.card - 1:=deg_LU_u_le hlin hcov hyU
    have hR_le_T : (R y).card ≤ (T_of F y).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hR_sub1 : y∈Vcov M → (R y).card + 1 ≤ (T_of F y).card:=fun hyV=>by
      obtain ⟨a,haM,hya⟩:=mem_Vcov_iff.mp hyV
      have haT : a∈T_of F y:=mem_filter.mpr ⟨hMF haM,hya⟩
      have hsub : R y⊆(T_of F y).erase a:=fun c hc=>by
        obtain ⟨hcFM,hyc⟩:=mem_filter.mp hc
        obtain ⟨hcF,hcNotM⟩:=mem_sdiff.mp hcFM
        exact mem_erase.mpr ⟨fun heq=>hcNotM (heq ▸ haM),mem_filter.mpr ⟨hcF,hyc⟩⟩
      have h1:=card_le_card hsub;have h2:=card_erase_add_one haT;omega
    dsimp only [bot]
    split_ifs with hDC hZ1 hK1 hZ2
    · have hyD:=(mem_sdiff.mp hDC).1;have hyNotC:=(mem_sdiff.mp hDC).2
      have hne : (T_of F y).card≠U.card - 1:=fun h =>
        hyNotC (mem_filter.mpr ⟨hyU,(mem_filter.mp hyD).2,h⟩)
      omega
    · have hyD:=(mem_sdiff.mp hDC).1;have hyNotC:=(mem_sdiff.mp hDC).2
      have hy0:=(mem_filter.mp hyD).2
      have hne : (T_of F y).card≠U.card - 1:=fun h =>
        hyNotC (mem_filter.mpr ⟨hyU,hy0,h⟩)
      by_cases hT2 : U.card - 2 ≤ (T_of F y).card
      · have hyV : y∈Vcov M:=hScov (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyU,Or.inl ⟨hy0,hT2⟩⟩,hZ1⟩)
        have:=hR_sub1 hyV;omega
      · omega
    · omega
    · by_cases hT1 : (T_of F y).card=U.card - 1
      · have hyV : y∈Vcov M:=by
          by_cases hy0 : hitB_of F B y=0
          · exact hScov (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyU,Or.inl ⟨hy0,by change U.card - 2 ≤ (T_of F y).card;omega⟩⟩,hZ2⟩)
          · exact hScov (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyU,Or.inr ⟨by change 1 ≤ hitB_of F B y;omega,hK1,hT1⟩⟩,hZ2⟩)
        have:=hR_sub1 hyV;omega
      · omega
    · omega
  have hRx_le : ∀ x∈B,(R x).card ≤ (T_of F x).card:=fun x _ =>
    card_le_card (filter_subset_filter _ sdiff_subset)
  let top (y : Fin n) : ℕ:=p - hitB_of F B y - bot y
  have htop_le_p : ∀ y∈U,top y ≤ p:=fun y _=>by dsimp only [top];omega
  have htop_sum : ∀ t∈Icc 1 p,
      U.sum (fun y=>top y - (p - t)) ≤
        if 2 ≤ t then C0.card + 1 + (Ico 2 t).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card)
        else min C0.card (U.card % 2):=by
    intro t ht
    obtain ⟨ht1,htp⟩:=mem_Icc.mp ht
    by_cases ht2 : 2 ≤ t
    · rw [if_pos ht2]
      let base (y : Fin n) : ℕ:=(if y∈C0 then 1 else 0) + ((Ico 2 t).filter (fun m=>hitB_of F B y < m)).card
      have hpoint : ∀ y∈U,top y - (p - t) ≤ base y + (if y∈Zstar then 1 else 0):=by
        intro y hyU
        have hIco : ((Ico 2 t).filter (fun m=>hitB_of F B y < m)).card =
            if hitB_of F B y=0 then t - 2 else (t - 1) - hitB_of F B y:=by
          by_cases h0 : hitB_of F B y=0
          · rw [if_pos h0]
            have heq : (Ico 2 t).filter (fun m=>hitB_of F B y < m)=Ico 2 t :=
              filter_true_of_mem fun m hm=>by have:=(mem_Ico.mp hm).1;omega
            rw [heq,Nat.card_Ico]
          · rw [if_neg h0]
            have heq : (Ico 2 t).filter (fun m=>hitB_of F B y < m)=Ico (hitB_of F B y + 1) t:=by
              ext m;simp only [mem_filter,mem_Ico];omega
            rw [heq,Nat.card_Ico];omega
        dsimp only [top,bot,base];rw [hIco]
        by_cases hDC : y∈D0 \ C0
        · have hy0:=(mem_filter.mp (mem_sdiff.mp hDC).1).2
          have hnotC:=(mem_sdiff.mp hDC).2
          rw [if_pos hDC,if_neg hnotC,if_pos hy0];split_ifs <;> omega
        · rw [if_neg hDC]
          by_cases hyC : y∈C0
          · have hy0:=(mem_filter.mp hyC).2.1
            rw [if_pos hyC,if_pos hy0,if_pos (by omega : hitB_of F B y ≤ K - 1)];split_ifs <;> omega
          · rw [if_neg hyC]
            have hy0_ne : hitB_of F B y≠0:=fun h0 =>
              hDC (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyU,h0⟩,hyC⟩)
            rw [if_neg hy0_ne]
            by_cases hK1 : hitB_of F B y ≤ K - 1
            · rw [if_pos hK1];split_ifs <;> omega
            · rw [if_neg hK1];split_ifs <;> omega
      have hsum_le : U.sum (fun y=>top y - (p - t)) ≤ U.sum base + U.sum (fun y=>if y∈Zstar then 1 else 0):=by
        rw [← sum_add_distrib];exact sum_le_sum hpoint
      have hZ_sum : U.sum (fun y=>if y∈Zstar then 1 else 0) ≤ 1:=by
        rw [← card_filter];have hsub : U.filter (·∈Zstar)⊆Zstar:=fun y hy=>(mem_filter.mp hy).2
        exact (card_le_card hsub).trans hZ_le1
      have hbase_eq : U.sum base=C0.card + (Ico 2 t).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card):=by
        dsimp only [base];rw [sum_add_distrib]
        have h1 : U.sum (fun y=>if y∈C0 then 1 else 0)=C0.card:=by
          rw [← card_filter];congr 1;ext y;simp only [mem_filter]
          exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
        have h2 : U.sum (fun y=>((Ico 2 t).filter (fun m=>hitB_of F B y < m)).card) =
            (Ico 2 t).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card):=by
          simp_rw [card_filter];exact sum_comm
        omega
      omega
    · have ht_eq : t=1:=by omega
      subst ht_eq;rw [if_neg (by omega)]
      have hpoint : ∀ y∈U,top y - (p - 1) ≤ if y∈C0∧y∈Zstar then 1 else 0:=by
        intro y hyU;dsimp only [top,bot]
        by_cases hCZ : y∈C0∧y∈Zstar
        · rw [if_pos hCZ]
          have hy0:=(mem_filter.mp hCZ.1).2.1
          have hnotDC : y∉D0 \ C0:=fun h=>(mem_sdiff.mp h).2 hCZ.1
          rw [if_neg hnotDC,if_pos (by omega : hitB_of F B y ≤ K - 1),if_pos hCZ.2];omega
        · rw [if_neg hCZ]
          by_cases hDC : y∈D0 \ C0
          · rw [if_pos hDC];split_ifs <;> omega
          · rw [if_neg hDC]
            by_cases hyC : y∈C0
            · have hy0:=(mem_filter.mp hyC).2.1
              have hyNotZ : y∉Zstar:=fun hZ=>hCZ ⟨hyC,hZ⟩
              rw [if_pos (by omega : hitB_of F B y ≤ K - 1),if_neg hyNotZ];omega
            · have hy0_ne : hitB_of F B y≠0:=fun h0 =>
                hDC (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hyU,h0⟩,hyC⟩)
              split_ifs <;> omega
      have h1:=sum_le_sum hpoint
      rw [← card_filter] at h1
      by_cases hex : (U.filter (fun y=>y∈C0∧y∈Zstar)).Nonempty
      · obtain ⟨z,hz⟩:=hex
        obtain ⟨_,hzC0,hzZ⟩:=mem_filter.mp hz
        have hodd : U.card % 2=1:=hZ_C0_odd z hzZ hzC0
        have hcpos : 1 ≤ C0.card:=card_pos.mpr ⟨z,hzC0⟩
        have hle1 : (U.filter (fun y=>y∈C0∧y∈Zstar)).card ≤ 1 :=
          (card_le_card fun y hy=>(mem_filter.mp hy).2.2).trans hZ_le1
        omega
      · rw [not_nonempty_iff_eq_empty.mp hex,card_empty] at h1;omega
  let cap (j : ℕ) : ℕ :=
    B.card - (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card -
      min (p - 1) ((B.filter (fun x=>1 ≤ (T_of F x).card)).card -
        (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card + j)
  obtain ⟨A,hA_spec,hA_cnt⟩:=gale_ryser_slots U p top cap htop_le_p (fun S hS hSne=>by
    have hSc_in : S.card∈Icc 1 p:=mem_Icc.mpr
      ⟨card_pos.mpr hSne,(card_le_card hS).trans (by rw [card_range])⟩
    exact (htop_sum S.card hSc_in).trans (hGR S hS hSne))
  let Rrow (j : ℕ) : Finset (Fin n):=B.filter (fun x=>(T_of F x).card ≤ j)
  have hRrow_card : ∀ j,(Rrow j).card=B.card - (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card:=fun j=>by
    have h:=card_filter_add_card_filter_not (s:=B) (fun x=>j + 1 ≤ (T_of F x).card)
    have heq : B.filter (fun x=>¬ j + 1 ≤ (T_of F x).card)=Rrow j:=by
      ext x;simp only [Rrow,mem_filter];constructor <;> (rintro ⟨hx,h'⟩;exact ⟨hx,by omega⟩)
    rw [heq] at h;omega
  have hRrow_sdiff_B0 : ∀ j,(Rrow j \ B0).card =
      (B.filter (fun x=>1 ≤ (T_of F x).card)).card - (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card:=fun j=>by
    have hB0_sub : B0⊆Rrow j:=fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,by have:=(mem_filter.mp hx).2;omega⟩
    have h1:=card_sdiff_add_card_eq_card hB0_sub
    have hB0_eq : B0.card=B.card - (B.filter (fun x=>1 ≤ (T_of F x).card)).card:=by
      have h:=card_filter_add_card_filter_not (s:=B) (fun x=>1 ≤ (T_of F x).card)
      have heq : B.filter (fun x=>¬ 1 ≤ (T_of F x).card)=B0:=by
        ext x;simp only [B0,B0_of,mem_filter];constructor <;> (rintro ⟨hx,h'⟩;exact ⟨hx,by omega⟩)
      rw [heq] at h;omega
    have h2:=hRrow_card j
    have h3 : (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card ≤ (B.filter (fun x=>1 ≤ (T_of F x).card)).card :=
      card_le_card fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,by have:=(mem_filter.mp hx).2;omega⟩
    have h4 : (B.filter (fun x=>1 ≤ (T_of F x).card)).card ≤ B.card:=card_le_card (filter_subset _ _)
    omega
  have hbuild_M : ∀ k ≤ p,∃ fM : ℕ → Finset (Fin n × Fin n),
      (∀ j < k,fM j⊆G∧(∀ e∈fM j,e.1∈Rrow j∧e.2∈A j) ∧
        (∀ e∈fM j,∀ f∈fM j,e.1=f.1 → e=f) ∧
        (∀ e∈fM j,∀ f∈fM j,e.2=f.2 → e=f) ∧
        (∀ y∈A j,∃ e∈fM j,e.2=y)) ∧
      (∀ j₁ < k,∀ j₂ < k,j₁≠j₂ → Disjoint (fM j₁) (fM j₂)):=by
    intro k hk
    induction k with
    | zero=>exact ⟨fun _=>∅,fun _ h=>by omega,fun _ h=>by omega⟩
    | succ k ih =>
      obtain ⟨fM,hfM_spec,hfM_disj⟩:=ih (by omega)
      let Prev:=(Finset.range k).biUnion fM
      have hdeg : ∀ y∈A k,(A k).card ≤ ((Rrow k).filter (fun x=>(x,y)∈G \ Prev)).card:=by
        intro y hyAk
        have hyU:=(hA_spec k (by omega)).1 hyAk
        let missG:=(Rrow k).filter (fun x=>(x,y)∉G)
        let missP:=(Rrow k).filter (fun x=>(x,y)∈Prev)
        have hmissG_sub1 : missG⊆B.filter (fun x=>(x,y)∉G) :=
          filter_subset_filter _ (filter_subset _ _)
        have hmissG_sub2 : missG⊆Rrow k \ B0:=fun x hx=>by
          obtain ⟨hxR,hnotG⟩:=mem_filter.mp hx
          refine mem_sdiff.mpr ⟨hxR,fun hxB0=>hnotG (B0_complete_crossG hB hlin hcov hxB0 hyU)⟩
        have hmissG_le_h : missG.card ≤ hitB_of F B y:=by
          have hcol:=col_crossG_card hB hsize hlin hcov hyU
          have hpart:=card_filter_add_card_filter_not (s:=B) (fun x=>(x,y)∈G)
          have hbij : (B.filter (fun x=>(x,y)∈G)).card=(col G y).card :=
            card_bij (fun x _=>(x,y)) (fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩)
              (fun _ _ _ _ h=>(Prod.mk.inj h).1) (fun e he=>by
                obtain ⟨heG,he2⟩:=mem_filter.mp he
                exact ⟨e.1,mem_filter.mpr ⟨(hG_sub e heG).1,by rwa [← he2]⟩,Prod.ext rfl he2.symm⟩)
          have h1:=card_le_card hmissG_sub1
          change (col G y).card + hitB_of F B y=B.card at hcol;omega
        have hmissG_le_sdiff : missG.card ≤ (Rrow k \ B0).card:=card_le_card hmissG_sub2
        have hmissP_le : missP.card ≤ ((Finset.range k).filter (fun j=>y∈A j)).card:=by
          have hsub : missP⊆((Finset.range k).filter (fun j=>y∈A j)).biUnion (fun j=>((fM j).filter (fun e=>e.2=y)).image Prod.fst):=by
            intro x hx;obtain ⟨_,hxP⟩:=mem_filter.mp hx
            obtain ⟨j,hjR,hxy⟩:=mem_biUnion.mp hxP
            have hjk:=mem_range.mp hjR
            have hyAj : y∈A j:=((hfM_spec j hjk).2.1 (x,y) hxy).2
            exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hjR,hyAj⟩,
              mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hxy,rfl⟩,rfl⟩⟩
          calc missP.card ≤ (((Finset.range k).filter (fun j=>y∈A j)).biUnion _).card:=card_le_card hsub
            _ ≤ ((Finset.range k).filter (fun j=>y∈A j)).sum (fun j=>(((fM j).filter (fun e=>e.2=y)).image Prod.fst).card):=card_biUnion_le
            _ ≤ ((Finset.range k).filter (fun j=>y∈A j)).sum (fun _=>1):=sum_le_sum fun j hj=>by
                have hjk:=mem_range.mp (mem_filter.mp hj).1
                exact card_image_le.trans (card_le_one.mpr fun e₁ h1 e₂ h2 =>
                  (hfM_spec j hjk).2.2.2.1 e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
                    ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
            _=((Finset.range k).filter (fun j=>y∈A j)).card:=by simp
        have hused_le_top : ((Finset.range k).filter (fun j=>y∈A j)).card + 1 ≤ top y:=by
          have hsub : insert k ((Finset.range k).filter (fun j=>y∈A j))⊆(Finset.range p).filter (fun j=>y∈A j):=by
            refine Finset.insert_subset (mem_filter.mpr ⟨mem_range.mpr (by omega),hyAk⟩) ?_
            intro j hj;obtain ⟨hjR,hyAj⟩:=mem_filter.mp hj
            exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp hjR;omega),hyAj⟩
          have hnot : k∉(Finset.range k).filter (fun j=>y∈A j):=fun h=>by
            have:=mem_range.mp (mem_filter.mp h).1;omega
          have h1:=card_le_card hsub
          rw [card_insert_of_notMem hnot,hA_cnt y hyU] at h1;exact h1
        have hused_le_k : ((Finset.range k).filter (fun j=>y∈A j)).card ≤ k :=
          (card_le_card (filter_subset _ _)).trans (by rw [card_range])
        have hmiss_sum_le : missG.card + missP.card ≤ min (p - 1) ((Rrow k \ B0).card + k):=by
          have htop_pos : 1 ≤ top y:=by omega
          have h1 : hitB_of F B y + (top y - 1) ≤ p - 1:=by dsimp only [top] at htop_pos ⊢;omega
          exact le_min (by omega) (by omega)
        have hsplit : Rrow k⊆(Rrow k).filter (fun x=>(x,y)∈G \ Prev)∪(missG∪missP):=fun x hxR=>by
          by_cases hG' : (x,y)∈G
          · by_cases hP' : (x,y)∈Prev
            · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hxR,hP'⟩))
            · exact mem_union_left _ (mem_filter.mpr ⟨hxR,mem_sdiff.mpr ⟨hG',hP'⟩⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxR,hG'⟩))
        have hRle:=((card_le_card hsplit).trans (card_union_le _ _)).trans
          (Nat.add_le_add (le_refl _) (card_union_le _ _))
        have hAk_le:=(hA_spec k (by omega)).2
        have hRc:=hRrow_card k;have hRs:=hRrow_sdiff_B0 k
        dsimp only [cap] at hAk_le;omega
      obtain ⟨gk,hgk_mem,hgk_inj⟩:=greedy_match_into (A k) (Rrow k) (fun y x=>(x,y)∈G \ Prev) (fun y hy=>by convert hdeg y hy)
      let Mk : Finset (Fin n × Fin n):=(A k).image (fun y=>(gk y,y))
      let fM' (j : ℕ) : Finset (Fin n × Fin n):=if j=k then Mk else fM j
      refine ⟨fM',?_,?_⟩
      · intro j hj
        by_cases hjk : j=k
        · subst hjk;dsimp only [fM'];rw [if_pos rfl]
          refine ⟨fun e he=>?_,fun e he=>?_,fun e he f hf h1=>?_,fun e he f hf h2=>?_,fun y hy=>?_⟩
          · obtain ⟨y,hy,rfl⟩:=mem_image.mp he;exact (mem_sdiff.mp (hgk_mem y hy).2).1
          · obtain ⟨y,hy,rfl⟩:=mem_image.mp he;exact ⟨(hgk_mem y hy).1,hy⟩
          · obtain ⟨y₁,hy₁,rfl⟩:=mem_image.mp he;obtain ⟨y₂,hy₂,rfl⟩:=mem_image.mp hf
            have:=hgk_inj hy₁ hy₂ h1;subst this;rfl
          · obtain ⟨y₁,_,rfl⟩:=mem_image.mp he;obtain ⟨y₂,_,rfl⟩:=mem_image.mp hf
            dsimp only at h2;subst h2;rfl
          · exact ⟨(gk y,y),mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩
        · dsimp only [fM'];rw [if_neg hjk];exact hfM_spec j (by omega)
      · intro j₁ hj₁ j₂ hj₂ hne
        by_cases h1 : j₁=k <;> by_cases h2 : j₂=k
        · exact (hne (h1.trans h2.symm)).elim
        · subst h1;dsimp only [fM'];rw [if_pos rfl,if_neg h2]
          refine disjoint_left.mpr fun e heM he2=>?_
          obtain ⟨y,hy,rfl⟩:=mem_image.mp heM
          exact (mem_sdiff.mp (hgk_mem y hy).2).2 (mem_biUnion.mpr ⟨j₂,mem_range.mpr (by omega),he2⟩)
        · subst h2;dsimp only [fM'];rw [if_neg h1,if_pos rfl]
          refine disjoint_right.mpr fun e heM he1=>?_
          obtain ⟨y,hy,rfl⟩:=mem_image.mp heM
          exact (mem_sdiff.mp (hgk_mem y hy).2).2 (mem_biUnion.mpr ⟨j₁,mem_range.mpr (by omega),he1⟩)
        · dsimp only [fM'];rw [if_neg h1,if_neg h2];exact hfM_disj j₁ (by omega) j₂ (by omega) hne
  obtain ⟨fM,hfM_spec,hfM_disj⟩:=hbuild_M p (le_refl p)
  let H_top : Finset (Fin n × Fin n):=(Finset.range p).biUnion fM
  have hHtop_sub_G : H_top⊆G:=biUnion_subset.mpr fun j hj=>(hfM_spec j (mem_range.mp hj)).1
  have hHtop_col : ∀ y∈U,(H_top.filter (fun e=>e.2=y)).card=top y:=by
    intro y hyU
    have hpd : (Finset.range p : Set ℕ).PairwiseDisjoint (fun j=>(fM j).filter (fun e=>e.2=y)) :=
      fun j₁ h1 j₂ h2 hne=>(hfM_disj j₁ (mem_range.mp h1) j₂ (mem_range.mp h2) hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hfilt : H_top.filter (fun e=>e.2=y)=(Finset.range p).biUnion (fun j=>(fM j).filter (fun e=>e.2=y)):=by
      ext e;simp only [H_top,mem_filter,mem_biUnion]
      exact ⟨fun ⟨⟨j,hj,he⟩,h2⟩=>⟨j,hj,he,h2⟩,fun ⟨j,hj,he,h2⟩=>⟨⟨j,hj,he⟩,h2⟩⟩
    rw [hfilt,card_biUnion hpd,← hA_cnt y hyU,card_filter]
    refine sum_congr rfl fun j hj=>?_
    have hjp:=mem_range.mp hj
    by_cases hyA : y∈A j
    · rw [if_pos hyA]
      obtain ⟨e,heM,he2⟩:=(hfM_spec j hjp).2.2.2.2 y hyA
      exact card_eq_one.mpr ⟨e,Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨heM,he2⟩,fun f hf =>
          (hfM_spec j hjp).2.2.2.1 f (mem_filter.mp hf).1 e heM ((mem_filter.mp hf).2.trans he2.symm)⟩⟩
    · rw [if_neg hyA]
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h2 =>
        hyA (h2 ▸ ((hfM_spec j hjp).2.1 e he).2))
  let G1:=G \ H_top
  have hcol_G1_ge_bot : ∀ y∈U,bot y ≤ (G1.filter (fun e=>e.2=y)).card:=by
    intro y hyU
    have hcol:=col_crossG_card hB hsize hlin hcov hyU
    have hsub : H_top.filter (fun e=>e.2=y)⊆G.filter (fun e=>e.2=y) :=
      filter_subset_filter _ hHtop_sub_G
    have hsdiff : G1.filter (fun e=>e.2=y)=(G.filter (fun e=>e.2=y)) \ (H_top.filter (fun e=>e.2=y)):=by
      ext e;simp only [G1,mem_filter,mem_sdiff]
      exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,fun h=>h2 h.1⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,fun h=>h2 ⟨h,h3⟩⟩,h3⟩⟩
    have hc:=card_sdiff_add_card_eq_card hsub
    rw [← hsdiff,hHtop_col y hyU] at hc
    change (G.filter (fun e=>e.2=y)).card + hitB_of F B y=B.card at hcol
    by_cases hK1 : hitB_of F B y ≤ K - 1
    · dsimp only [top] at hc;have:=hbot_le2 y;omega
    · have hbot0 : bot y=0:=by
        dsimp only [bot]
        have hnotDC : y∉D0 \ C0:=fun h=>hK1 (by have:=(mem_filter.mp (mem_sdiff.mp h).1).2;omega)
        rw [if_neg hnotDC,if_neg hK1]
      omega
  let bot_set (y : Fin n) : Finset (Fin n × Fin n) :=
    if h : y∈U then (exists_subset_card_eq (hcol_G1_ge_bot y h)).choose else ∅
  have hbot_set_spec : ∀ y∈U,bot_set y⊆G1.filter (fun e=>e.2=y)∧(bot_set y).card=bot y:=fun y hyU=>by
    dsimp only [bot_set];rw [dif_pos hyU];exact (exists_subset_card_eq (hcol_G1_ge_bot y hyU)).choose_spec
  let H_bot : Finset (Fin n × Fin n):=U.biUnion bot_set
  have hHbot_sub_G1 : H_bot⊆G1:=biUnion_subset.mpr fun y hyU =>
    (hbot_set_spec y hyU).1.trans (filter_subset _ _)
  have hHbot_col_eq : ∀ y∈U,H_bot.filter (fun e=>e.2=y)=bot_set y:=fun y hyU=>by
    ext e;simp only [H_bot,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨y',hy'U,he'⟩,he2⟩
      have : y'=y:=((mem_filter.mp ((hbot_set_spec y' hy'U).1 he')).2).symm.trans he2
      exact this ▸ he'
    · intro he;exact ⟨⟨y,hyU,he⟩,(mem_filter.mp ((hbot_set_spec y hyU).1 he)).2⟩
  have hHbot_col_card : ∀ y∈U,(H_bot.filter (fun e=>e.2=y)).card=bot y:=fun y hyU=>by
    rw [hHbot_col_eq y hyU];exact (hbot_set_spec y hyU).2
  let G2:=G1 \ H_bot
  let used_top (x : Fin n) : Finset ℕ:=(Finset.range p).filter (fun j=>∃ e∈fM j,e.1=x)
  have hused_top_sub : ∀ x∈B,used_top x⊆Ico (T_of F x).card p:=fun x _ j hj=>by
    obtain ⟨hjR,e,heM,he1⟩:=mem_filter.mp hj
    have hxR:=((hfM_spec j (mem_range.mp hjR)).2.1 e heM).1
    rw [he1] at hxR
    exact mem_Ico.mpr ⟨(mem_filter.mp hxR).2,mem_range.mp hjR⟩
  have hHtop_row_card : ∀ x∈B,(H_top.filter (fun e=>e.1=x)).card=(used_top x).card:=fun x _=>by
    have hpd : (Finset.range p : Set ℕ).PairwiseDisjoint (fun j=>(fM j).filter (fun e=>e.1=x)) :=
      fun j₁ h1 j₂ h2 hne=>(hfM_disj j₁ (mem_range.mp h1) j₂ (mem_range.mp h2) hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hfilt : H_top.filter (fun e=>e.1=x)=(Finset.range p).biUnion (fun j=>(fM j).filter (fun e=>e.1=x)):=by
      ext e;simp only [H_top,mem_filter,mem_biUnion]
      exact ⟨fun ⟨⟨j,hj,he⟩,h1⟩=>⟨j,hj,he,h1⟩,fun ⟨j,hj,he,h1⟩=>⟨⟨j,hj,he⟩,h1⟩⟩
    rw [hfilt,card_biUnion hpd,card_filter]
    refine sum_congr rfl fun j hj=>?_
    have hjp:=mem_range.mp hj
    by_cases hex : ∃ e∈fM j,e.1=x
    · rw [if_pos hex];obtain ⟨e,heM,he1⟩:=hex
      exact card_eq_one.mpr ⟨e,Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨heM,he1⟩,fun f hf =>
          (hfM_spec j hjp).2.2.1 f (mem_filter.mp hf).1 e heM ((mem_filter.mp hf).2.trans he1.symm)⟩⟩
    · rw [if_neg hex]
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e he h1=>hex ⟨e,he,h1⟩)
  let free_slots (x : Fin n) : Finset ℕ:=Ico (T_of F x).card p \ used_top x
  let need_ex (x : Fin n) : ℕ:=(G2.filter (fun e=>e.1=x)).card - (B.card - p)
  have hneed_le_free : ∀ x∈B,need_ex x ≤ (free_slots x).card:=fun x hxB=>by
    have hrb:=row_crossG_le_sub_two_mul hB hlin hcov hxB
    change (G.filter (fun e=>e.1=x)).card + 2 * (T_of F x).card ≤ U.card at hrb
    have hdisj : Disjoint (G2.filter (fun e=>e.1=x)) (H_top.filter (fun e=>e.1=x)) :=
      disjoint_left.mpr fun e h1 h2 =>
        (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2 (mem_filter.mp h2).1
    have hsub : G2.filter (fun e=>e.1=x)∪H_top.filter (fun e=>e.1=x)⊆G.filter (fun e=>e.1=x) :=
      union_subset (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
        (filter_subset_filter _ hHtop_sub_G)
    have hc:=(card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsub)
    rw [hHtop_row_card x hxB] at hc
    have hfs:=card_sdiff_add_card_eq_card (hused_top_sub x hxB)
    rw [Nat.card_Ico] at hfs;dsimp only [need_ex,free_slots];omega
  have hneed_le_G2 : ∀ x∈B,need_ex x ≤ (G2.filter (fun e=>e.1=x)).card:=fun x _=>by dsimp only [need_ex];omega
  let ex_set (x : Fin n) : Finset (Fin n × Fin n) :=
    if h : x∈B then (exists_subset_card_eq (hneed_le_G2 x h)).choose else ∅
  have hex_set_spec : ∀ x∈B,ex_set x⊆G2.filter (fun e=>e.1=x)∧(ex_set x).card=need_ex x:=fun x hxB=>by
    dsimp only [ex_set];rw [dif_pos hxB];exact (exists_subset_card_eq (hneed_le_G2 x hxB)).choose_spec
  let H_extra : Finset (Fin n × Fin n):=B.biUnion ex_set
  have hHex_sub_G2 : H_extra⊆G2:=biUnion_subset.mpr fun x hxB =>
    (hex_set_spec x hxB).1.trans (filter_subset _ _)
  have hHex_row_eq : ∀ x∈B,H_extra.filter (fun e=>e.1=x)=ex_set x:=fun x hxB=>by
    ext e;simp only [H_extra,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨x',hx'B,he'⟩,he1⟩
      have : x'=x:=((mem_filter.mp ((hex_set_spec x' hx'B).1 he')).2).symm.trans he1
      exact this ▸ he'
    · intro he;exact ⟨⟨x,hxB,he⟩,(mem_filter.mp ((hex_set_spec x hxB).1 he)).2⟩
  let Sf (x : Fin n) : Finset ℕ :=
    if h : x∈B then (exists_subset_card_eq (hneed_le_free x h)).choose else ∅
  have hSf_spec : ∀ x∈B,Sf x⊆free_slots x∧(Sf x).card=(ex_set x).card:=fun x hxB=>by
    dsimp only [Sf];rw [dif_pos hxB]
    exact ⟨(exists_subset_card_eq (hneed_le_free x hxB)).choose_spec.1,
      (exists_subset_card_eq (hneed_le_free x hxB)).choose_spec.2.trans (hex_set_spec x hxB).2.symm⟩
  let ex_eqv (x : Fin n) (hxB : x∈B) : {e // e∈ex_set x} ≃ {j // j∈Sf x} :=
    Fintype.equivOfCardEq (by simp [(hSf_spec x hxB).2])
  let ex_slot_map (x : Fin n) (e : Fin n × Fin n) : ℕ :=
    if h : x∈B then if he : e∈ex_set x then (ex_eqv x h ⟨e,he⟩).1 else 0 else 0
  have hex_slot_mem : ∀ x∈B,∀ e∈ex_set x,ex_slot_map x e∈free_slots x:=fun x hxB e he=>by
    dsimp only [ex_slot_map];rw [dif_pos hxB,dif_pos he]
    exact (hSf_spec x hxB).1 (ex_eqv x hxB ⟨e,he⟩).2
  have hex_slot_inj : ∀ x∈B,Set.InjOn (ex_slot_map x) (ex_set x : Set (Fin n × Fin n)):=fun x hxB e₁ h1 e₂ h2 heq=>by
    have a1:=mem_coe.mp h1;have a2:=mem_coe.mp h2
    dsimp only [ex_slot_map] at heq;rw [dif_pos hxB,dif_pos a1,dif_pos hxB,dif_pos a2] at heq
    exact congrArg Subtype.val ((ex_eqv x hxB).injective (Subtype.ext heq))
  let G_final:=G2 \ H_extra
  have hGf_sub_G : G_final⊆G:=sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have hGf_row : ∀ x∈B,(G_final.filter (fun e=>e.1=x)).card ≤ B.card - p:=fun x hxB=>by
    have hsub : ex_set x⊆G2.filter (fun e=>e.1=x):=(hex_set_spec x hxB).1
    have hsdiff : G_final.filter (fun e=>e.1=x)=G2.filter (fun e=>e.1=x) \ ex_set x:=by
      ext e;simp only [G_final,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨he2,hnotH⟩,he1⟩;exact ⟨⟨he2,he1⟩,fun hex=>hnotH (mem_biUnion.mpr ⟨x,hxB,hex⟩)⟩
      · rintro ⟨⟨he2,he1⟩,hnotE⟩
        exact ⟨⟨he2,fun hH=>hnotE (hHex_row_eq x hxB ▸ mem_filter.mpr ⟨hH,he1⟩)⟩,he1⟩
    have hc:=card_sdiff_add_card_eq_card hsub
    rw [← hsdiff,(hex_set_spec x hxB).2] at hc;dsimp only [need_ex] at hc;omega
  have hGf_col : ∀ y∈U,(G_final.filter (fun e=>e.2=y)).card ≤ B.card - p:=fun y hyU=>by
    have hcol:=col_crossG_card hB hsize hlin hcov hyU
    have h1 : (G_final.filter (fun e=>e.2=y)).card ≤ (G2.filter (fun e=>e.2=y)).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hsub_bot : bot_set y⊆G1.filter (fun e=>e.2=y):=(hbot_set_spec y hyU).1
    have hsub_top : H_top.filter (fun e=>e.2=y)⊆G.filter (fun e=>e.2=y) :=
      filter_subset_filter _ hHtop_sub_G
    have hs2 : G2.filter (fun e=>e.2=y)=G1.filter (fun e=>e.2=y) \ bot_set y:=by
      ext e;simp only [G2,mem_filter,mem_sdiff]
      exact ⟨fun ⟨⟨h1',hn⟩,h2⟩=>⟨⟨h1',h2⟩,fun hb=>hn (mem_biUnion.mpr ⟨y,hyU,hb⟩)⟩,
        fun ⟨⟨h1',h2⟩,hn⟩=>⟨⟨h1',fun hb=>hn (hHbot_col_eq y hyU ▸ mem_filter.mpr ⟨hb,h2⟩)⟩,h2⟩⟩
    have hs1 : G1.filter (fun e=>e.2=y)=G.filter (fun e=>e.2=y) \ H_top.filter (fun e=>e.2=y):=by
      ext e;simp only [G1,mem_filter,mem_sdiff]
      exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,fun h=>h2 h.1⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,fun h=>h2 ⟨h,h3⟩⟩,h3⟩⟩
    have hc2:=card_sdiff_add_card_eq_card hsub_bot
    have hc1:=card_sdiff_add_card_eq_card hsub_top
    rw [← hs2,(hbot_set_spec y hyU).2] at hc2
    rw [← hs1,hHtop_col y hyU] at hc1
    change (G.filter (fun e=>e.2=y)).card + hitB_of F B y=B.card at hcol
    dsimp only [top] at hc1;omega
  have hGf_col_tight : ∀ k∈Finset.Ioc p K,
      (U.filter (fun y=>B.card + 1 - k ≤ (G_final.filter (fun e=>e.2=y)).card)).card ≤
        (U.filter (fun y=>hitB_of F B y < k - 1)).card + 1:=by
    intro k hk
    obtain ⟨hkp,hkK⟩:=mem_Ioc.mp hk
    have hsub : U.filter (fun y=>B.card + 1 - k ≤ (G_final.filter (fun e=>e.2=y)).card) ⊆
        U.filter (fun y=>hitB_of F B y < k - 1)∪Zstar:=fun y hy=>by
      obtain ⟨hyU,hdeg⟩:=mem_filter.mp hy
      by_cases hlt : hitB_of F B y < k - 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hyU,hlt⟩)
      · by_cases hyZ : y∈Zstar
        · exact mem_union_right _ hyZ
        · exfalso
          have hcol:=col_crossG_card hB hsize hlin hcov hyU
          have h1 : (G_final.filter (fun e=>e.2=y)).card ≤ (G2.filter (fun e=>e.2=y)).card :=
            card_le_card (filter_subset_filter _ sdiff_subset)
          have hdisj : Disjoint (G2.filter (fun e=>e.2=y)) (H_bot.filter (fun e=>e.2=y)) :=
            disjoint_left.mpr fun e h1' h2'=>(mem_sdiff.mp (mem_filter.mp h1').1).2 (mem_filter.mp h2').1
          have hsubG : G2.filter (fun e=>e.2=y)∪H_bot.filter (fun e=>e.2=y)⊆G.filter (fun e=>e.2=y) :=
            union_subset (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
              (filter_subset_filter _ (hHbot_sub_G1.trans sdiff_subset))
          have hc:=(card_union_of_disjoint hdisj).symm.trans_le (card_le_card hsubG)
          rw [hHbot_col_card y hyU] at hc
          change (G.filter (fun e=>e.2=y)).card + hitB_of F B y=B.card at hcol
          have hbot_ge : hitB_of F B y ≤ K - 1 → 1 ≤ bot y:=fun hK1=>by
            dsimp only [bot];split_ifs <;> omega
          by_cases hK1 : hitB_of F B y ≤ K - 1
          · have:=hbot_ge hK1;omega
          · omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) hZ_le1))
  obtain ⟨cF,hcF_prop,hcF_av⟩:=konig_dc_hall_gP B U G_final
    (fun x=>(T_of F x).card) (fun x=>U.card - 2 * (T_of F x).card) (fun _=>0)
    (fun k=>(U.filter (fun y=>hitB_of F B y < k - 1)).card + 1) p K hp3 hpK (by omega)
    (fun e he=>hG_sub e (hGf_sub_G he)) hGf_row hGf_col
    (fun x hxB=>by
      have h1:=card_le_card (filter_subset_filter (fun e=>e.1=x) hGf_sub_G)
      have h2:=row_crossG_le_sub_two_mul hB hlin hcov hxB
      change (G.filter (fun e=>e.1=x)).card + 2 * (T_of F x).card ≤ U.card at h2;omega)
    (fun k hk x hxB hkx=>by
      obtain ⟨hkp,_⟩:=mem_Ioc.mp hk
      have h1:=card_le_card (filter_subset_filter (fun e=>e.1=x) hGf_sub_G)
      have h2:=row_crossG_le_sub_two_mul hB hlin hcov hxB
      change (G.filter (fun e=>e.1=x)).card + 2 * (T_of F x).card ≤ U.card at h2;omega)
    hGf_col_tight hDC
  have hG_part : ∀ e∈G,e∈H_top∨e∈H_bot∨e∈H_extra∨e∈G_final:=fun e heG=>by
    by_cases h1 : e∈H_top;exact Or.inl h1
    have he1 : e∈G1:=mem_sdiff.mpr ⟨heG,h1⟩
    by_cases h2 : e∈H_bot;exact Or.inr (Or.inl h2)
    have he2 : e∈G2:=mem_sdiff.mpr ⟨he1,h2⟩
    by_cases h3 : e∈H_extra;exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨he2,h3⟩)))
  let j_top (e : Fin n × Fin n) : ℕ :=
    if h : ∃ j∈Finset.range p,e∈fM j then h.choose else 0
  have hj_top_spec : ∀ e∈H_top,j_top e < p∧e∈fM (j_top e):=fun e he=>by
    have hex : ∃ j∈Finset.range p,e∈fM j:=mem_biUnion.mp he
    dsimp only [j_top];rw [dif_pos hex]
    exact ⟨mem_range.mp hex.choose_spec.1,hex.choose_spec.2⟩
  have hj_top_uniq : ∀ j < p,∀ e∈fM j,j_top e=j:=fun j hj e he=>by
    have heT : e∈H_top:=mem_biUnion.mpr ⟨j,mem_range.mpr hj,he⟩
    obtain ⟨hlt,hmem⟩:=hj_top_spec e heT
    by_contra hne;exact disjoint_left.mp (hfM_disj (j_top e) hlt j hj hne) hmem he
  let first_bot (y : Fin n) : Fin n × Fin n :=
    if h : (bot_set y).Nonempty then h.choose else (y,y)
  let r₁ (e : Fin n × Fin n) : ℕ :=
    if e∈H_top then j_top e
    else if e∈H_extra then ex_slot_map e.1 e
    else if e∈G_final then p + (B.card - p - 1 - (cF e).val)
    else (B.card + 10) + e.2.val
  let r₂ (e : Fin n × Fin n) : ℕ :=
    if e∈H_bot then (if e=first_bot e.2 then 0 else 1)
    else if e∈G_final then 5 + (cF e).val
    else if e∈H_extra then (B.card + 10) + e.1.val
    else (B.card + 10 + n) + (p - 1 - j_top e)
  have hdisj_TB : Disjoint H_top H_bot:=disjoint_right.mpr fun e heB heT=>(mem_sdiff.mp (hHbot_sub_G1 heB)).2 heT
  have hdisj_TE : Disjoint H_top H_extra:=disjoint_right.mpr fun e heE heT =>
    (mem_sdiff.mp (mem_sdiff.mp (hHex_sub_G2 heE)).1).2 heT
  have hdisj_TF : Disjoint H_top G_final:=disjoint_right.mpr fun e heF heT =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp heF).1).1).2 heT
  have hdisj_BE : Disjoint H_bot H_extra:=disjoint_right.mpr fun e heE heB=>(mem_sdiff.mp (hHex_sub_G2 heE)).2 heB
  have hdisj_BF : Disjoint H_bot G_final:=disjoint_right.mpr fun e heF heB =>
    (mem_sdiff.mp (mem_sdiff.mp heF).1).2 heB
  have hdisj_EF : Disjoint H_extra G_final:=disjoint_right.mpr fun e heF heE=>(mem_sdiff.mp heF).2 heE
  have hr₁_top : ∀ e∈H_top,r₁ e=j_top e:=fun e h=>by dsimp only [r₁];rw [if_pos h]
  have hr₁_ex : ∀ e∈H_extra,r₁ e=ex_slot_map e.1 e:=fun e h=>by
    dsimp only [r₁];rw [if_neg (disjoint_right.mp hdisj_TE h),if_pos h]
  have hr₁_Gf : ∀ e∈G_final,r₁ e=p + (B.card - p - 1 - (cF e).val):=fun e h=>by
    dsimp only [r₁];rw [if_neg (disjoint_right.mp hdisj_TF h),if_neg (disjoint_right.mp hdisj_EF h),if_pos h]
  have hr₁_bot : ∀ e∈H_bot,r₁ e=(B.card + 10) + e.2.val:=fun e h=>by
    dsimp only [r₁];rw [if_neg (disjoint_right.mp hdisj_TB h),if_neg (disjoint_left.mp hdisj_BE h),
      if_neg (disjoint_left.mp hdisj_BF h)]
  have hr₂_bot : ∀ e∈H_bot,r₂ e=if e=first_bot e.2 then 0 else 1:=fun e h=>by dsimp only [r₂];rw [if_pos h]
  have hr₂_Gf : ∀ e∈G_final,r₂ e=5 + (cF e).val:=fun e h=>by
    dsimp only [r₂];rw [if_neg (disjoint_right.mp hdisj_BF h),if_pos h]
  have hr₂_ex : ∀ e∈H_extra,r₂ e=(B.card + 10) + e.1.val:=fun e h=>by
    dsimp only [r₂];rw [if_neg (disjoint_right.mp hdisj_BE h),if_neg (disjoint_left.mp hdisj_EF h),if_pos h]
  have hr₂_top : ∀ e∈H_top,r₂ e=(B.card + 10 + n) + (p - 1 - j_top e):=fun e h=>by
    dsimp only [r₂];rw [if_neg (disjoint_left.mp hdisj_TB h),if_neg (disjoint_left.mp hdisj_TF h),
      if_neg (disjoint_left.mp hdisj_TE h)]
  have hr₁_inj : ∀ e∈G,∀ f∈G,e≠f → e.1=f.1 → r₁ e≠r₁ f:=by
    intro e heG f hfG hne h1
    have hxB:=(hG_sub e heG).1
    have htop_lt : ∀ a∈H_top,r₁ a < p:=fun a ha=>by rw [hr₁_top a ha];exact (hj_top_spec a ha).1
    have hex_lt : ∀ a∈H_extra,r₁ a < p:=fun a ha=>by
      rw [hr₁_ex a ha]
      have haB:=(hG_sub a (hHex_sub_G2.trans (sdiff_subset.trans sdiff_subset) ha)).1
      exact (mem_Ico.mp (mem_sdiff.mp (hex_slot_mem a.1 haB a (hHex_row_eq a.1 haB ▸ mem_filter.mpr ⟨ha,rfl⟩))).1).2
    rcases hG_part e heG with heT | heB | heE | heF <;> rcases hG_part f hfG with hfT | hfB | hfE | hfF
    · rw [hr₁_top e heT,hr₁_top f hfT];intro heq
      obtain ⟨hlt,heM⟩:=hj_top_spec e heT;obtain ⟨_,hfM⟩:=hj_top_spec f hfT
      exact hne ((hfM_spec (j_top e) hlt).2.2.1 e heM f (heq ▸ hfM) h1)
    · have:=htop_lt e heT;rw [hr₁_bot f hfB];omega
    · rw [hr₁_top e heT,hr₁_ex f hfE];intro heq
      have hfm:=hex_slot_mem f.1 (h1 ▸ hxB) f (hHex_row_eq f.1 (h1 ▸ hxB) ▸ mem_filter.mpr ⟨hfE,rfl⟩)
      have hnot:=(mem_sdiff.mp hfm).2
      obtain ⟨hlt,heM⟩:=hj_top_spec e heT
      exact hnot (heq ▸ mem_filter.mpr ⟨mem_range.mpr hlt,e,heM,h1⟩)
    · have:=htop_lt e heT;rw [hr₁_Gf f hfF];omega
    · have:=htop_lt f hfT;rw [hr₁_bot e heB];omega
    · rw [hr₁_bot e heB,hr₁_bot f hfB];intro heq
      exact hne (Prod.ext h1 (Fin.ext (by omega)))
    · have:=hex_lt f hfE;rw [hr₁_bot e heB];omega
    · rw [hr₁_bot e heB,hr₁_Gf f hfF];have:=(cF f).isLt;omega
    · rw [hr₁_ex e heE,hr₁_top f hfT];intro heq
      have hem:=hex_slot_mem e.1 hxB e (hHex_row_eq e.1 hxB ▸ mem_filter.mpr ⟨heE,rfl⟩)
      have hnot:=(mem_sdiff.mp hem).2
      obtain ⟨hlt,hfM⟩:=hj_top_spec f hfT
      exact hnot (heq.symm ▸ mem_filter.mpr ⟨mem_range.mpr hlt,f,hfM,h1.symm⟩)
    · have:=hex_lt e heE;rw [hr₁_bot f hfB];omega
    · rw [hr₁_ex e heE,hr₁_ex f hfE,h1];intro heq
      have he_in : e∈ex_set f.1:=hHex_row_eq f.1 (h1 ▸ hxB) ▸ mem_filter.mpr ⟨heE,h1⟩
      have hf_in : f∈ex_set f.1:=hHex_row_eq f.1 (h1 ▸ hxB) ▸ mem_filter.mpr ⟨hfE,rfl⟩
      exact hne (hex_slot_inj f.1 (h1 ▸ hxB) he_in hf_in heq)
    · have:=hex_lt e heE;rw [hr₁_Gf f hfF];omega
    · have:=htop_lt f hfT;rw [hr₁_Gf e heF];omega
    · rw [hr₁_Gf e heF,hr₁_bot f hfB];have:=(cF e).isLt;omega
    · have:=hex_lt f hfE;rw [hr₁_Gf e heF];omega
    · rw [hr₁_Gf e heF,hr₁_Gf f hfF];intro heq
      have:=(cF e).isLt;have:=(cF f).isLt
      exact hcF_prop e heF f hfF hne (Or.inl h1) (Fin.ext (by omega))
  have hr₂_inj : ∀ e∈G,∀ f∈G,e≠f → e.2=f.2 → r₂ e≠r₂ f:=by
    intro e heG f hfG hne h2
    have hyU:=(hG_sub e heG).2
    rcases hG_part e heG with heT | heB | heE | heF <;> rcases hG_part f hfG with hfT | hfB | hfE | hfF
    · rw [hr₂_top e heT,hr₂_top f hfT];intro heq
      obtain ⟨h1,heM⟩:=hj_top_spec e heT;obtain ⟨h2',hfM⟩:=hj_top_spec f hfT
      have hjeq : j_top e=j_top f:=by omega
      exact hne ((hfM_spec (j_top e) h1).2.2.2.1 e heM f (hjeq ▸ hfM) h2)
    · rw [hr₂_top e heT,hr₂_bot f hfB];split_ifs <;> omega
    · rw [hr₂_top e heT,hr₂_ex f hfE];have:=f.1.isLt;omega
    · rw [hr₂_top e heT,hr₂_Gf f hfF];have:=(cF f).isLt;omega
    · rw [hr₂_bot e heB,hr₂_top f hfT];split_ifs <;> omega
    · rw [hr₂_bot e heB,hr₂_bot f hfB,h2]
      have he_in : e∈bot_set f.2:=hHbot_col_eq f.2 (h2 ▸ hyU) ▸ mem_filter.mpr ⟨heB,h2⟩
      have hf_in : f∈bot_set f.2:=hHbot_col_eq f.2 (h2 ▸ hyU) ▸ mem_filter.mpr ⟨hfB,rfl⟩
      have hfb_in : first_bot f.2∈bot_set f.2:=by
        dsimp only [first_bot];rw [dif_pos ⟨f,hf_in⟩];exact (⟨f,hf_in⟩ : (bot_set f.2).Nonempty).choose_spec
      have hcard2 : (bot_set f.2).card ≤ 2:=(hbot_set_spec f.2 (h2 ▸ hyU)).2.le.trans (hbot_le2 f.2)
      by_cases h1 : e=first_bot f.2 <;> by_cases h2' : f=first_bot f.2
      · exact (hne (h1.trans h2'.symm)).elim
      · rw [if_pos h1,if_neg h2'];omega
      · rw [if_neg h1,if_pos h2'];omega
      · exfalso
        have h3 : ({e,f,first_bot f.2} : Finset (Fin n × Fin n))⊆bot_set f.2 :=
          Finset.insert_subset he_in (Finset.insert_subset hf_in (singleton_subset_iff.mpr hfb_in))
        have hnot1 : e∉({f,first_bot f.2} : Finset (Fin n × Fin n)):=by
          simp only [mem_insert,mem_singleton];push Not;exact ⟨hne,h1⟩
        have hc3 : ({e,f,first_bot f.2} : Finset (Fin n × Fin n)).card=3:=by
          rw [card_insert_of_notMem hnot1,card_pair h2']
        have:=card_le_card h3;omega
    · rw [hr₂_bot e heB,hr₂_ex f hfE];split_ifs <;> omega
    · rw [hr₂_bot e heB,hr₂_Gf f hfF];split_ifs <;> omega
    · rw [hr₂_ex e heE,hr₂_top f hfT];have:=e.1.isLt;omega
    · rw [hr₂_ex e heE,hr₂_bot f hfB];split_ifs <;> omega
    · rw [hr₂_ex e heE,hr₂_ex f hfE];intro heq
      exact hne (Prod.ext (Fin.ext (by omega)) h2)
    · rw [hr₂_ex e heE,hr₂_Gf f hfF];have:=(cF f).isLt;omega
    · rw [hr₂_Gf e heF,hr₂_top f hfT];have:=(cF e).isLt;omega
    · rw [hr₂_Gf e heF,hr₂_bot f hfB];split_ifs <;> omega
    · rw [hr₂_Gf e heF,hr₂_ex f hfE];have:=(cF e).isLt;omega
    · rw [hr₂_Gf e heF,hr₂_Gf f hfF];intro heq
      exact hcF_prop e heF f hfF hne (Or.inr h2) (Fin.ext (by omega))
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) :=
    Finset.univ \ ((R e.1).image d∪(R e.2).image d)
  have hlists_ge : ∀ e∈G,B.card - (T_of F e.1).card + bot e.2 ≤ (lists e).card:=fun e heG=>by
    obtain ⟨hxB,hyU⟩:=hG_sub e heG
    have h1:=card_sdiff_add_card_eq_card (subset_univ ((R e.1).image d∪(R e.2).image d))
    rw [card_univ,Fintype.card_fin] at h1
    have hu:=card_union_le ((R e.1).image d) ((R e.2).image d)
    have hRx : ((R e.1).image d).card ≤ (T_of F e.1).card:=card_image_le.trans (hRx_le e.1 hxB)
    have hRy : ((R e.2).image d).card ≤ (R e.2).card:=card_image_le
    have hRb:=hRy_bound e.2 hyU
    have hdbx:=hdb e.1 hxB;dsimp only [lists];omega
  have hr₁_TE_range : ∀ e∈G,(e∈H_top∨e∈H_extra) → (T_of F e.1).card ≤ r₁ e∧r₁ e < p:=fun e heG hTE=>by
    rcases hTE with heT | heE
    · rw [hr₁_top e heT];obtain ⟨hlt,heM⟩:=hj_top_spec e heT
      exact ⟨(mem_filter.mp ((hfM_spec (j_top e) hlt).2.1 e heM).1).2,hlt⟩
    · rw [hr₁_ex e heE]
      have hxB:=(hG_sub e heG).1
      exact mem_Ico.mp (mem_sdiff.mp (hex_slot_mem e.1 hxB e (hHex_row_eq e.1 hxB ▸ mem_filter.mpr ⟨heE,rfl⟩))).1
  have hout_lt : ∀ e∈G,(G.filter (directs₂ r₁ r₂ e)).card < (lists e).card:=by
    intro e heG
    obtain ⟨hxB,hyU⟩:=hG_sub e heG
    have hL:=hlists_ge e heG
    have hsplit : (G.filter (directs₂ r₁ r₂ e)).card ≤
        (G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card +
        (G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)).card:=by
      have hsub : G.filter (directs₂ r₁ r₂ e) ⊆
          G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)∪G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e):=by
        intro f hf;obtain ⟨hfG,hd⟩:=mem_filter.mp hf
        rcases hd with ⟨h1,hlt⟩ | ⟨h2,hlt⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hfG,h1.symm,hlt⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hfG,h2.symm,hlt⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    rcases hG_part e heG with heT | heB | heE | heF
    ·
      set j:=j_top e
      obtain ⟨hjp,heM⟩:=hj_top_spec e heT
      have hdj : (T_of F e.1).card ≤ j:=(mem_filter.mp ((hfM_spec j hjp).2.1 e heM).1).2
      have hout1 : (G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card ≤ j - (T_of F e.1).card:=by
        let S:=(G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).image r₁
        have hcard : S.card=(G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card :=
          card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
            have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
            by_contra hne;exact hr₁_inj f₁ a1.1 f₂ a2.1 hne (a1.2.1.trans a2.2.1.symm) heq
        rw [← hcard]
        have hI : S⊆Ico (T_of F e.1).card j:=fun k hk=>by
          obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfG,hf1,hlt⟩:=mem_filter.mp hf
          rw [hr₁_top e heT] at hlt
          have hTE : f∈H_top∨f∈H_extra:=by
            rcases hG_part f hfG with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · rw [hr₁_bot f h2] at hlt;omega
            · exact Or.inr h3
            · rw [hr₁_Gf f h4] at hlt;omega
          have hrg:=hr₁_TE_range f hfG hTE;rw [hf1] at hrg
          exact mem_Ico.mpr ⟨hrg.1,hlt⟩
        exact (card_le_card hI).trans (by rw [Nat.card_Ico])
      have hout2 : (G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)).card ≤ (B.card - p + bot e.2) + (p - 1 - j):=by
        have hsub : G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e) ⊆
            G1.filter (fun f=>f.2=e.2)∪H_top.filter (fun f=>f.2=e.2∧j < j_top f):=by
          intro f hf;obtain ⟨hfG,hf2,hlt⟩:=mem_filter.mp hf
          rw [hr₂_top e heT] at hlt
          by_cases hfT : f∈H_top
          · rw [hr₂_top f hfT] at hlt
            have:=(hj_top_spec f hfT).1
            exact mem_union_right _ (mem_filter.mpr ⟨hfT,hf2,by omega⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfG,hfT⟩,hf2⟩)
        have hG1_le : (G1.filter (fun f=>f.2=e.2)).card ≤ B.card - p + bot e.2:=by
          have hcol:=col_crossG_card hB hsize hlin hcov hyU
          have hs1 : G1.filter (fun f=>f.2=e.2)=G.filter (fun f=>f.2=e.2) \ H_top.filter (fun f=>f.2=e.2):=by
            ext f;simp only [G1,mem_filter,mem_sdiff]
            exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,fun h=>h2 h.1⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,fun h=>h2 ⟨h,h3⟩⟩,h3⟩⟩
          have hc1:=card_sdiff_add_card_eq_card (filter_subset_filter (fun f=>f.2=e.2) hHtop_sub_G)
          rw [← hs1,hHtop_col e.2 hyU] at hc1
          change (G.filter (fun f=>f.2=e.2)).card + hitB_of F B e.2=B.card at hcol
          dsimp only [top] at hc1;omega
        have hT_le : (H_top.filter (fun f=>f.2=e.2∧j < j_top f)).card ≤ p - 1 - j:=by
          let S:=(H_top.filter (fun f=>f.2=e.2∧j < j_top f)).image j_top
          have hcard : S.card=(H_top.filter (fun f=>f.2=e.2∧j < j_top f)).card :=
            card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
              have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
              obtain ⟨hlt1,hM1⟩:=hj_top_spec f₁ a1.1;obtain ⟨_,hM2⟩:=hj_top_spec f₂ a2.1
              exact (hfM_spec (j_top f₁) hlt1).2.2.2.1 f₁ hM1 f₂ (heq ▸ hM2) (a1.2.1.trans a2.2.1.symm)
          rw [← hcard]
          have hI : S⊆Ico (j + 1) p:=fun k hk=>by
            obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfT,_,hlt⟩:=mem_filter.mp hf
            exact mem_Ico.mpr ⟨by omega,(hj_top_spec f hfT).1⟩
          exact (card_le_card hI).trans (by rw [Nat.card_Ico];omega)
        exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add hG1_le hT_le)
      omega
    ·
      have hout1 : (G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card ≤ U.card - 2 * (T_of F e.1).card - 1:=by
        have hsub : G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)⊆(G.filter (fun f=>f.1=e.1)).erase e:=fun f hf=>by
          obtain ⟨hfG,hf1,hlt⟩:=mem_filter.mp hf
          exact mem_erase.mpr ⟨fun heq=>by subst heq;omega,mem_filter.mpr ⟨hfG,hf1⟩⟩
        have h1:=card_le_card hsub
        have h2:=card_erase_add_one (mem_filter.mpr ⟨heG,rfl⟩ : e∈G.filter (fun f=>f.1=e.1))
        have h3:=row_crossG_le_sub_two_mul hB hlin hcov hxB
        change (G.filter (fun f=>f.1=e.1)).card + 2 * (T_of F e.1).card ≤ U.card at h3;omega
      have hout2 : (G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)).card ≤ bot e.2 - 1:=by
        have hsub : G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)⊆(H_bot.filter (fun f=>f.2=e.2)).erase e:=fun f hf=>by
          obtain ⟨hfG,hf2,hlt⟩:=mem_filter.mp hf
          rw [hr₂_bot e heB] at hlt
          have hfB : f∈H_bot:=by
            rcases hG_part f hfG with h1 | h2 | h3 | h4
            · rw [hr₂_top f h1] at hlt;split_ifs at hlt <;> omega
            · exact h2
            · rw [hr₂_ex f h3] at hlt;split_ifs at hlt <;> omega
            · rw [hr₂_Gf f h4] at hlt;split_ifs at hlt <;> omega
          exact mem_erase.mpr ⟨fun heq=>by rw [heq,hr₂_bot e heB] at hlt;omega,mem_filter.mpr ⟨hfB,hf2⟩⟩
        have h1:=card_le_card hsub
        have h2:=card_erase_add_one (mem_filter.mpr ⟨heB,rfl⟩ : e∈H_bot.filter (fun f=>f.2=e.2))
        rw [hHbot_col_card e.2 hyU] at h2;omega
      have hbot_pos : 1 ≤ bot e.2:=by
        have h1 : 0 < (H_bot.filter (fun f=>f.2=e.2)).card:=card_pos.mpr ⟨e,mem_filter.mpr ⟨heB,rfl⟩⟩
        rw [hHbot_col_card e.2 hyU] at h1;exact h1
      omega
    ·
      have hrg:=hr₁_TE_range e heG (Or.inr heE)
      have hout1 : (G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card ≤ p - 1 - (T_of F e.1).card:=by
        let S:=(G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).image r₁
        have hcard : S.card=(G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card :=
          card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
            have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
            by_contra hne;exact hr₁_inj f₁ a1.1 f₂ a2.1 hne (a1.2.1.trans a2.2.1.symm) heq
        rw [← hcard]
        have hI : S⊆Ico (T_of F e.1).card (r₁ e):=fun k hk=>by
          obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfG,hf1,hlt⟩:=mem_filter.mp hf
          have hTE : f∈H_top∨f∈H_extra:=by
            rcases hG_part f hfG with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · rw [hr₁_bot f h2] at hlt;omega
            · exact Or.inr h3
            · rw [hr₁_Gf f h4] at hlt;omega
          have hrgf:=hr₁_TE_range f hfG hTE;rw [hf1] at hrgf
          exact mem_Ico.mpr ⟨hrgf.1,hlt⟩
        exact (card_le_card hI).trans (by rw [Nat.card_Ico];omega)
      have hout2 : (G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)).card ≤ B.card - p + bot e.2 - 1:=by
        have hsub : G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)⊆(G1.filter (fun f=>f.2=e.2)).erase e:=fun f hf=>by
          obtain ⟨hfG,hf2,hlt⟩:=mem_filter.mp hf
          rw [hr₂_ex e heE] at hlt
          have hfNotT : f∉H_top:=fun hfT=>by rw [hr₂_top f hfT] at hlt;have:=e.1.isLt;omega
          exact mem_erase.mpr ⟨fun heq=>by rw [heq,hr₂_ex e heE] at hlt;omega,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfG,hfNotT⟩,hf2⟩⟩
        have h1:=card_le_card hsub
        have heG1 : e∈G1.filter (fun f=>f.2=e.2):=mem_filter.mpr ⟨sdiff_subset (hHex_sub_G2 heE),rfl⟩
        have h2:=card_erase_add_one heG1
        have hcol:=col_crossG_card hB hsize hlin hcov hyU
        have hs1 : G1.filter (fun f=>f.2=e.2)=G.filter (fun f=>f.2=e.2) \ H_top.filter (fun f=>f.2=e.2):=by
          ext f;simp only [G1,mem_filter,mem_sdiff]
          exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,fun h=>h2 h.1⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,fun h=>h2 ⟨h,h3⟩⟩,h3⟩⟩
        have hc1:=card_sdiff_add_card_eq_card (filter_subset_filter (fun f=>f.2=e.2) hHtop_sub_G)
        rw [← hs1,hHtop_col e.2 hyU] at hc1
        change (G.filter (fun f=>f.2=e.2)).card + hitB_of F B e.2=B.card at hcol
        dsimp only [top] at hc1;omega
      omega
    ·
      set t:=(cF e).val
      have ht_lt : t < B.card - p:=(cF e).isLt
      have hcf_lt_Bd : ∀ f∈G_final,p < (T_of F f.1).card → (cF f).val < B.card - (T_of F f.1).card:=fun f hfF hpgt=>by
        by_contra hge
        have hlt:=(cF f).isLt
        have hdb_f:=hdb f.1 (hG_sub f (hGf_sub_G hfF)).1
        set s:=B.card - p - 1 - (cF f).val
        have hs_lt : s < K - p:=by dsimp only [s];omega
        have hTs : p + 1 + s ≤ (T_of F f.1).card:=by dsimp only [s];omega
        have hne:=hcF_av s hs_lt f hfF hTs
        dsimp only [s] at hne;omega
      have hout1 : (G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e)).card ≤ (B.card - (T_of F e.1).card - 1) - t:=by
        have hsub : G.filter (fun f=>f.1=e.1∧r₁ f < r₁ e) ⊆
            (H_top∪H_extra).filter (fun f=>f.1=e.1)∪G_final.filter (fun f=>f.1=e.1∧t < (cF f).val):=by
          intro f hf;obtain ⟨hfG,hf1,hlt⟩:=mem_filter.mp hf
          rw [hr₁_Gf e heF] at hlt
          rcases hG_part f hfG with hfT | hfB | hfE | hfF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hfT,hf1⟩)
          · rw [hr₁_bot f hfB] at hlt;omega
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hfE,hf1⟩)
          · rw [hr₁_Gf f hfF] at hlt;have:=(cF f).isLt
            exact mem_union_right _ (mem_filter.mpr ⟨hfF,hf1,by omega⟩)
        have hTE_le : ((H_top∪H_extra).filter (fun f=>f.1=e.1)).card ≤ p - (T_of F e.1).card:=by
          let S:=((H_top∪H_extra).filter (fun f=>f.1=e.1)).image r₁
          have hcard : S.card=((H_top∪H_extra).filter (fun f=>f.1=e.1)).card :=
            card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
              have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
              have hG1 : f₁∈G:=(mem_union.mp a1.1).elim (fun h=>hHtop_sub_G h)
                (fun h=>(hHex_sub_G2.trans (sdiff_subset.trans sdiff_subset)) h)
              have hG2 : f₂∈G:=(mem_union.mp a2.1).elim (fun h=>hHtop_sub_G h)
                (fun h=>(hHex_sub_G2.trans (sdiff_subset.trans sdiff_subset)) h)
              by_contra hne;exact hr₁_inj f₁ hG1 f₂ hG2 hne (a1.2.trans a2.2.symm) heq
          rw [← hcard]
          have hI : S⊆Ico (T_of F e.1).card p:=fun k hk=>by
            obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfU,hf1⟩:=mem_filter.mp hf
            have hfG : f∈G:=(mem_union.mp hfU).elim (fun h=>hHtop_sub_G h)
              (fun h=>(hHex_sub_G2.trans (sdiff_subset.trans sdiff_subset)) h)
            have hrg:=hr₁_TE_range f hfG (mem_union.mp hfU);rw [hf1] at hrg
            exact mem_Ico.mpr hrg
          exact (card_le_card hI).trans (by rw [Nat.card_Ico])
        have hGf_le : (G_final.filter (fun f=>f.1=e.1∧t < (cF f).val)).card ≤
            (if p < (T_of F e.1).card then B.card - (T_of F e.1).card - 1 - t else B.card - p - 1 - t):=by
          let S:=(G_final.filter (fun f=>f.1=e.1∧t < (cF f).val)).image (fun f=>(cF f).val)
          have hcard : S.card=(G_final.filter (fun f=>f.1=e.1∧t < (cF f).val)).card :=
            card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
              have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
              by_contra hne;exact hcF_prop f₁ a1.1 f₂ a2.1 hne (Or.inl (a1.2.1.trans a2.2.1.symm)) (Fin.ext heq)
          rw [← hcard]
          split_ifs with hpgt
          · have hI : S⊆Ico (t + 1) (B.card - (T_of F e.1).card):=fun k hk=>by
              obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfF,hf1,hlt⟩:=mem_filter.mp hf
              have:=hcf_lt_Bd f hfF (hf1.symm ▸ hpgt);rw [hf1] at this
              exact mem_Ico.mpr ⟨by omega,this⟩
            have:=hcf_lt_Bd e heF hpgt
            exact (card_le_card hI).trans (by rw [Nat.card_Ico];omega)
          · have hI : S⊆Ico (t + 1) (B.card - p):=fun k hk=>by
              obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;obtain ⟨hfF,_,hlt⟩:=mem_filter.mp hf
              exact mem_Ico.mpr ⟨by omega,(cF f).isLt⟩
            exact (card_le_card hI).trans (by rw [Nat.card_Ico];omega)
        have hle:=(card_le_card hsub).trans (card_union_le _ _)
        by_cases hpgt : p < (T_of F e.1).card
        · rw [if_pos hpgt] at hGf_le;omega
        · rw [if_neg hpgt] at hGf_le;omega
      have hout2 : (G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e)).card ≤ bot e.2 + t:=by
        have hsub : G.filter (fun f=>f.2=e.2∧r₂ f < r₂ e) ⊆
            H_bot.filter (fun f=>f.2=e.2)∪G_final.filter (fun f=>f.2=e.2∧(cF f).val < t):=by
          intro f hf;obtain ⟨hfG,hf2,hlt⟩:=mem_filter.mp hf
          rw [hr₂_Gf e heF] at hlt
          rcases hG_part f hfG with hfT | hfB | hfE | hfF
          · rw [hr₂_top f hfT] at hlt;omega
          · exact mem_union_left _ (mem_filter.mpr ⟨hfB,hf2⟩)
          · rw [hr₂_ex f hfE] at hlt;omega
          · rw [hr₂_Gf f hfF] at hlt;exact mem_union_right _ (mem_filter.mpr ⟨hfF,hf2,by omega⟩)
        have hGf2_le : (G_final.filter (fun f=>f.2=e.2∧(cF f).val < t)).card ≤ t:=by
          let S:=(G_final.filter (fun f=>f.2=e.2∧(cF f).val < t)).image (fun f=>(cF f).val)
          have hcard : S.card=(G_final.filter (fun f=>f.2=e.2∧(cF f).val < t)).card :=
            card_image_of_injOn fun f₁ h1 f₂ h2 heq=>by
              have a1:=mem_filter.mp (mem_coe.mp h1);have a2:=mem_filter.mp (mem_coe.mp h2)
              by_contra hne;exact hcF_prop f₁ a1.1 f₂ a2.1 hne (Or.inr (a1.2.1.trans a2.2.1.symm)) (Fin.ext heq)
          rw [← hcard]
          have hI : S⊆Finset.range t:=fun k hk=>by
            obtain ⟨f,hf,rfl⟩:=mem_image.mp hk;exact mem_range.mpr (mem_filter.mp hf).2.2
          exact (card_le_card hI).trans (by rw [card_range])
        have hbot_c:=hHbot_col_card e.2 hyU
        exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add (le_of_eq hbot_c) hGf2_le)
      have hlt_bd : t < B.card - (T_of F e.1).card:=by
        by_cases hpgt : p < (T_of F e.1).card
        · exact hcf_lt_Bd e heF hpgt
        · omega
      omega
  let z0 : Fin (n - 1):=⟨0,by omega⟩
  obtain ⟨cG,hcG_mem,hcG_prop⟩:=color_from_two_ranks G r₁ r₂ z0 hr₁_inj hr₂_inj lists hout_lt
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMdisjB hMpd d
    (fun a ha c hc hne hmeet=>hd_prop a (mem_sdiff.mp ha).1 c (mem_sdiff.mp hc).1 hne hmeet)
    cG (fun e heG=>(mem_sdiff.mp (hcG_mem e heG)).2) hcG_prop
end E19H2R1H1
open Finset E19PairwiseBCollision E19H2R1H1 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1:=by
  intro n L
  dsimp only
  intro hn hsize hlin hcov
  rintro ⟨B,hB,h2B,hu_raw,hD0_raw,hdb_raw,hdb_ex_raw,hbranch⟩
  set U:=U_of B
  set F:=LU_of L B
  set D0:=D0_of F B
  set C0:=C0_of F B
  have hUn : U.card + B.card=n:=card_U_add_card_B B
  let fcB (p : Fin n → Prop):=#(B.filter p)
  let fcU (p : Fin n → Prop):=#(U.filter p)
  let fcF (p : Finset (Fin n) → Prop):=#(F.filter p)
  let fcS (S : Finset (Fin n)) (p : Fin n → Prop):=#(S.filter p)
  have hT_fc : ∀ v : Fin n,fcF (v∈·)=(T_of F v).card :=
    fun v=>by dsimp only [fcF,T_of];exact congrArg Finset.card (filter_congr_decidable F _ _)
  have hhb_fc : ∀ y : Fin n,fcF (fun a=>y∈a∧(a∩B).Nonempty)=hitB_of F B y :=
    fun y=>by dsimp only [fcF,hitB_of];exact congrArg Finset.card (filter_congr_decidable F _ _)
  have hD0_fc : (U.filter fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty)=0)=D0:=by
    ext y;simp only [mem_filter,D0,D0_of,hhb_fc];rfl
  have hC0_fc : fcS (U.filter fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty)=0)
      (fun y=>fcF (y∈·)=U.card - 1)=C0.card:=congrArg Finset.card (by
    ext y;simp only [mem_filter,C0,C0_of,hhb_fc,hT_fc]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,h2,h3⟩,fun ⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,h3⟩⟩)
  have hBk_fc : ∀ k : ℕ,fcB (fun x=>k ≤ fcF (x∈·))=(B.filter (fun x=>k ≤ (T_of F x).card)).card :=
    fun k=>congrArg Finset.card (by ext x;simp only [mem_filter,hT_fc])
  have hgk_fc : ∀ k : ℕ,fcU (fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty) < k) =
      (U.filter (fun y=>hitB_of F B y < k)).card :=
    fun k=>congrArg Finset.card (by ext y;simp only [mem_filter,hhb_fc])
  have hsum_dc_eq : ∀ (k S : ℕ),
      (B.filter (fun x=>k ≤ fcF (x∈·))).sum (fun x=>min S (U.card - 2 * fcF (x∈·))) =
      (B.filter (fun x=>k ≤ (T_of F x).card)).sum (fun x=>min S (U.card - 2 * (T_of F x).card)):=by
    intro k S
    have hfilt : B.filter (fun x=>k ≤ fcF (x∈·))=B.filter (fun x=>k ≤ (T_of F x).card):=by
      ext x;simp only [mem_filter,hT_fc]
    rw [hfilt];exact sum_congr rfl fun x _=>by rw [hT_fc x]
  have hdb : ∀ x∈B,(T_of F x).card ≤ 5:=fun x hx=>by rw [← hT_fc x];exact hdb_raw x hx
  have hD0_2K : D0.card + 2 * 5 ≤ U.card:=by rw [← hD0_fc];exact hD0_raw
  have hu7 : 7 ≤ U.card:=by change _ ≤ U.card at hu_raw;omega
  have hqlt : (3 * U.card + 3 * 5 - 6) / 2 < n:=by omega
  obtain ⟨d_sub,hd_sub⟩:=E19ChangLawler.color_LU_chang_lawler (db:=5 - 1) (q:=n - 1) L B hB hlin
    (fun x hx=>by
      have h1 : (T_of F x).card ≤ 5:=hdb x hx
      have h2 : (((L.erase B).filter fun e=>2 ≤ (e∩(Finset.univ \ B)).card).filter fun e=>x∈e).card =
          (T_of F x).card:=congrArg Finset.card (filter_congr_decidable _ _ _)
      omega)
    (by have hUeq : (Finset.univ \ B).card=U.card:=rfl;rw [hUeq];omega)
    (by have hUeq : (Finset.univ \ B).card=U.card:=rfl;rw [hUeq];omega)
    (by have hUeq : (Finset.univ \ B).card=U.card:=rfl;rw [hUeq];omega)
  let z0 : Fin (n - 1):=⟨0,by omega⟩
  let d (a : Finset (Fin n)) : Fin (n - 1):=if h : a∈F then d_sub ⟨a,h⟩ else z0
  have hd_prop : ∀ a∈F,∀ c∈F,a≠c → (a∩c).Nonempty → d a≠d c:=by
    intro a ha c hc hne hmeet;dsimp only [d];rw [dif_pos ha,dif_pos hc]
    exact hd_sub ⟨a,ha⟩ ⟨c,hc⟩ (fun h=>hne (congrArg Subtype.val h)) hmeet
  rcases hbranch with ⟨t,hhall_raw,hcol_raw,hrow_raw⟩ | hgp_raw
  ·
    exact color_G_hall_first_nonunif L B hB hsize hlin hcov 5 (by omega) h2B
      (by change 2 * 5 ≤ U.card;omega) hdb d hd_prop t
      (by change (U.card - D0.card) / 2 + 2 * (U.filter (fun y=>hitB_of F B y < t)).card + 5 ≤ B.card + 2;rw [← hD0_fc,← hgk_fc t];exact hhall_raw)
      (by change 5 + (U.filter (fun y=>hitB_of F B y < t)).card ≤ t;rw [← hgk_fc t];exact hcol_raw)
      (fun x hx=>by
        rcases hrow_raw x hx with h1 | h2
        · exact Or.inl (by change U.card + (T_of F x).card ≤ B.card;rw [← hT_fc x];exact h1)
        · exact Or.inr (by change U.card + (U.filter (fun y=>hitB_of F B y < t)).card ≤ B.card + D0.card + (T_of F x).card;rw [← hD0_fc,← hgk_fc t,← hT_fc x];exact h2))
  ·
    obtain ⟨p,hpIcc,hGR_raw,hDC_raw⟩:=hgp_raw
    obtain ⟨hp3,hpK⟩:=mem_Icc.mp hpIcc
    have hGR : ∀ S⊆Finset.range p,S.Nonempty →
        (if 2 ≤ S.card then
          C0.card + 1 + (Ico 2 S.card).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card)
        else min C0.card (U.card % 2)) ≤
        S.sum (fun j=>B.card - (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card -
          min (p - 1) ((B.filter (fun x=>1 ≤ (T_of F x).card)).card -
            (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card + j)):=by
      intro S hS hSne
      have hraw:=hGR_raw S hS (nonempty_iff_ne_empty.mp hSne)
      have hL : (if 2 ≤ S.card then
          fcS (U.filter fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty)=0) (fun y=>fcF (y∈·)=U.card - 1) + 1 +
            (Ico 2 S.card).sum (fun m=>fcU (fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty) < m))
          else min (fcS (U.filter fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty)=0) (fun y=>fcF (y∈·)=U.card - 1)) (U.card % 2)) =
          (if 2 ≤ S.card then
            C0.card + 1 + (Ico 2 S.card).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card)
          else min C0.card (U.card % 2)):=by
        rw [hC0_fc]
        have hs : (Ico 2 S.card).sum (fun m=>fcU (fun y=>fcF (fun a=>y∈a∧(a∩B).Nonempty) < m)) =
            (Ico 2 S.card).sum (fun m=>(U.filter (fun y=>hitB_of F B y < m)).card) :=
          sum_congr rfl fun m _=>hgk_fc m
        rw [hs]
      have hR : S.sum (fun j=>B.card - fcB (fun x=>j + 1 ≤ fcF (x∈·)) -
            min (p - 1) (fcB (fun x=>1 ≤ fcF (x∈·)) - fcB (fun x=>j + 1 ≤ fcF (x∈·)) + j)) =
          S.sum (fun j=>B.card - (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card -
            min (p - 1) ((B.filter (fun x=>1 ≤ (T_of F x).card)).card -
              (B.filter (fun x=>j + 1 ≤ (T_of F x).card)).card + j)) :=
        sum_congr rfl fun j _=>by rw [hBk_fc (j + 1),hBk_fc 1]
      rw [← hL,← hR];exact hraw
    have hDC : ∀ k∈Finset.Ioc p 5,
        let C:=(U.filter (fun y=>hitB_of F B y < k - 1)).card + 1
        (B.filter (fun x=>k ≤ (T_of F x).card)).card + C ≤ B.card ∧
        ∀ S∈Icc 1 C,
          B.card - (B.filter (fun x=>k ≤ (T_of F x).card)).card + 2 ≤ S + k →
          (B.filter (fun x=>k ≤ (T_of F x).card)).sum (fun x=>min S (U.card - 2 * (T_of F x).card)) <
            S * (B.card - k + 2 - S):=by
      intro k hk
      obtain ⟨hFC,hS_raw⟩:=hDC_raw k hk
      refine ⟨by rw [← hBk_fc k,← hgk_fc (k - 1)];exact hFC,fun S hS hbig=>?_⟩
      rw [← hsum_dc_eq k S]
      exact hS_raw S (by rw [← hgk_fc (k - 1)] at hS;exact hS) (by rw [← hBk_fc k] at hbig;exact hbig)
    exact color_G_mdirac_gP L B hB hsize hlin hcov 5 p hp3 hpK h2B
      (by change 7 ≤ U.card;omega) (by change 2 * 5 ≤ U.card;omega) hdb d hd_prop hGR hDC

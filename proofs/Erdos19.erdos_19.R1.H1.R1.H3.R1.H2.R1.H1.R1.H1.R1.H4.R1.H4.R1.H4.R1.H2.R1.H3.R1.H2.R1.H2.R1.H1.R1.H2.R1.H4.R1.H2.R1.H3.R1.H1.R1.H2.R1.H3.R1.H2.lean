import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Finite n=13 leaf closure for Erdos #19. -/

namespace K7Eng
open Finset
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private lemma stM (E : Finset B13) (hE2 : ∀ e∈E,e.card=2) :
    ∀ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f →
      (∀ i : Fin r,i.1+1≤ (E.filter fun e=>f i∈e).card) →
      ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ i : Fin r,∃ e∈M,f i∈e:=by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
    have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0,hM0E,hM0match,hM0cov⟩:=ih f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩
    let A' : B13:=univ.image f'
    have hA'card : A'.card=r:=by rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin]
    let M' : Finset B13:=M0.filter fun e=>(e∩A').Nonempty
    have hM'E : M'⊆E:=(filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁∈M',∀ e₂∈M',e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u∈A',∃ e∈M',u∈e:=fun u hu=>by
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      obtain ⟨e,heM0,hfe⟩:=hM0cov i
      exact ⟨e,mem_filter.mpr ⟨heM0,⟨f' i,mem_inter.mpr ⟨hfe,mem_image_of_mem f' (mem_univ i)⟩⟩⟩,hfe⟩
    let v : Fin 13:=f ⟨r,by omega⟩
    by_cases hvcov : ∃ e∈M',v∈e
    · refine ⟨M',hM'E,hM'match,fun i=>?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
        rw [hfeq];exact hvcov
    · push Not at hvcov
      let badPart (e : B13) : B13:=if e⊆A' then e else e \ A'
      let BAD : B13:=M'.biUnion badPart
      have hbad_le : BAD.card≤ r:=by
        have h1 : BAD.card≤ ∑ e∈M',(badPart e).card:=card_biUnion_le
        have h2 : ∑ e∈M',(badPart e).card=∑ e∈M',(e∩A').card:=by
          refine sum_congr rfl fun e he=>?_
          have he2 : e.card=2:=hE2 e (hM'E he)
          have hpos : 1≤ (e∩A').card:=card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e∩A').card+(e \ A').card=e.card:=card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e∩A').card < 2:=by
              by_contra hge
              have heq : e∩A'=e:=eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set B13).PairwiseDisjoint (fun e=>e∩A'):=fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e=>e∩A')⊆A':=biUnion_subset.mpr fun _ _=>inter_subset_right
        have h3 : ∑ e∈M',(e∩A').card≤ r:=by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev:=E.filter fun e=>v∈e
      let Nv : B13:=Ev.biUnion fun e=>e.erase v
      have hNv_card : Nv.card=Ev.card:=by
        have hpw : (Ev : Set B13).PairwiseDisjoint (fun e=>e.erase v):=fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2=>by
            have he1:=hE2 e₁ (mem_filter.mp h1).1
            have he2:=hE2 e₂ (mem_filter.mp h2).1
            have hvw : v≠w:=(mem_erase.mp hw1).1.symm
            have h1eq : e₁={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw,he1])).symm
            have h2eq : e₂={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw,he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e∈Ev,(e.erase v).card
            = ∑ _e∈Ev,1:=sum_congr rfl fun e he=>by
                rw [card_erase_of_mem (mem_filter.mp he).2,hE2 e (mem_filter.mp he).1]
          _=Ev.card:=by simp
      have hNv_ge : r+1≤ Nv.card:=by rw [hNv_card];exact hdeg ⟨r,by omega⟩
      have hex_w : ∃ w∈Nv,w∉BAD:=by
        by_contra hall;push Not at hall
        have:=card_le_card (show Nv⊆BAD from hall);omega
      obtain ⟨w,hwNv,hwnotBAD⟩:=hex_w
      obtain ⟨evw,hevw_Ev,hw_er⟩:=mem_biUnion.mp hwNv
      have hevw_E : evw∈E:=(mem_filter.mp hevw_Ev).1
      have hv_evw : v∈evw:=(mem_filter.mp hevw_Ev).2
      have hvw_ne : v≠w:=(mem_erase.mp hw_er).1.symm
      have hw_evw : w∈evw:=(mem_erase.mp hw_er).2
      have hevw_eq : evw={v,w}:=(eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne,hE2 evw hevw_E])).symm
      have hvw_E : ({v,w} : B13)∈E:=hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0∈M',w∈e0
      · obtain ⟨e0,he0M',hwe0⟩:=hwM'
        have hnot_sub : ¬ (e0⊆A'):=fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by dsimp only [badPart];rw [if_pos hsub];exact hwe0⟩)
        have hwA' : w∈A':=by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by
            dsimp only [badPart];rw [if_neg hnot_sub];exact mem_sdiff.mpr ⟨hwe0,hwnotA'⟩⟩)
        let M : Finset B13:=insert ({v,w} : B13) (M'.erase e0)
        have hME : M⊆E:=insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e∈M'.erase e0,Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · let u:=f' ⟨i.1,hi⟩
          have huA' : u∈A':=mem_image_of_mem f' (mem_univ _)
          by_cases huw : u=w
          · exact ⟨{v,w},mem_insert_self _ _,by change u∈{v,w};rw [huw];simp⟩
          · obtain ⟨e,heM',hue⟩:=hM'cov u huA'
            have hene0 : e≠e0:=fun heq=>by
              subst heq
              have hpair : ({u,w} : B13)⊆e:=insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e={u,w}:=(eq_of_subset_of_card_le hpair (by rw [card_pair huw,hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e,mem_insert_of_mem (mem_erase.mpr ⟨hene0,heM'⟩),hue⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset B13:=insert ({v,w} : B13) M'
        have hME : M⊆E:=insert_subset hvw_E hM'E
        have hdisj_new : ∀ e∈M',Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e,heM',hfe⟩:=hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e,mem_insert_of_mem heM',hfe⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
private lemma star_acyclic (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (T : B13) (s : Fin 13)
    (hstar : ∀ e∈E,e⊆T→ s∈e) :
    ∀ B⊆T,B.Nonempty→ ∃ x∈B,(E.filter fun e=>x∈e∧e⊆B).card≤ 1:=by
  intro B hBT ⟨y,hyB⟩
  by_cases hex : ∃ x∈B,x≠s
  · obtain ⟨x,hxB,hxs⟩:=hex
    refine ⟨x,hxB,?_⟩
    have hsub : (E.filter fun e=>x∈e∧e⊆B)⊆{{x,s}}:=by
      intro e he
      obtain ⟨heE,hxe,heB⟩:=mem_filter.mp he
      have hse : s∈e:=hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs,hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y,hyB,?_⟩
    have hB1 : B.card≤ 1:=(card_le_card (show B⊆{s} from fun z hz=>mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e=>y∈e∧e⊆B).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro e he
      have:=(card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this;omega
    omega
private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k→ ℕ),
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i≤ j→ f (e i)≤ f (e j)
  | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | k+1,f=>by
    obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e',he'⟩:=exists_monotone_perm k (fun i=>f (cmin.succAbove i))
    let toFun : Fin (k+1)→ Fin (k+1):=Fin.cases cmin (fun i=>cmin.succAbove (e' i))
    have hinj : Function.Injective toFun:=fun a b hab=>by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero=>rfl
        | succ j=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j=>simp only [toFun,Fin.cases_succ] at hab;exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj),fun i j hij=>?_⟩
    cases i using Fin.cases with
    | zero=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_zero];exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero=>exact absurd hij (by simp)
      | succ j'=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_succ];exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
private lemma exists_staircase_enum (At : B13) (score : Fin 13→ ℕ)
    (hcnt : ∀ b : ℕ,(At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,i.1+1≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_contra hlt
  have hle : score (f i)≤ i.1:=by omega
  let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
  have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
    intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card=i.1+1:=by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
      (fun _ _=>mem_univ _)
      (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
      (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
        mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
      (by rw [card_univ,Fintype.card_fin])
  have:=(card_le_card hsub_le).trans (hcnt i.1);omega
set_option maxHeartbeats 800000 in
private lemma cKS1 (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k→ Finset B13)
    (_hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_all : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,v≠s0 →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
  let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧rem0 v=13 - k
  let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
  let IsMatch (Mset : Finset B13) : Prop :=
    Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
  have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
    ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
  have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
    rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
  have hmax : ∃ Mlast,IsMatch Mlast∧∀ M',IsMatch M'→ M'.card≤ Mlast.card:=by
    let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
    have hSne : S.Nonempty:=by
      obtain ⟨m,hm⟩:=hQ_ex
      exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
    obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
    obtain ⟨Mlast,hML,hMcard⟩:=(mem_filter.mp hmmaxS).2
    refine ⟨Mlast,hML,fun M' hM'=>?_⟩
    have hm' : M'.card∈S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
    have:=hmmax_ge _ hm';dsimp only [id] at this;omega
  obtain ⟨Mlast,⟨hMl_sub,hMl_match⟩,hMl_max⟩:=hmax
  let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
  have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
    ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
    constructor
    · rintro ⟨c,hc⟩;split_ifs at hc with hcl
      · exact Or.inr hc
      · exact Or.inl ⟨c,hc⟩
    · rintro (⟨c,hc⟩ | he)
      · by_cases hcl : c=c_last
        · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
        · exact ⟨c,by rw [if_neg hcl];exact hc⟩
      · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
  have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
    intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
    · exact hMl_match e₁ h1 e₂ h2 hne
    · exact hN0_match c e₁ h1 e₂ h2 hne
  have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
    intro A e he;dsimp only [N] at he;split_ifs at he with hcl
    · refine disjoint_right.mpr fun v hve hvA=>?_
      have hvT0 : v∈T0:=(mem_filter.mp (hMl_sub he)).2 hve
      exact (mem_filter.mp hvT0).2.1 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
    · exact hN0_disjB A e he
  obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
  have hM_le0 : ∀ v : Fin 13,
      ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
  · have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1;omega
  · let Tset:=Finset.univ.filter fun v : Fin 13 =>
      k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
    refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
      (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2:=(mem_sdiff.mp he).1
    have henotN:=(mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
    have henotMl : e∉Mlast:=fun h=>henotN (mem_union_right _ h)
    have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
    have he_sub_T0 : e⊆T0:=by
      intro v hve
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have hvs0 : v≠s0:=fun h=>hs0not (h ▸ hve)
      have hrem0_eq : rem0 v=13 - k:=by
        have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1 ⊢;omega
      refine mem_filter.mpr ⟨mem_univ _,?_,hrem0_eq⟩
      intro hvSl
      obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
      have:=hrem_Slast A hAc v hvA hvs0
      change rem0 v≤ 12 - k at this;omega
    have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
    have he_disj_Ml : ∀ e'∈Mlast,Disjoint e e':=by
      intro e' he'
      refine disjoint_left.mpr fun v hve hve'=>?_
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).1
      have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
      have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=by
        intro hh;exact (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ he')
      have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
          ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
        rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
      have hlt:=card_lt_card hssub
      have:=hrem_all v;omega
    have hM' : IsMatch (insert e Mlast):=by
      refine ⟨insert_subset he_av hMl_sub,fun e1 h1 e2 h2 hne=>?_⟩
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact he_disj_Ml e2 h2'
      · exact (he_disj_Ml e1 h1').symm
      · exact hMl_match e1 h1' e2 h2' hne
    have hle:=hMl_max (insert e Mlast) hM'
    rw [card_insert_of_notMem henotMl] at hle;omega
set_option maxHeartbeats 800000 in
private lemma cKSS (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ s∉A.1)
    (hSl_lt : (Finset.univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1).card < 14 - k)
    (N0 : Fin k→ Finset B13)
    (hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_s : ((L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0).card≤ 14 - k)
    (hrem_other : ∀ v : Fin 13,v≠s →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  by_cases hs13 : rem0 s≤ 13 - k
  · exact cKS1 L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by by_cases hvs : v=s;subst hvs;exact hs13;exact hrem_other v hvs)
      (fun A hAc v hv _=>hrem_Slast A hAc v hv)
  · have hs14 : rem0 s=14 - k:=by dsimp only [rem0] at hs13 ⊢;omega
    let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
    have hs_not_Sl : s∉Slast:=fun h=>by
      obtain ⟨A,hAc,hsA⟩:=(mem_filter.mp h).2;exact hs_not A hAc hsA
    let Evs : Finset B13:=(L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0
    have hex_e0 : ∃ e0∈Evs,Disjoint e0 Slast:=by
      by_contra hno
      push Not at hno
      have hhas : ∀ e∈Evs,∃ u∈Slast,u∈e:=fun e he=>by
        obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (hno e he)
        exact ⟨u,hu2,hu1⟩
      have hinj : Set.InjOn (fun e=>if he : e∈Evs then (hhas e he).choose else s) (Evs : Set B13):=by
        intro e1 h1 e2 h2 heq
        have h1' : e1∈Evs:=Finset.mem_coe.mp h1
        have h2' : e2∈Evs:=Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1',dif_pos h2'] at heq
        set u:=(hhas e1 h1').choose
        have huSl : u∈Slast:=(hhas e1 h1').choose_spec.1
        have hu1 : u∈e1:=(hhas e1 h1').choose_spec.2
        have hu2 : u∈e2:=heq ▸ (hhas e2 h2').choose_spec.2
        have hus : u≠s:=fun h=>hs_not_Sl (h ▸ huSl)
        have h1f:=mem_filter.mp (mem_sdiff.mp h1').1
        have h2f:=mem_filter.mp (mem_sdiff.mp h2').1
        have hpair : ∀ e : B13,e.card=2→ s∈e→ u∈e→ e={s,u}:=fun e hec hse hue =>
          eq_of_subset_of_card_le
            (insert_subset hse (singleton_subset_iff.mpr hue))
            (by rw [card_pair hus.symm];omega) |>.symm
        exact (hpair e1 h1f.2.1 h1f.2.2 hu1).trans (hpair e2 h2f.2.1 h2f.2.2 hu2).symm
      have himg : Evs.image (fun e=>if he : e∈Evs then (hhas e he).choose else s)⊆Slast:=by
        intro u hu
        obtain ⟨e,he,rfl⟩:=mem_image.mp hu
        rw [dif_pos he];exact (hhas e he).choose_spec.1
      have hc1:=card_image_of_injOn hinj
      have hc2:=card_le_card himg
      have hEvs : Evs.card=14 - k:=hs14
      change Slast.card < 14 - k at hSl_lt
      omega
    obtain ⟨e0,he0_Evs,he0_disj_Sl⟩:=hex_e0
    have he0_L2 : e0∈L2:=mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he0_Evs).1).1,
      (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.1⟩
    have he0_s : s∈e0:=(mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.2
    have he0_notN0 : e0∉Finset.univ.biUnion N0:=(mem_sdiff.mp he0_Evs).2
    let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧v∉e0∧rem0 v=13 - k
    let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
    let IsMatch (Mset : Finset B13) : Prop :=
      Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
    have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
      ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
    have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
      rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
    have hmax : ∃ Mrest,IsMatch Mrest∧∀ M',IsMatch M'→ M'.card≤ Mrest.card:=by
      let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
      have hSne : S.Nonempty:=by
        obtain ⟨m,hm⟩:=hQ_ex
        exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
      obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
      obtain ⟨Mrest,hMR,_⟩:=(mem_filter.mp hmmaxS).2
      refine ⟨Mrest,hMR,fun M' hM'=>?_⟩
      have hm' : M'.card∈S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
      have:=hmmax_ge _ hm';dsimp only [id] at this;omega
    obtain ⟨Mrest,⟨hMr_sub,hMr_match⟩,hMr_max⟩:=hmax
    have he0_disj_Mr : ∀ e∈Mrest,Disjoint e0 e:=fun e he =>
      disjoint_right.mpr fun v hve hve0=>(mem_filter.mp ((mem_filter.mp (hMr_sub he)).2 hve)).2.2.1 hve0
    let Mlast : Finset B13:=insert e0 Mrest
    let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
    have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
      constructor
      · rintro ⟨c,hc⟩;split_ifs at hc with hcl
        · exact Or.inr hc
        · exact Or.inl ⟨c,hc⟩
      · rintro (⟨c,hc⟩ | he)
        · by_cases hcl : c=c_last
          · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
          · exact ⟨c,by rw [if_neg hcl];exact hc⟩
        · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
    have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
      intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he0_disj_Mr e₂ h2'
        · exact (he0_disj_Mr e₁ h1').symm
        · exact hMr_match e₁ h1' e₂ h2' hne
      · exact hN0_match c e₁ h1 e₂ h2 hne
    have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
      intro A e he;dsimp only [N] at he;split_ifs at he with hcl
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_right.mpr fun v hve0 hvA =>
            disjoint_left.mp he0_disj_Sl hve0 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
        · exact disjoint_right.mpr fun v hve hvA =>
            (mem_filter.mp ((mem_filter.mp (hMr_sub he')).2 hve)).2.1
              (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
      · exact hN0_disjB A e he
    obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
    have hM_le0 : ∀ v : Fin 13,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v∈e0,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card < rem0 v:=by
      intro v hve0
      have hEv_in : e0∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1,(mem_filter.mp he0_L2).2,hve0⟩,he0_notN0⟩
      have hEv_not : e0∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
    · by_cases hvs : v=s
      · rw [hvs];have hlt:=hM_lt_e0 s he0_s;dsimp only [rem0] at hlt;omega
      · have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1;omega
    · let Tset:=Finset.univ.filter fun v : Fin 13 =>
        k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
      refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
        (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2:=(mem_sdiff.mp he).1
      have henotN:=(mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
      have henotMr : e∉Mrest:=fun h=>henotN (mem_union_right _ (mem_insert_of_mem h))
      have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
      have he_sub_T0 : e⊆T0:=by
        intro v hve
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have hrem0_eq : rem0 v=13 - k:=by
          have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1 ⊢;omega
        refine mem_filter.mpr ⟨mem_univ _,?_,?_,hrem0_eq⟩
        · intro hvSl
          obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
          have:=hrem_Slast A hAc v hvA;change rem0 v≤ 12 - k at this;omega
        · intro hve0
          have hlt:=hM_lt_e0 v hve0;omega
      have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
      have he_disj_Mr : ∀ e'∈Mrest,Disjoint e e':=by
        intro e' he'
        refine disjoint_left.mpr fun v hve hve'=>?_
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).1
        have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
        have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
            ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
          rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
        have hlt:=card_lt_card hssub
        have h2:=hrem_other v hvs;omega
      have hM' : IsMatch (insert e Mrest):=by
        refine ⟨insert_subset he_av hMr_sub,fun e1 h1 e2 h2 hne=>?_⟩
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he_disj_Mr e2 h2'
        · exact (he_disj_Mr e1 h1').symm
        · exact hMr_match e1 h1' e2 h2' hne
      have hle:=hMr_max (insert e Mrest) hM'
      rw [card_insert_of_notMem henotMr] at hle;omega
private lemma staircase_matching_even (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (U : B13) (hUeven : U.card % 2=0) (hEU : ∀ e∈E,e⊆U)
    (r : ℕ) (f : Fin r→ Fin 13) (hfinj : Function.Injective f) (hfU : ∀ i,f i∈U)
    (hdeg : ∀ i : Fin r,i.1+1 < U.card→ i.1+1≤ (E.filter fun e=>f i∈e).card) :
    ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
      ∀ i : Fin r,∃ e∈M,f i∈e:=by
  have hr_le : r≤ U.card:=by
    have hsub : Finset.univ.image f⊆U:=image_subset_iff.mpr fun i _=>hfU i
    have hcard:=card_le_card hsub
    rw [card_image_of_injective _ hfinj,card_univ,Fintype.card_fin] at hcard
    exact hcard
  by_cases hlt : r < U.card
  · exact stM E hE2 r f hfinj fun i=>hdeg i (by omega)
  · have hreq : r=U.card:=by omega
    cases r with
    | zero =>
      exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
    | succ q =>
      let f' : Fin q→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
      have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M,hME,hMmatch,hMcov⟩ :=
        stM E hE2 q f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩ (show i.1+1 < U.card by have:=i.2;omega)
      have hM_sub_U : M.biUnion id⊆U:=biUnion_subset.mpr fun e he=>hEU e (hME he)
      have hpw : (M : Set B13).PairwiseDisjoint id:=fun e₁ h1 e₂ h2 hne=>hMmatch e₁ h1 e₂ h2 hne
      have hM_card : (M.biUnion id).card=2*M.card:=by
        rw [card_biUnion hpw]
        calc ∑ e∈M,e.card=∑ _e∈M,2:=sum_congr rfl fun e he=>hE2 e (hME he)
          _=2*M.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      have himg_sub : Finset.univ.image f'⊆M.biUnion id:=by
        intro v hv
        obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        obtain ⟨e,heM,hfe⟩:=hMcov i
        exact mem_biUnion.mpr ⟨e,heM,hfe⟩
      have hq_le : q≤ (M.biUnion id).card:=by
        have hc:=card_le_card himg_sub
        rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin] at hc
        exact hc
      have hle_U : (M.biUnion id).card≤ U.card:=card_le_card hM_sub_U
      have heq_card : (M.biUnion id).card=U.card:=by omega
      have heq_U : M.biUnion id=U:=eq_of_subset_of_card_le hM_sub_U (le_of_eq heq_card.symm)
      refine ⟨M,hME,hMmatch,fun i=>?_⟩
      have hmem : f i∈M.biUnion id:=heq_U.symm ▸ hfU i
      obtain ⟨e,heM,hfe⟩:=mem_biUnion.mp hmem
      exact ⟨e,heM,hfe⟩
private lemma exists_staircase_enum_even (At U : B13) (score : Fin 13→ ℕ)
    (hAtU : At⊆U) (hUeven : U.card % 2=0)
    (hcnt : ∀ b : ℕ,b+1 < U.card→ (At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,min (i.1+1) (U.card - 1)≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card≤ U.card:=card_le_card hAtU
  have hstep : ∀ i : Fin At.card,i.1+1 < U.card→ i.1+1≤ score (f i):=fun i hiU=>by
    by_contra hlt
    have hle : score (f i)≤ i.1:=by omega
    let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
    have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
      intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
    have hcard_sub : sub.card=i.1+1:=by
      rw [card_image_of_injective _ hf_inj]
      refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
        (fun _ _=>mem_univ _)
        (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
        (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
          mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
        (by rw [card_univ,Fintype.card_fin])
    have:=(card_le_card hsub_le).trans (hcnt i.1 hiU);omega
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_cases hiU : i.1+1 < U.card
  · have:=hstep i hiU;omega
  · have hi_eq : i.1+1=U.card:=by have:=i.2;omega
    have hU2 : 2≤ U.card:=by omega
    let i' : Fin At.card:=⟨U.card - 2,by have:=i.2;omega⟩
    have hle_i : i'≤ i:=show i'.1≤ i.1 by dsimp only [i'];omega
    have h1 : score (f i')≤ score (f i):=hmono i' i hle_i
    have h2 : i'.1+1≤ score (f i'):=hstep i' (by dsimp only [i'];omega)
    dsimp only [i'] at h1 h2;omega
private lemma bPDFE (L : Finset B13)
    {k m : ℕ} (S : Fin k→ B13)
    (cols : Fin m→ Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13→ ℕ)
    (A : Fin m→ B13)
    (hA_disj : ∀ t : Fin m,Disjoint (A t) (S (cols t)))
    (hneed : ∀ v : Fin 13,need v≤ (Finset.univ.filter fun t : Fin m=>v∈A t).card)
    (hstair : ∀ t : Fin m,∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧A t=Finset.univ.image f∧
      ∀ i : Fin r,
        (if (Finset.univ \ S (cols t)).card % 2=0
          then min (i.1+1) ((Finset.univ \ S (cols t)).card - 1)
          else i.1+1)+min
          (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧f i∉S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧f i∈A t').card) ≤
          ((L.filter fun e=>e.card=2∧f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k→ Finset B13,
      (∀ c,N0 c⊆L.filter fun e=>e.card=2)∧
      (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)∧
      (∀ c,∀ e∈N0 c,Disjoint e (S c))∧
      (∀ c₁ c₂,c₁≠c₂→ Disjoint (N0 c₁) (N0 c₂))∧
      (∀ c,(∀ i,cols i≠c)→ N0 c=∅)∧
      (∀ v : Fin 13,need v ≤
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card):=by
  let L2:=L.filter fun e=>e.card=2
  suffices hstep : ∀ (s : ℕ) (hs : s≤ m),
      ∃ M : Fin s→ Finset B13,
        (∀ i : Fin s,M i⊆L2)∧
        (∀ i : Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ i : Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩)))∧
        (∀ i j : Fin s,i≠j→ Disjoint (M i) (M j))∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card ≤
          ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion M).card) by
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=hstep m le_rfl
    let N0 : Fin k→ Finset B13:=fun c =>
      if h : ∃ i : Fin m,cols i=c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m,N0 (cols i)=M i:=fun i=>by
      have hex : ∃ j : Fin m,cols j=cols i:=⟨i,rfl⟩
      simp only [N0,dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0=Finset.univ.biUnion M:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨c,hc⟩;dsimp only [N0] at hc;split_ifs at hc with hex
        · exact ⟨hex.choose,hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i,hi⟩;exact ⟨cols i,by rw [hN0_eq i];exact hi⟩
    refine ⟨N0,?_,?_,?_,?_,?_,?_⟩
    · intro c;dsimp only [N0];split_ifs with hex;exact hsub hex.choose;exact empty_subset _
    · intro c;dsimp only [N0];split_ifs with hex;exact hmatch hex.choose;exact fun _ h=>absurd h (notMem_empty _)
    · intro c e he;dsimp only [N0] at he;split_ifs at he with hex
      · rw [← hex.choose_spec];exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne;dsimp only [N0];split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq=>hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro c hc;dsimp only [N0];rw [dif_neg (fun ⟨i,hi⟩=>hc i hi)]
    · intro v;rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m=>m≤ t'.1∧v∈A t').card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro t ht;have:=(mem_filter.mp ht).2.1;omega
      have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m=>0≤ t'.1∧v∈A t') =
        (Finset.univ.filter fun t' : Fin m=>v∈A t'):=by ext t';simp
    rw [hfilt];have:=hneed v;omega
  | succ s ih =>
    intro hsm
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
    let t : Fin m:=⟨s,hsm⟩
    let U : B13:=Finset.univ \ S (cols t)
    let usedE : Finset B13:=Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e)∩usedE).card
    let fut (v : Fin 13) : ℕ:=(Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t').card
    let Eavail : Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
    have hEavail2 : ∀ e∈Eavail,e.card=2:=fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e∈Eavail,e⊆U:=fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v≤ (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')).card:=by
      intro v
      let Ev:=(L.filter fun e=>e.card=2∧v∈e)∩usedE
      let Tv:=Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')
      have hex_col : ∀ e∈Ev,∃ i : Fin s,e∈M i:=fun e he=>by
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp (mem_inter.mp he).2;exact ⟨i,hi⟩
      let g : B13→ Fin m:=fun e =>
        if h : e∈Ev then ⟨(hex_col e h).choose.1,by omega⟩ else t
      have hg_maps : ∀ e∈Ev,g e∈Tv:=fun e he=>by
        simp only [g,dif_pos he,Tv,mem_filter,mem_univ,true_and]
        refine ⟨(hex_col e he).choose.2,fun hvS=>?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec)
          (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev:=fun e₁ h1 e₂ h2 hge=>by
        dsimp only [g] at hge;rw [dif_pos (mem_coe.mp h1),dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose=(hex_col e₂ (mem_coe.mp h2)).choose :=
          Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj:=hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂
          (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2
          (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r,f,hfinj,hAf,hfdeg⟩:=hstair t
    have hfU : ∀ i : Fin r,f i∈U:=fun i =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (hA_disj t) (hAf ▸ mem_image_of_mem f (mem_univ i))⟩
    let Iact : Finset (Fin r):=Finset.univ.filter fun i : Fin r=>mdegPrev (f i)+fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r:=Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card→ Fin 13:=fun j=>f (emb j)
    have hfAct_inj : Function.Injective fAct:=hfinj.comp emb.injective
    have hfAct_U : ∀ j : Fin Iact.card,fAct j∈U:=fun j=>hfU (emb j)
    have hdeg_core : ∀ j : Fin Iact.card,
        (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) ≤
        (Eavail.filter fun e=>fAct j∈e).card:=by
      intro j
      have hmemI : emb j∈Iact:=orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j))+fut (f (emb j)) < need (f (emb j)):=(mem_filter.mp hmemI).2
      have hle_pf:=hmdeg_le_pf (f (emb j))
      have hdeg_all:=hfdeg (emb j)
      let v:=f (emb j)
      let AllAvail:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)⊆Eavail.filter fun e=>v∈e:=by
        intro e he
        obtain ⟨heA,henotU⟩:=mem_sdiff.mp he
        obtain ⟨he2v,hdj⟩:=mem_filter.mp heA
        obtain ⟨heL,hec2,hve⟩:=mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL,hec2⟩,
          fun hu=>henotU (mem_inter.mpr ⟨he2v,hu⟩)⟩,hdj⟩,hve⟩
      have hc1 : AllAvail.card≤ (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card+mdegPrev v:=by
        have hsu : AllAvail⊆(AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)) ∪
            ((L.filter fun e=>e.card=2∧v∈e)∩usedE):=fun e he=>by
          by_cases h : e∈(L.filter fun e=>e.card=2∧v∈e)∩usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card ≤
          (Eavail.filter fun e=>fAct j∈e).card:=by
        convert card_le_card hsub_av using 2
      change (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) +
        min _ (need v - 1 - fut v)≤ AllAvail.card at hdeg_all
      change mdegPrev v+fut v < need v at hact
      change mdegPrev v≤ _ at hle_pf
      omega
    have hj_le_emb : ∀ j : Fin Iact.card,j.1≤ (emb j).1:=by
      have hmono : ∀ n : ℕ,∀ (a : Fin Iact.card),a.1=n→ a.1≤ (emb a).1:=by
        intro n
        induction n with
        | zero=>intro a ha;omega
        | succ n ihn =>
          intro a ha
          let a' : Fin Iact.card:=⟨n,by omega⟩
          have h1:=ihn a' rfl
          have h2 : emb a' < emb a:=emb.strictMono (by change n < a.1;omega)
          change n≤ (emb a').1 at h1;change (emb a').1 < (emb a).1 at h2;omega
      exact fun j=>hmono j.1 j rfl
    have hex_Mnew : ∃ Mnew⊆Eavail,
        (∀ e₁∈Mnew,∀ e₂∈Mnew,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ j : Fin Iact.card,∃ e∈Mnew,fAct j∈e:=by
      by_cases hUeven : U.card % 2=0
      · refine staircase_matching_even Eavail hEavail2 U hUeven hEavailU Iact.card fAct hfAct_inj hfAct_U fun j hjU=>?_
        have h1:=hdeg_core j
        rw [if_pos hUeven] at h1
        have h2:=hj_le_emb j
        omega
      · refine stM Eavail hEavail2 Iact.card fAct hfAct_inj fun j=>?_
        have h1:=hdeg_core j
        rw [if_neg hUeven] at h1
        have h2:=hj_le_emb j
        omega
    obtain ⟨Mnew,hMnewE,hMnew_match,hMnew_cov⟩:=hex_Mnew
    let M' : Fin (s+1)→ Finset B13:=fun i =>
      if h : i.1 < s then M ⟨i.1,h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M'=usedE∪Mnew:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,usedE]
      constructor
      · rintro ⟨i,hi⟩;dsimp only [M'] at hi;split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1,h⟩,hi⟩
        · exact Or.inr hi
      · rintro (⟨i,hi⟩ | hi)
        · exact ⟨⟨i.1,by omega⟩,by simp [M',i.2,hi]⟩
        · exact ⟨⟨s,by omega⟩,by simp [M',hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE:=disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M',?_,?_,?_,?_,?_⟩
    · intro i;dsimp only [M'];split_ifs with h
      · exact hsub ⟨i.1,h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i;dsimp only [M'];split_ifs with h
      · exact hmatch ⟨i.1,h⟩
      · exact hMnew_match
    · intro i e he;dsimp only [M'] at he;split_ifs at he with h
      · exact hdisjS ⟨i.1,h⟩ e he
      · have hti : (⟨i.1,lt_of_lt_of_le i.2 hsm⟩ : Fin m)=t:=Fin.ext (by have:=i.2;change i.1=s;omega)
        rw [hti];exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij;dsimp only [M'];split_ifs with hi hj hj
      · exact hpdisj ⟨i.1,hi⟩ ⟨j.1,hj⟩ (fun h=>hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1,hi⟩,mem_univ _,h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1,hj⟩,mem_univ _,h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card =
          (if v∈A t then 1 else 0)+fut v:=by
        have hdisj_f : Disjoint (if v∈A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2=>?_
            rw [mem_singleton.mp h1] at h2;have:=(mem_filter.mp h2).2.1;omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t') =
            (if v∈A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          ext t';simp only [mem_filter,mem_univ,true_and,mem_union]
          by_cases ht' : t'=t
          · subst ht';split_ifs with hv <;> simp [t,hv]
          · have hne : t'.1≠s:=fun h=>ht' (Fin.ext h)
            split_ifs <;> simp [t,ht'] <;> omega
        rw [hun,card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev:=hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m=>s+1≤ t'.1∧v∈A t').card=fut v:=rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v≤ ((L.filter fun e=>e.card=2∧v∈e)∩(usedE∪Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v∈A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v+fut v < need v
        · obtain ⟨i,_,rfl⟩:=mem_image.mp (hAf ▸ hvA)
          have hiI : i∈Iact:=mem_filter.mpr ⟨mem_univ i,hact⟩
          have hex_j : ∃ j : Fin Iact.card,emb j=i:=by
            have:=Finset.range_orderEmbOfFin Iact rfl
            have hm : i∈Set.range emb:=by rw [this];exact hiI
            exact hm
          obtain ⟨j,hj⟩:=hex_j
          obtain ⟨e,heMnew,hve⟩:=hMnew_cov j
          dsimp only [fAct] at hve;rw [hj] at hve
          have heL2v : e∈L.filter fun e=>e.card=2∧f i∈e:=by
            have heL2:=(mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1,(mem_filter.mp heL2).2,hve⟩
          have he_not_prev : e∉(L.filter fun e=>e.card=2∧f i∈e)∩usedE:=fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e=>e.card=2∧f i∈e)∩usedE) ⊆
              (L.filter fun e=>e.card=2∧f i∈e)∩(usedE∪Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v,mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc:=card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i)+1≤ _ at hinc
          change need (f i) - fut (f i)≤ _
          change need (f i) - (1+fut (f i))≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0+fut v)≤ mdegPrev v at hcov_prev
        omega
private def cumCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) : ℕ :=
  b+if 0 < evenFree c∧evenFree c≤ b then 1 else 0
private def nL2R (L : Finset B13) (v w : Fin 13) : Prop :=
  v≠w∧∀ e∈L,e.card=2→ ¬(v∈e∧w∈e)
private lemma nonL2Rel_iff_exists_L3 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    {v w : Fin 13} :
    nL2R L v w↔ v≠w∧∃ b∈L.filter fun b=>3≤ b.card,v∈b∧w∈b:=by
  constructor
  · rintro ⟨hne,hno2⟩
    refine ⟨hne,?_⟩
    obtain ⟨b,hbL,hvb,hwb⟩:=hcov v w hne
    have hge2:=hsize b hbL
    have hne2 : b.card≠2:=fun h2=>hno2 b hbL h2 ⟨hvb,hwb⟩
    exact ⟨b,mem_filter.mpr ⟨hbL,by omega⟩,hvb,hwb⟩
  · rintro ⟨hne,b,hb3,hvb,hwb⟩
    refine ⟨hne,fun e heL he2 ⟨hve,hwe⟩=>?_⟩
    obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
    have hne_be : b≠e:=fun h=>by subst h;omega
    have hsub : ({v,w} : B13)⊆b∩e:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hvb,hve⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb,hwe⟩
    have hc:=card_le_card hsub
    rw [card_pair hne] at hc
    have:=hlin b hbL e heL hne_be
    omega
private lemma card_nonL2Rel_from (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (v : Fin 13) :
    (Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let Bv:=L3.filter fun b=>v∈b
  have hEq : (Finset.univ.filter fun w : Fin 13=>nL2R L v w)=Bv.biUnion (fun b=>b.erase v):=by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_erase,Bv,L3]
    rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
    constructor
    · rintro ⟨hne,b,hb3,hvb,hwb⟩
      exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb⟩
    · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb⟩
      exact ⟨hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
  rw [hEq,card_biUnion]
  · have hsum : ∑ b∈Bv,(b.erase v).card=∑ b∈Bv,(2+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
      have hle4:=hb4 b hbL
      rw [card_erase_of_mem hvb]
      split_ifs <;> omega
    rw [hsum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : (Bv.filter fun b=>b.card=4)=L4.filter fun b=>v∈b:=by
      ext b;simp only [Bv,L3,L4,mem_filter]
      constructor
      · rintro ⟨⟨⟨hbL,_⟩,hvb⟩,h4⟩;exact ⟨⟨hbL,h4⟩,hvb⟩
      · rintro ⟨⟨hbL,h4⟩,hvb⟩;exact ⟨⟨⟨hbL,by omega⟩,hvb⟩,h4⟩
    rw [hf];rfl
  · intro b1 h1 b2 h2 hne
    refine disjoint_left.mpr fun w hw1 hw2=>?_
    obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
    obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
    obtain ⟨hwne,hwb1⟩:=mem_erase.mp hw1
    obtain ⟨_,hwb2⟩:=mem_erase.mp hw2
    have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hv1,hv2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
    have hc:=card_le_card hsub
    rw [card_pair hwne.symm] at hc
    have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
    omega
private lemma sum_nonL2Rel_all (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) :
    ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      6*(L.filter fun b=>3≤ b.card).card+6*(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  have h1 : ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*(∑ v : Fin 13,(L3.filter fun b=>v∈b).card) +
      ∑ v : Fin 13,(L4.filter fun b=>v∈b).card:=by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  rw [h1]
  have hsum_deg : ∀ S : Finset B13,∑ v : Fin 13,(S.filter fun b=>v∈b).card=∑ b∈S,b.card:=fun S=>by
    calc ∑ v : Fin 13,(S.filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈S,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈S,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈S,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
  rw [hsum_deg L3,hsum_deg L4]
  have hL3_sum : ∑ b∈L3,b.card=3*L3.card+L4.card:=by
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hL4_sum : ∑ b∈L4,b.card=4*L4.card:=by
    calc ∑ b∈L4,b.card=∑ _b∈L4,4:=sum_congr rfl fun b hb=>(mem_filter.mp hb).2
      _=4*L4.card:=by rw [sum_const,smul_eq_mul,mul_comm]
  rw [hL3_sum,hL4_sum];dsimp only [L3,L4];omega
private theorem bc_pen_ordered_pairs_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card+(6*L3.card+6*L4.card) ≤
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card) +
        H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hsym : ∀ v w : Fin 13,nL2R L v w↔ nL2R L w v:=fun v w=>by
    constructor <;> rintro ⟨hne,h⟩ <;> exact ⟨hne.symm,fun e heL he2 ⟨h1,h2⟩=>h e heL he2 ⟨h2,h1⟩⟩
  let P_AA:=∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card
  let P_AH:=∑ v∈Vact,(Hset.filter fun w=>nL2R L v w).card
  let P_HA:=∑ v∈Hset,(Vact.filter fun w=>nL2R L v w).card
  let P_HH:=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
  have hpart_w : ∀ v : Fin 13,
      (Finset.univ.filter fun w : Fin 13=>nL2R L v w).card =
      (Vact.filter fun w=>nL2R L v w).card+(Hset.filter fun w=>nL2R L v w).card:=fun v=>by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [hu,filter_union,card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
  have htot : P_AA+P_AH+P_HA+P_HH=6*L3.card+6*L4.card:=by
    have h1:=sum_nonL2Rel_all L hsize hlin hcov hb4
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    have h1' : (∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card) +
        (∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card) =
        6*L3.card+6*L4.card:=by
      rw [← sum_union hdj,← hu];exact h1
    have hA : ∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card=P_AA+P_AH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    have hH : ∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nL2R L v w).card=P_HA+P_HH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    omega
  have hAH_eq : P_AH=P_HA:=by
    calc P_AH=∑ v∈Vact,∑ w∈Hset,(if nL2R L v w then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L v w then 1 else 0):=Finset.sum_comm
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L w v then 1 else 0) :=
            sum_congr rfl fun w _=>sum_congr rfl fun v _=>by simp [hsym v w]
      _=P_HA:=sum_congr rfl fun w _=>by rw [sum_boole];rfl
  have hsumA : P_AA+P_AH =
      ∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card):=by
    calc P_AA+P_AH=∑ v∈Vact,(Finset.univ.filter fun w=>nL2R L v w).card:=by
            rw [← sum_add_distrib];exact sum_congr rfl fun v _=>(hpart_w v).symm
      _=∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card) :=
            sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  have hHH_le : P_HH≤ H*(H - 1):=by
    calc P_HH=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card:=rfl
      _≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  have h2sum : 2*(P_AA+P_AH) =
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card):=by
    rw [hsumA,mul_sum];exact sum_congr rfl fun v _=>by omega
  change P_AA+(6*L3.card+6*L4.card)≤ _
  omega
private def sDot (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) : ℤ :=
  lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) 0
private lemma sparseDot_foldl_shift (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) (init : ℤ) :
    lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) init=init+sDot lam f:=by
  induction lam generalizing init with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [List.foldl_cons,sDot]
    rw [ih,ih (0+(p.2 : ℤ)*f p.1)]
    ring
private lemma sparseDot_sum {α : Type*} (S : Finset α) (lam : List (ℕ × ℕ)) (g : ℕ→ α→ ℤ) :
    ∑ x∈S,sDot lam (fun r=>g r x)=sDot lam (fun r=>∑ x∈S,g r x):=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hL : ∀ x∈S,rs.foldl (fun acc q=>acc+(q.2 : ℤ)*g q.1 x) ((p.2 : ℤ)*g p.1 x) =
        (p.2 : ℤ)*g p.1 x+sDot rs (fun r=>g r x):=fun x _ =>
      sparseDot_foldl_shift rs (fun r=>g r x) ((p.2 : ℤ)*g p.1 x)
    rw [sum_congr rfl hL,sum_add_distrib,← mul_sum,ih]
    rw [sparseDot_foldl_shift rs (fun r=>∑ x∈S,g r x) ((p.2 : ℤ)*∑ x∈S,g p.1 x)]
private lemma sparseDot_le (lam : List (ℕ × ℕ)) (f g : ℕ→ ℤ) (h : ∀ r,f r≤ g r) :
    sDot lam f≤ sDot lam g:=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift,sparseDot_foldl_shift]
    have hp : (p.2 : ℤ)*f p.1≤ (p.2 : ℤ)*g p.1 :=
      mul_le_mul_of_nonneg_left (h p.1) (Int.natCast_nonneg p.2)
    linarith
private theorem farkas_direct_bcpen_cap
    (Vact Ac : B13) (hAc_sub : Ac⊆Vact)
    (ty : Fin 13→ ℕ)
    (X : ℕ→ ℕ) (df : ℕ→ ℕ) (d3v d4v : ℕ→ ℕ)
    (D b L3c L4c H : ℕ)
    (hPAA : ∑ v∈Ac,df (ty v)+(6*L3c+6*L4c) ≤
      ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1))
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (S_lam mu : ℕ) (hS : 0 < S_lam) (lam : List (ℕ × ℕ))
    (hcol_in : ∀ v∈Ac,
      ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) +
        (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hcol_out : ∀ v∈Vact,v∉Ac →
      (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB+(mu : ℤ)*((H*(H - 1) : ℕ) : ℤ) ≤
      ((S_lam*D*b : ℕ) : ℤ)+(mu : ℤ)*((6*L3c+6*L4c : ℕ) : ℤ)) :
    ∑ v∈Ac,X (ty v)≤ D*b:=by
  suffices hmul : S_lam*∑ v∈Ac,X (ty v)≤ S_lam*(D*b) from
    Nat.le_of_mul_le_mul_left hmul hS
  have h1 : S_lam*∑ v∈Ac,X (ty v) ≤
      (∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)))+mu*∑ v∈Ac,df (ty v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v _=>by omega
  have h2 : ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) ≤
      sDot lam rowB:=by
    have hsplit : ∑ v∈Vact,((if v∈Ac then (S_lam*X (ty v) - mu*df (ty v) : ℕ) else 0 : ℤ) +
          (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ)) ≤
        ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=by
      refine sum_le_sum fun v hv=>?_
      by_cases hva : v∈Ac
      · simp only [if_pos hva];exact hcol_in v hva
      · simp only [if_neg hva,zero_add];exact hcol_out v hv hva
    have hA_eq : ∑ v∈Vact,(if v∈Ac then ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) else 0) =
        ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ):=by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hAc_sub,Nat.cast_sum]
    have hM_eq : ∑ v∈Vact,(mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) =
        (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ):=by
      rw [← mul_sum,← Nat.cast_sum]
    rw [sum_add_distrib,hA_eq,hM_eq] at hsplit
    calc _≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=hsplit
      _=sDot lam (fun r=>∑ v∈Vact,rowA r (ty v)):=sparseDot_sum Vact lam (fun r v=>rowA r (ty v))
      _≤ sDot lam rowB:=sparseDot_le lam _ _ hrows
  have hPAA_z : ((∑ v∈Ac,df (ty v) : ℕ) : ℤ)+((6*L3c+6*L4c : ℕ) : ℤ) ≤
      ((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ)+((H*(H - 1) : ℕ) : ℤ):=by
    exact_mod_cast hPAA
  have h1_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ) ≤
      ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Ac,df (ty v) : ℕ) : ℤ):=by
    exact_mod_cast h1
  have hmu_nn : (0 : ℤ)≤ (mu : ℤ):=Int.natCast_nonneg mu
  have hPAA_mul:=mul_le_mul_of_nonneg_left hPAA_z hmu_nn
  have hfin_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ)≤ ((S_lam*(D*b) : ℕ) : ℤ):=by
    have hcast : ((S_lam*D*b : ℕ) : ℤ)=((S_lam*(D*b) : ℕ) : ℤ):=by
      rw [Nat.mul_assoc]
    linarith
  exact_mod_cast hfin_z
private theorem hrow_L3_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    4*L3.card+2*L4.card ≤
      2*∑ v∈Vact,(L3.filter fun b=>v∈b).card+H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot_d3 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card +
      ∑ v∈Hset,(L3.filter fun b=>v∈b).card=3*L3.card+L4.card:=by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [← sum_union hdj,← hu]
    have hsum_deg : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [hsum_deg]
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hH_d3 : ∑ v∈Hset,(L3.filter fun b=>v∈b).card=∑ b∈L3,(b∩Hset).card:=by
    calc ∑ v∈Hset,(L3.filter fun b=>v∈b).card
        = ∑ v∈Hset,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L3,∑ v∈Hset,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈L3,(b∩Hset).card:=sum_congr rfl fun b _=>by
            rw [sum_boole]
            have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
            rw [hf];rfl
  have hquad : 2*∑ b∈L3,(b∩Hset).card ≤
      2*L3.card+∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
    have h2L3 : 2*L3.card=∑ _b∈L3,2:=by rw [sum_const,smul_eq_mul,mul_comm]
    rw [mul_sum,h2L3,← sum_add_distrib]
    refine sum_le_sum fun b _=>?_
    rcases (b∩Hset).card with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel];nlinarith
  have hP_HH : ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1)≤ H*(H - 1):=by
    have hper_v : ∀ v∈Hset,
        (Hset.filter fun w=>nL2R L v w).card =
          ∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0):=fun v hvH=>by
      let Bv:=L3.filter fun b=>v∈b
      have hEq : (Hset.filter fun w=>nL2R L v w)=Bv.biUnion (fun b=>(b∩Hset).erase v):=by
        ext w
        simp only [mem_filter,mem_biUnion,mem_erase,mem_inter,Bv,L3]
        rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
        constructor
        · rintro ⟨hwH,hne,b,hb3,hvb,hwb⟩
          exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb,hwH⟩
        · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb,hwH⟩
          exact ⟨hwH,hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
      rw [hEq,card_biUnion]
      · rw [← sum_filter]
        refine sum_congr rfl fun b hb=>?_
        exact card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2,hvH⟩)
      · intro b1 h1 b2 h2 hne
        refine disjoint_left.mpr fun w hw1 hw2=>?_
        obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
        obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
        obtain ⟨hwne,hwb1'⟩:=mem_erase.mp hw1
        have hwb1 : w∈b1:=(mem_inter.mp hwb1').1
        obtain ⟨_,hwb2'⟩:=mem_erase.mp hw2
        have hwb2 : w∈b2:=(mem_inter.mp hwb2').1
        have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hv1,hv2⟩
          · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
        have hc:=card_le_card hsub
        rw [card_pair hwne.symm] at hc
        have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
        omega
    have hsum_eq : ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card =
        ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
      calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
          = ∑ v∈Hset,∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0) :=
              sum_congr rfl fun v hv=>hper_v v hv
        _=∑ b∈L3,∑ v∈Hset,(if v∈b then (b∩Hset).card - 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=sum_congr rfl fun b _=>by
              rw [← sum_filter,sum_const,smul_eq_mul]
              have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
              rw [hf]
    rw [← hsum_eq]
    calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
        ≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  omega
private theorem farkas_direct_infeas
    (Vact : B13) (ty : Fin 13→ ℕ)
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (lam : List (ℕ × ℕ))
    (hcol : ∀ v∈Vact,0≤ sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB < 0) :
    False:=by
  have h1 : (0 : ℤ)≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)) :=
    sum_nonneg fun v hv=>hcol v hv
  have h2 : ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v))≤ sDot lam rowB:=by
    rw [sparseDot_sum Vact lam (fun r v=>rowA r (ty v))]
    exact sparseDot_le lam _ _ hrows
  linarith
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  Finset.univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔ ∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
private def sumNat (n : ℕ) (f : ℕ→ ℕ) : ℕ :=
  (List.range n).foldl (fun acc j=>acc+f j) 0
private lemma sNEq (n : ℕ) (f : ℕ→ ℕ) :
    sumNat n f=∑ i : Fin n,f i.1:=by
  induction n with
  | zero=>simp [sumNat]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih]
    unfold sumNat
    rw [List.range_succ,List.foldl_append]
    simp
private def pairGPrevNat (allowB pairGB : ℕ→ Bool) (c : ℕ) : ℕ :=
  let bef:=sumNat c fun j=>if allowB j then 1 else 0
  let befPG:=sumNat c fun j=>if allowB j&&pairGB j then 1 else 0
  if pairGB c then bef - befPG else (bef - befPG)+min 1 befPG
private def pairGPrevBound {m : ℕ} (allow pairG : Finset (Fin m)) (c : Fin m) : ℕ :=
  let bef:=(allow.filter fun j=>j.1 < c.1).card
  let befPG:=(allow.filter fun j=>j.1 < c.1∧j∈pairG).card
  if c∈pairG then bef - befPG else (bef - befPG)+min 1 befPG
private lemma future_slack_pairgroup {m : ℕ} (Sch allow pairG : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hcard : Sch.card=nd) (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card≤ min (nd - 1) (pairGPrevBound allow pairG c):=by
  let Slt:=Sch.filter fun j=>j.1 < c.1
  let Sgt:=Sch.filter fun j=>c.1 < j.1
  have hpart_Sch : Slt.card+1+Sgt.card=Sch.card:=by
    have hdj1 : Disjoint Slt {c}:=disjoint_left.mpr fun j h1 h2=>by
      have:=(mem_filter.mp h1).2;rw [mem_singleton.mp h2] at this;omega
    have hdj2 : Disjoint (Slt∪{c}) Sgt:=disjoint_left.mpr fun j h1 h2=>by
      have hgt:=(mem_filter.mp h2).2
      rcases mem_union.mp h1 with hlt | heq
      · have:=(mem_filter.mp hlt).2;omega
      · rw [mem_singleton.mp heq] at hgt;omega
    have hu : (Slt∪{c})∪Sgt=Sch:=by
      ext j;simp only [Slt,Sgt,mem_union,mem_filter,mem_singleton]
      constructor
      · rintro ((⟨hj,_⟩ | rfl) | ⟨hj,_⟩);exact hj;exact hc;exact hj
      · intro hj
        rcases lt_trichotomy j.1 c.1 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hj,h1⟩)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr ⟨hj,h3⟩
    rw [← hu,card_union_of_disjoint hdj2,card_union_of_disjoint hdj1,card_singleton]
  have hSlt_eq : nd - 1 - Sgt.card=Slt.card:=by omega
  rw [hSlt_eq]
  refine le_min (by omega) ?_
  have hpart_lt : (Slt \ pairG).card+(Slt∩pairG).card=Slt.card:=by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hA_part : (allow.filter fun j=>j.1 < c.1∧j∉pairG).card +
      (allow.filter fun j=>j.1 < c.1∧j∈pairG).card =
      (allow.filter fun j=>j.1 < c.1).card:=by
    have hd : Disjoint (allow.filter fun j=>j.1 < c.1∧j∉pairG)
        (allow.filter fun j=>j.1 < c.1∧j∈pairG) :=
      disjoint_left.mpr fun j h1 h2=>(mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← card_union_of_disjoint hd];congr 1
    ext j;simp only [mem_union,mem_filter];tauto
  have h1 : (Slt \ pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∉pairG).card :=
    card_le_card fun j hj=>by
      have hjS:=(mem_sdiff.mp hj).1;have hjnp:=(mem_sdiff.mp hj).2
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hjS).1,(mem_filter.mp hjS).2,hjnp⟩
  dsimp only [pairGPrevBound]
  split_ifs with hcpg
  · have h2 : (Slt∩pairG).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro j hj
      have hjlt : j.1 < c.1:=(mem_filter.mp (mem_inter.mp hj).1).2
      have hne : j≠c:=fun h=>by rw [h] at hjlt;omega
      have hsub2 : ({j,c} : Finset (Fin m))⊆Sch∩pairG :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,hcpg⟩))
      have:=(card_pair hne).symm ▸ card_le_card hsub2;omega
    omega
  · have h2a : (Slt∩pairG).card≤ 1 :=
      (card_le_card fun j hj=>mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩).trans hpg
    have h2b : (Slt∩pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∈pairG).card :=
      card_le_card fun j hj=>mem_filter.mpr ⟨hsub (mem_filter.mp (mem_inter.mp hj).1).1,
        (mem_filter.mp (mem_inter.mp hj).1).2,(mem_inter.mp hj).2⟩
    omega
private def extRowA (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c : ℕ) (r i : ℕ) : ℤ :=
  if r < nR0 then baseA r i
  else if r=nR0 then 1
  else if r=nR0+1 then -1
  else if r=nR0+2 then -2*(d3v i : ℤ)
  else if r=nR0+3 then if inCB i c then 0 else 1
  else if r=nR0+4 then if inCB i c then 0 else -1
  else 0
private def extRowB (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (r : ℕ) : ℤ :=
  if r < nR0 then baseB r
  else if r=nR0 then ((13 - H : ℕ) : ℤ)
  else if r=nR0+1 then -((13 - H : ℕ) : ℤ)
  else if r=nR0+2 then ((H*(H - 1) : ℕ) : ℤ) - ((4*L3c+2*n4 : ℕ) : ℤ)
  else if r=nR0+3 then (uc : ℤ)
  else if r=nR0+4 then -(uc : ℤ)
  else 0
private def ResEdge {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v∨0 < f v u
private def netFlow {N : ℕ} (f : Fin N→ Fin N→ ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N,(f x y : ℤ)) - (∑ y : Fin N,(f y x : ℤ))
private noncomputable def augOne {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) :
    Fin N→ Fin N→ ℕ :=
  if f u v < cap u v then
    fun a b=>if a=u∧b=v then f a b+1 else f a b
  else
    fun a b=>if a=v∧b=u then f a b - 1 else f a b
private lemma augOne_le {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (hcap : ∀ a b,f a b≤ cap a b)
    (u v : Fin N) (a b : Fin N) : augOne cap f u v a b≤ cap a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];split_ifs with h2
    · rcases h2 with ⟨rfl,rfl⟩;omega
    · exact hcap a b
  · rw [if_neg hlt];split_ifs
    · have:=hcap a b;omega
    · exact hcap a b
private lemma augOne_eq_other {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v a b : Fin N)
    (h1 : ¬ (a=u∧b=v)) (h2 : ¬ (a=v∧b=u)) :
    augOne cap f u v a b=f a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];rw [if_neg h1]
  · rw [if_neg hlt];rw [if_neg h2]
private lemma augOne_netFlow {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (huv : ResEdge cap f u v) (x : Fin N) :
    netFlow (augOne cap f u v) x =
      netFlow f x+(if x=u then (1 : ℤ) else 0) - (if x=v then (1 : ℤ) else 0):=by
  dsimp only [augOne,netFlow]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have hsum1 : ∑ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ))+(if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ)+(if x=u∧y=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ))+(if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ)+(if y=u∧x=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    rw [hsum1,hsum2];ring
  · rw [if_neg hlt]
    have hpos : 0 < f v u:=huv.resolve_left hlt
    have hsum1 : ∑ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ)) - (if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) - (if x=v∧y=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    have hsum2 : ∑ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ)) - (if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) - (if y=v∧x=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    rw [hsum1,hsum2];ring
private noncomputable def augPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) :
    List (Fin N)→ (Fin N→ Fin N→ ℕ)
  | []=>f
  | [_]=>f
  | u :: v :: rest=>augPath cap (augOne cap f u v) (v :: rest)
private def IsResPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) : List (Fin N)→ Prop
  | []=>False
  | [_]=>True
  | u :: v :: rest=>ResEdge cap f u v∧IsResPath cap f (v :: rest)
private lemma isResPath_augOne_tail {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (rest : List (Fin N)) (hnd : (u :: v :: rest).Nodup)
    (hp : IsResPath cap f (v :: rest)) :
    IsResPath cap (augOne cap f u v) (v :: rest):=by
  have hu_notin : u∉v :: rest:=(List.nodup_cons.mp hnd).1
  suffices h : ∀ (l : List (Fin N)),u∉l→ IsResPath cap f l→ IsResPath cap (augOne cap f u v) l from
    h (v :: rest) hu_notin hp
  intro l
  induction l with
  | nil=>intro _ h;exact h
  | cons a t ih =>
    cases t with
    | nil=>intro _ _;trivial
    | cons b t' =>
      intro hnu ⟨hab,hrest⟩
      have hau : a≠u:=fun h=>hnu (h ▸ List.mem_cons_self)
      have hbu : b≠u:=fun h=>hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have hab' : ResEdge cap (augOne cap f u v) a b:=by
        dsimp only [ResEdge] at hab ⊢
        rw [augOne_eq_other cap f u v a b (fun h=>hau h.1) (fun h=>hbu h.2),
            augOne_eq_other cap f u v b a (fun h=>hbu h.1) (fun h=>hau h.2)]
        exact hab
      exact ⟨hab',ih (fun h=>hnu (List.mem_cons_of_mem _ h)) hrest⟩
private lemma augPath_spec {N : ℕ} (cap : Fin N→ Fin N→ ℕ) :
    ∀ (p : List (Fin N)) (f : Fin N→ Fin N→ ℕ) (a b : Fin N),
      (∀ x y,f x y≤ cap x y) →
      p.Nodup→ IsResPath cap f p→ p.head?=some a→ p.getLast?=some b →
      (∀ x y,augPath cap f p x y≤ cap x y)∧
      ∀ x : Fin N,netFlow (augPath cap f p) x =
        netFlow f x+(if x=a then (1 : ℤ) else 0) - (if x=b then (1 : ℤ) else 0):=by
  intro p
  induction p with
  | nil=>intro _ _ _ _ _ hp;cases hp
  | cons u t ih =>
    cases t with
    | nil =>
      intro f a b hcap _ _ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      simp only [List.getLast?_singleton,Option.some.injEq] at hlt
      subst hhd;subst hlt
      exact ⟨hcap,fun x=>by dsimp only [augPath];ring⟩
    | cons v rest =>
      intro f a b hcap hnd ⟨huv,hrest⟩ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      subst hhd
      have hlt' : (v :: rest).getLast?=some b:=by simpa [List.getLast?_cons_cons] using hlt
      have hcap1:=augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup:=(List.nodup_cons.mp hnd).2
      have hrest1:=isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2,hnet2⟩:=ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2,fun x=>?_⟩
      dsimp only [augPath];rw [hnet2 x,augOne_netFlow cap f u v huv x];ring
private lemma exists_nodup_resPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (a b : Fin N)
    (hex : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some a∧p.getLast?=some b) :
    ∃ p : List (Fin N),p.Nodup∧IsResPath cap f p∧p.head?=some a∧p.getLast?=some b:=by
  have hexn : ∃ n : ℕ,∃ p : List (Fin N),p.length=n∧IsResPath cap f p∧
      p.head?=some a∧p.getLast?=some b :=
    let ⟨p,hp⟩:=hex;⟨p.length,p,rfl,hp⟩
  obtain ⟨p,hlen,hres,hhd,hlt⟩:=Nat.find_spec hexn
  refine ⟨p,?_,hres,hhd,hlt⟩
  by_contra hdup
  have hsplit : ∃ (l₁ l₂ l₃ : List (Fin N)) (x : Fin N),p=l₁ ++ x :: l₂ ++ x :: l₃:=by
    clear hlen hres hhd hlt hex hexn
    induction p with
    | nil=>exact absurd List.nodup_nil hdup
    | cons y ys ih =>
      rw [List.nodup_cons] at hdup;push Not at hdup
      by_cases hy : y∈ys
      · obtain ⟨l₂,l₃,rfl⟩:=List.append_of_mem hy;exact ⟨[],l₂,l₃,y,rfl⟩
      · obtain ⟨l₁,l₂,l₃,x,rfl⟩:=ih (hdup hy);exact ⟨y :: l₁,l₂,l₃,x,rfl⟩
  obtain ⟨l₁,l₂,l₃,x,rfl⟩:=hsplit
  let p':=l₁ ++ x :: l₃
  have hlen_lt : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length:=by
    simp only [p',List.length_append,List.length_cons];omega
  have hres_app : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ z :: v)→ IsResPath cap f (u ++ [z])∧IsResPath cap f (z :: v):=by
    intro u
    induction u with
    | nil=>intro v z h;exact ⟨trivial,h⟩
    | cons w ws ih =>
      intro v z h
      cases ws with
      | nil=>rcases h with ⟨hwz,hzv⟩;exact ⟨⟨hwz,trivial⟩,hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2,hrest⟩
        obtain ⟨h1,h2⟩:=ih v z hrest;exact ⟨⟨hww2,h1⟩,h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ [z])→ IsResPath cap f (z :: v)→ IsResPath cap f (u ++ z :: v):=by
    intro u
    induction u with
    | nil=>intro v z _ h;exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil=>rcases h1 with ⟨hwz,_⟩;exact ⟨hwz,h2⟩
      | cons w2 ws2=>rcases h1 with ⟨hww2,h1'⟩;exact ⟨hww2,ih v z h1' h2⟩
  have h12:=hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3:=(hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IsResPath cap f p':=hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head?=some a:=by
    cases l₁ with
    | nil=>simp only [p',List.nil_append,List.head?_cons] at hhd ⊢;exact hhd
    | cons w ws=>simp only [p',List.cons_append,List.head?_cons] at hhd ⊢;exact hhd
  have hlt' : p'.getLast?=some b:=by
    have hne1 : (x :: l₃)≠[]:=List.cons_ne_nil _ _
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast?=(x :: l₃).getLast?:=by
      rw [show l₁ ++ x :: l₂ ++ x :: l₃=(l₁ ++ x :: l₂) ++ x :: l₃ by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hne1]
    rw [List.getLast?_append_of_ne_nil _ hne1,← h1,hlt]
  have hmin:=Nat.find_min' hexn ⟨p',rfl,hres',hhd',hlt'⟩
  omega
private lemma ford_fulkerson_flow_or_cut {N : ℕ} (cap : Fin N→ Fin N→ ℕ)
    (src sink : Fin N) (hne : src≠sink) (T : ℕ) :
    (∃ f : Fin N→ Fin N→ ℕ,
      (∀ u v,f u v≤ cap u v)∧
      (∀ x,x≠src→ x≠sink→ netFlow f x=0)∧
      (T : ℤ)≤ netFlow f src)∨
    (∃ S : Finset (Fin N),src∈S∧sink∉S∧
      ∑ u∈S,∑ v∈Finset.univ \ S,cap u v < T):=by
  let Valid (f : Fin N→ Fin N→ ℕ) : Prop :=
    (∀ u v,f u v≤ cap u v)∧(∀ x,x≠src→ x≠sink→ netFlow f x=0)
  let M : ℕ:=∑ y : Fin N,cap src y
  have hval_le : ∀ f,Valid f→ netFlow f src≤ (M : ℤ):=fun f ⟨hcap,_⟩=>by
    have h1 : ∑ y : Fin N,(f src y : ℤ)≤ ∑ y : Fin N,(cap src y : ℤ) :=
      sum_le_sum fun y _=>Int.ofNat_le.mpr (hcap src y)
    have h2 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
    dsimp only [netFlow,M];push_cast;omega
  have h0 : Valid (fun _ _=>0) :=
    ⟨fun _ _=>Nat.zero_le _,fun _ _ _=>by simp [netFlow]⟩
  have hdef_ex : ∃ d : ℕ,∃ f,Valid f∧(M : ℤ) - netFlow f src=(d : ℤ) :=
    ⟨M,fun _ _=>0,h0,by simp [netFlow]⟩
  obtain ⟨f,hVf,hf_min⟩:=Nat.find_spec hdef_ex
  by_cases hreach : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some sink
  · exfalso
    obtain ⟨p,hnd,hres,hhd,hlt⟩:=exists_nodup_resPath cap f src sink hreach
    obtain ⟨hcap',hnet'⟩:=augPath_spec cap p f src sink hVf.1 hnd hres hhd hlt
    have hVf' : Valid (augPath cap f p):=⟨hcap',fun x hxs hxt=>by
      rw [hnet' x,if_neg hxs,if_neg hxt,hVf.2 x hxs hxt];ring⟩
    have hsrc' : netFlow (augPath cap f p) src=netFlow f src+1:=by
      rw [hnet' src,if_pos rfl,if_neg hne];ring
    have hleM:=hval_le _ hVf'
    have hd'_eq : (M : ℤ) - netFlow (augPath cap f p) src=((Nat.find hdef_ex - 1 : ℕ) : ℤ):=by
      have hpos : 1≤ Nat.find hdef_ex:=by omega
      omega
    have hmin:=Nat.find_min' hdef_ex ⟨augPath cap f p,hVf',hd'_eq⟩
    omega
  · let S : Finset (Fin N):=Finset.univ.filter fun x =>
      ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some x
    have hsrcS : src∈S:=mem_filter.mpr ⟨mem_univ _,[src],trivial,rfl,rfl⟩
    have hsinkS : sink∉S:=fun hs=>hreach (mem_filter.mp hs).2
    have hcut_eq : ∀ u∈S,∀ v∈Finset.univ \ S,f u v=cap u v∧f v u=0:=fun u hu v hv=>by
      have hv_not : v∉S:=(mem_sdiff.mp hv).2
      have hno : ¬ ResEdge cap f u v:=fun huv=>by
        obtain ⟨p,hres,hhd,hlt⟩:=(mem_filter.mp hu).2
        have hres_ext : ∀ (l : List (Fin N)),IsResPath cap f l→ l.getLast?=some u →
            IsResPath cap f (l ++ [v]):=by
          intro l
          induction l with
          | nil=>intro h;cases h
          | cons a t ih =>
            cases t with
            | nil =>
              intro _ hl;simp only [List.getLast?_singleton,Option.some.injEq] at hl
              subst hl;exact ⟨huv,trivial⟩
            | cons b t' =>
              intro ⟨hab,ht⟩ hl
              exact ⟨hab,ih ht (by simpa [List.getLast?_cons_cons] using hl)⟩
        have hhd_ext : (p ++ [v]).head?=some src:=by
          cases p with
          | nil=>cases hres
          | cons a t=>simpa using hhd
        have hlt_ext : (p ++ [v]).getLast?=some v:=by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)];rfl
        exact hv_not (mem_filter.mpr ⟨mem_univ _,p ++ [v],hres_ext p hres hlt,hhd_ext,hlt_ext⟩)
      dsimp only [ResEdge] at hno;push Not at hno
      have hle:=hVf.1 u v;omega
    have hsum_lhs : ∑ x∈S,netFlow f x=netFlow f src:=by
      rw [← add_sum_erase S (netFlow f) hsrcS]
      have h0s : ∑ x∈S.erase src,netFlow f x=0 :=
        sum_eq_zero fun x hx=>hVf.2 x (mem_erase.mp hx).1 (fun h=>hsinkS (h ▸ (mem_erase.mp hx).2))
      rw [h0s,add_zero]
    have hsum_rhs : ∑ x∈S,netFlow f x =
        ∑ u∈S,∑ v∈Finset.univ \ S,(cap u v : ℤ):=by
      have h1 : ∑ x∈S,netFlow f x =
          (∑ x∈S,∑ y∈S,(f x y : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ)) -
          (∑ x∈S,∑ y∈S,(f y x : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)):=by
        dsimp only [netFlow];rw [sum_sub_distrib];congr 1
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
      have hswap : ∑ x∈S,∑ y∈S,(f y x : ℤ)=∑ x∈S,∑ y∈S,(f x y : ℤ):=Finset.sum_comm
      rw [h1,hswap]
      have hzero : ∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)=0 :=
        sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>by rw [(hcut_eq x hx y hy).2];rfl
      have hcap_s : ∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ) =
          ∑ x∈S,∑ y∈Finset.univ \ S,(cap x y : ℤ) :=
        sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>by rw [(hcut_eq x hx y hy).1]
      rw [hzero,hcap_s];ring
    by_cases hT : (T : ℤ)≤ netFlow f src
    · exact Or.inl ⟨f,hVf.1,hVf.2,hT⟩
    · refine Or.inr ⟨S,hsrcS,hsinkS,?_⟩
      have hcast : ((∑ u∈S,∑ v∈Finset.univ \ S,cap u v : ℕ) : ℤ)=netFlow f src:=by
        push_cast;rw [← hsum_rhs,hsum_lhs]
      omega
private def sinkCapGen {m : ℕ} (capC : Fin m→ ℕ→ ℕ) (c : Fin m) (k : Fin 13) : ℕ :=
  capC c (k.1+1) - capC c k.1
private lemma sum_sinkCapGen_eq {m : ℕ} (capC : Fin m→ ℕ→ ℕ)
    (h0 : ∀ c,capC c 0=0)
    (hmono : ∀ c k,k < 13→ capC c k≤ capC c (k+1))
    (c : Fin m) (b : ℕ) (hb : b≤ 13) :
    ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCapGen capC c k=capC c b:=by
  induction b with
  | zero =>
    have hemp : Finset.univ.filter (fun k : Fin 13=>k.1 < 0)=∅:=by ext k;simp
    rw [hemp,sum_empty,h0 c]
  | succ b ih =>
    let kb : Fin 13:=⟨b,by omega⟩
    have hsplit : Finset.univ.filter (fun k : Fin 13=>k.1 < b+1) =
        insert kb (Finset.univ.filter (fun k : Fin 13=>k.1 < b)):=by
      ext k;simp only [mem_filter,mem_univ,true_and,mem_insert,kb,Fin.ext_iff];omega
    have hnot : kb∉Finset.univ.filter (fun k : Fin 13=>k.1 < b):=by
      simp [kb]
    rw [hsplit,sum_insert hnot,ih (by omega)]
    dsimp only [sinkCapGen,kb]
    have hm:=hmono c b (by omega)
    omega
set_option maxHeartbeats 800000 in
private lemma eSSPG {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (capC : Fin m→ ℕ→ ℕ)
    (hcap0 : ∀ c,capC c 0=0)
    (hcap_mono : ∀ c k,k < 13→ capC c k≤ capC c (k+1))
    (hcut : ∀ b : Fin m→ ℕ,(∀ c,b c≤ 13) →
      ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,capC c (b c)) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,b≤ 13 →
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b).card ≤
          capC c b):=by
  let N:=28+13*m
  let src : Fin N:=⟨0,by omega⟩
  let sink : Fin N:=⟨1,by omega⟩
  let vNode (v : Fin 13) : Fin N:=⟨2+v.1,by omega⟩
  let gNode (v : Fin 13) : Fin N:=⟨15+v.1,by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N:=⟨28+13*c.1+k.1,by
    have:=c.2;have:=k.2;dsimp only [N];nlinarith⟩
  let T : ℕ:=∑ v : Fin 13,need v
  let cap' : Fin N→ Fin N→ ℕ:=fun x y =>
    if h0 : x.1=0∧2≤ y.1∧y.1 < 15 then
      need ⟨y.1 - 2,by have:=h0.2.2;omega⟩
    else if hvg : 2≤ x.1∧x.1 < 15∧y.1=x.1+13 then
      1
    else if h1 : 2≤ x.1∧x.1 < 15∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 2,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h1.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∉pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if h2 : 15≤ x.1∧x.1 < 28∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 15,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h2.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∈pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if 28≤ x.1∧28≤ y.1∧(x.1 - 28) / 13=(y.1 - 28) / 13∧x.1=y.1+1 then
      T+1
    else if hcs : 28≤ x.1∧y.1=1 then
      let c : Fin m:=⟨(x.1 - 28) / 13,by
        have hx:=x.2;have hx28:=hcs.1;dsimp only [N] at hx
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : Fin 13:=⟨(x.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩
      sinkCapGen capC c k
    else 0
  have hcap_src_v : ∀ v : Fin 13,cap' src (vNode v)=need v:=fun v=>by
    dsimp only [cap',src,vNode];rw [dif_pos (by omega)];congr 1;apply Fin.ext;simp
  have hcap_src_other : ∀ y : Fin N,(∀ v : Fin 13,y≠vNode v)→ cap' src y=0:=fun y hy=>by
    dsimp only [cap',src]
    by_cases h0 : 0=0∧2≤ y.1∧y.1 < 15
    · exfalso;exact hy ⟨y.1 - 2,by omega⟩ (Fin.ext (by dsimp only [vNode];omega))
    · rw [dif_neg h0,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  have hcap_vg : ∀ v : Fin 13,cap' (vNode v) (gNode v)=1:=fun v=>by
    dsimp only [cap',vNode,gNode];rw [dif_neg (by omega),dif_pos (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) =
        if c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',vNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2+v.1 - 2,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_gc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (gNode v) (cNode c k) =
        if c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',gNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨15+v.1 - 15,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
      cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩)=T+1:=fun c k hk=>by
    dsimp only [cap',cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_pos]
    have h1 : (28+13*c.1+(k+1) - 28) / 13=c.1:=by
      have : 28+13*c.1+(k+1) - 28=(k+1)+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk,zero_add]
    have h2 : (28+13*c.1+k - 28) / 13=c.1:=by
      have : 28+13*c.1+k - 28=k+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    exact ⟨by omega,by omega,h1.trans h2.symm,by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13),cap' (cNode c k) sink=sinkCapGen capC c k:=fun c k=>by
    dsimp only [cap',cNode,sink]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    have hk_eq : (⟨(28+13*c.1+k.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩ : Fin 13)=k:=Fin.ext hmod
    simp only [hc_eq,hk_eq]
  have hvNode_inj : Function.Injective vNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [vNode] at this;omega)
  have hgNode_inj : Function.Injective gNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [gNode] at this;omega)
  have hcNode_inj : ∀ c1 k1 c2 k2,cNode c1 k1=cNode c2 k2→ c1=c2∧k1=k2:=fun c1 k1 c2 k2 h=>by
    have hv:=congrArg Fin.val h;dsimp only [cNode] at hv
    have h1 : 13*c1.1+k1.1=13*c2.1+k2.1:=by omega
    have hc : c1.1=c2.1:=by
      have:=congrArg (· / 13) h1
      rw [show 13*c1.1+k1.1=k1.1+13*c1.1 by omega,
          show 13*c2.1+k2.1=k2.1+13*c2.1 by omega,
          Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k1.2,Nat.div_eq_of_lt k2.2] at this;omega
    exact ⟨Fin.ext hc,Fin.ext (by omega)⟩
  have hne_ss : src≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [src,sink] at this;omega
  rcases ford_fulkerson_flow_or_cut cap' src sink hne_ss T with ⟨f,hf_cap,hf_cons,hf_val⟩ | ⟨S,hsrcS,hsinkS,hcut_lt⟩
  ·
    have hsum_src : ∑ y : Fin N,cap' src y=T:=by
      let Vset : Finset (Fin N):=Finset.univ.image vNode
      rw [← sum_subset (subset_univ Vset) (fun y _ hy=>hcap_src_other y fun v hv=>hy (mem_image.mpr ⟨v,mem_univ v,hv.symm⟩))]
      rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
      exact sum_congr rfl fun v _=>hcap_src_v v
    have hsrc_f : ∀ v : Fin 13,f src (vNode v)=need v:=fun v=>by
      have h1 : ∑ y : Fin N,f src y≤ T:=(sum_le_sum fun y _=>hf_cap src y).trans hsum_src.le
      have h2 : (T : ℤ)≤ ∑ y : Fin N,(f src y : ℤ):=by
        have h3 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
        dsimp only [netFlow] at hf_val;omega
      have hsum_eq : ∑ y : Fin N,f src y=∑ y : Fin N,cap' src y:=by
        have h2' : T≤ ∑ y : Fin N,f src y:=by exact_mod_cast h2
        omega
      by_contra hne
      have hlt : f src (vNode v) < cap' src (vNode v):=by
        have:=hf_cap src (vNode v);rw [hcap_src_v v] at this ⊢;omega
      have hstrict : ∑ y : Fin N,f src y < ∑ y : Fin N,cap' src y :=
        sum_lt_sum (fun y _=>hf_cap src y) ⟨vNode v,mem_univ _,hlt⟩
      omega
    have hvin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠src→ f x (vNode v)=0:=fun v x hxs=>by
      have hc0 : cap' x (vNode v)=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · exfalso;exact hxs (Fin.ext h1.1)
        all_goals omega
      have:=hf_cap x (vNode v);omega
    have hgin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠vNode v→ f x (gNode v)=0:=fun v x hxv=>by
      have hc0 : cap' x (gNode v)=0:=by
        dsimp only [cap',gNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hxv (Fin.ext (by dsimp only [vNode];omega))
        all_goals omega
      have:=hf_cap x (gNode v);omega
    have hvout_zero : ∀ v : Fin 13,∀ y : Fin N,y≠gNode v→ y.1 < 28→ f (vNode v) y=0:=fun v y hyg hy=>by
      have hc0 : cap' (vNode v) y=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hyg (Fin.ext (by dsimp only [gNode];omega))
        all_goals omega
      have:=hf_cap (vNode v) y;omega
    have hgout_zero : ∀ v : Fin 13,∀ y : Fin N,y.1 < 28→ f (gNode v) y=0:=fun v y hy=>by
      have hc0 : cap' (gNode v) y=0:=by dsimp only [cap',gNode];split_ifs <;> omega
      have:=hf_cap (gNode v) y;omega
    let SchV (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (vNode v) (cNode c k)=1
    let SchG (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (gNode v) (cNode c k)=1
    let Sch (v : Fin 13) : Finset (Fin m):=SchV v∪SchG v
    have hf_vc_le1 : ∀ v c k,f (vNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this <;> omega
    have hf_gc_le1 : ∀ v c k,f (gNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k,f (vNode v) (cNode c k)=1 →
        c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hf_gc_uniq : ∀ v c k,f (gNode v) (cNode c k)=1 →
        c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hdisj_VG : ∀ v,Disjoint (SchV v) (SchG v):=fun v=>disjoint_left.mpr fun c h1 h2=>by
      obtain ⟨k1,hk1⟩:=(mem_filter.mp h1).2
      obtain ⟨k2,hk2⟩:=(mem_filter.mp h2).2
      exact (hf_vc_uniq v c k1 hk1).1 (hf_gc_uniq v c k2 hk2).1
    have hSch_disj : ∀ v,Disjoint (Sch v) (forb v):=fun v=>disjoint_left.mpr fun c hc=>by
      rcases mem_union.mp hc with h1 | h2
      · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact (hf_vc_uniq v c k hk).2.1
      · obtain ⟨k,hk⟩:=(mem_filter.mp h2).2;exact (hf_gc_uniq v c k hk).2.1
    have hSch_inter_pair : ∀ v,Sch v∩pairG v=SchG v:=fun v=>by
      ext c;simp only [Sch,mem_inter,mem_union]
      constructor
      · rintro ⟨h1 | h2,hp⟩
        · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact absurd hp (hf_vc_uniq v c k hk).1
        · exact h2
      · intro h2;obtain ⟨k,hk⟩:=(mem_filter.mp h2).2
        exact ⟨Or.inr h2,(hf_gc_uniq v c k hk).1⟩
    let Cset : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m=>Finset.univ.image (cNode c)
    have hCset_mem : ∀ y : Fin N,28≤ y.1→ y∈Cset:=fun y hy =>
      mem_biUnion.mpr ⟨⟨(y.1 - 28) / 13,by
          have:=y.2;dsimp only [N] at this;exact Nat.div_lt_of_lt_mul (by omega)⟩,
        mem_univ _,mem_image.mpr ⟨⟨(y.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩,mem_univ _,
        Fin.ext (by dsimp only [cNode];have:=Nat.div_add_mod (y.1 - 28) 13;omega)⟩⟩
    have hCset_disj : ∀ c1 c2 : Fin m,c1≠c2 →
        Disjoint (Finset.univ.image (cNode c1)) (Finset.univ.image (cNode c2)):=fun c1 c2 hne =>
      disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm
    have hG_eq_fvg : ∀ v : Fin 13,(SchG v).card=f (vNode v) (gNode v):=fun v=>by
      have hg_ne1 : gNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,src] at this;omega
      have hg_ne2 : gNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,sink] at this;omega
      have hcons:=hf_cons (gNode v) hg_ne1 hg_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (gNode v)=f (vNode v) (gNode v):=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (gNode v)) (mem_univ (vNode v))]
        have h0 : ∑ y∈Finset.univ.erase (vNode v),f y (gNode v)=0 :=
          sum_eq_zero fun y hy=>hgin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hout : ∑ y : Fin N,f (gNode v) y=(SchG v).card:=by
        rw [← sum_subset (subset_univ Cset) (fun y _ hy=>hgout_zero v y (by
          by_contra hge;push Not at hge;exact hy (hCset_mem y hge)))]
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (gNode v) y =
            if c∈SchG v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchG v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (gNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (gNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_gc_le1 v c k;by_contra hnz
                have h1 : f (gNode v) (cNode c k)=1:=by omega
                have:=(hf_gc_uniq v c k h1).2.2.2;have:=(hf_gc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_gc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (gNode v) y=∑ y : Fin N,f y (gNode v):=by
        have h1 : ((∑ y : Fin N,f (gNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (gNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      omega
    have hSch_pair : ∀ v : Fin 13,(Sch v∩pairG v).card≤ 1:=fun v=>by
      rw [hSch_inter_pair v,hG_eq_fvg v]
      have:=hf_cap (vNode v) (gNode v);rw [hcap_vg v] at this;exact this
    have hSch_card : ∀ v : Fin 13,(Sch v).card=need v:=fun v=>by
      have hv_ne1 : vNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,src] at this;omega
      have hv_ne2 : vNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,sink] at this;omega
      have hcons:=hf_cons (vNode v) hv_ne1 hv_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (vNode v)=need v:=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (vNode v)) (mem_univ src),hsrc_f v]
        have h0 : ∑ y∈Finset.univ.erase src,f y (vNode v)=0 :=
          sum_eq_zero fun y hy=>hvin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hg_not_C : gNode v∉Cset:=fun h=>by
        obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
        have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
      have hout : ∑ y : Fin N,f (vNode v) y=(SchV v).card+f (vNode v) (gNode v):=by
        let Uv : Finset (Fin N):=insert (gNode v) Cset
        rw [← sum_subset (subset_univ Uv) (fun y _ hy=>hvout_zero v y
          (fun h=>hy (h ▸ mem_insert_self _ _))
          (by by_contra hge;push Not at hge;exact hy (mem_insert_of_mem (hCset_mem y hge))))]
        rw [sum_insert hg_not_C,add_comm]
        congr 1
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (vNode v) y =
            if c∈SchV v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchV v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (vNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (vNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_vc_le1 v c k;by_contra hnz
                have h1 : f (vNode v) (cNode c k)=1:=by omega
                have:=(hf_vc_uniq v c k h1).2.2.2;have:=(hf_vc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_vc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (vNode v) y=∑ y : Fin N,f y (vNode v):=by
        have h1 : ((∑ y : Fin N,f (vNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (vNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      rw [card_union_of_disjoint (hdisj_VG v),hG_eq_fvg v];omega
    have hstair : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b).card ≤
          capC c b:=by
      intro c b hb
      · let B : Finset (Fin N):=(Finset.univ.filter fun k : Fin 13=>k.1 < b).image (cNode c)
        have hB_cons : ∑ x∈B,netFlow f x=0:=sum_eq_zero fun x hx=>by
          obtain ⟨k,_,rfl⟩:=mem_image.mp hx
          exact hf_cons (cNode c k)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,src] at this;omega)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,sink] at this;omega)
        have hB_bal : ∑ x∈B,∑ y∈Finset.univ \ B,f x y=∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          have h1 : (0 : ℤ)=(∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
              (∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
            rw [← hB_cons]
            have hsp : ∑ x∈B,netFlow f x =
                (∑ x∈B,∑ y∈B,(f x y : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
                (∑ x∈B,∑ y∈B,(f y x : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
              dsimp only [netFlow];rw [sum_sub_distrib];congr 1
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
            have hsw : ∑ x∈B,∑ y∈B,(f y x : ℤ)=∑ x∈B,∑ y∈B,(f x y : ℤ):=Finset.sum_comm
            rw [hsp,hsw];ring
          have h2 : ((∑ x∈B,∑ y∈Finset.univ \ B,f x y : ℕ) : ℤ) =
              ((∑ x∈B,∑ y∈Finset.univ \ B,f y x : ℕ) : ℤ):=by push_cast;omega
          exact_mod_cast h2
        have hBout_le : ∑ x∈B,∑ y∈Finset.univ \ B,f x y≤ capC c b:=by
          have hper_x : ∀ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),
              ∑ y∈Finset.univ \ B,f (cNode c k) y≤ sinkCapGen capC c k:=fun k hk=>by
            have hkb : k.1 < b:=(mem_filter.mp hk).2
            have hsink_in : sink∈Finset.univ \ B:=mem_sdiff.mpr ⟨mem_univ _,fun hs=>by
              obtain ⟨k',_,heq⟩:=mem_image.mp hs
              have:=congrArg Fin.val heq;dsimp only [cNode,sink] at this;omega⟩
            rw [← add_sum_erase _ _ hsink_in]
            have h0 : ∑ y∈(Finset.univ \ B).erase sink,f (cNode c k) y=0 :=
              sum_eq_zero fun y hy=>by
                have hy_ns : y≠sink:=(mem_erase.mp hy).1
                have hy_nB : y∉B:=(mem_sdiff.mp (mem_erase.mp hy).2).2
                have hc0 : cap' (cNode c k) y=0:=by
                  dsimp only [cap',cNode]
                  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
                      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
                      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
                    have hy28 : 28≤ y.1:=h3.2.1
                    have hydiv : (y.1 - 28) / 13=c.1:=h3.2.2.1.symm.trans hdiv
                    have hysucc : 28+13*c.1+k.1=y.1+1:=h3.2.2.2
                    have hymod:=Nat.div_add_mod (y.1 - 28) 13
                    have hk_pos : 0 < k.1:=by omega
                    exact hy_nB (mem_image.mpr ⟨⟨k.1 - 1,by omega⟩,
                      mem_filter.mpr ⟨mem_univ _,by show k.1 - 1 < b;omega⟩,
                      Fin.ext (by dsimp only [cNode];omega)⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have:=hf_cap (cNode c k) y;omega
            rw [h0,add_zero]
            have:=hf_cap (cNode c k) sink;rw [hcap_csink] at this;exact this
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          calc ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),∑ y∈Finset.univ \ B,f (cNode c k) y
              ≤ ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCapGen capC c k:=sum_le_sum hper_x
            _=capC c b:=sum_sinkCapGen_eq capC hcap0 hcap_mono c b hb
        let Good:=(Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>min 13 (sc v c)≤ b
        let GoodV:=Good.filter fun v=>c∈SchV v
        let GoodG:=Good.filter fun v=>c∈SchG v
        have hdisj_gvg : Disjoint GoodV GoodG:=disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hdisj_VG v) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hunion_gvg : GoodV∪GoodG=Good:=by
          ext v;simp only [GoodV,GoodG,mem_union,mem_filter]
          constructor
          · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
          · intro h
            rcases mem_union.mp (mem_filter.mp (mem_filter.mp h).1).2 with h1 | h2
            · exact Or.inl ⟨h,h1⟩
            · exact Or.inr ⟨h,h2⟩
        have hBin_ge : Good.card≤ ∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          rw [Finset.sum_comm,← hunion_gvg,card_union_of_disjoint hdisj_gvg]
          have hsubV : GoodV.image vNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega⟩
          have hsubG : GoodG.image gNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega⟩
          have hdisj_img : Disjoint (GoodV.image vNode) (GoodG.image gNode) :=
            disjoint_left.mpr fun y h1 h2=>by
              obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
              have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
          have h1 : (∑ y∈GoodV.image vNode,∑ x∈B,f y x)+(∑ y∈GoodG.image gNode,∑ x∈B,f y x) ≤
              ∑ y∈Finset.univ \ B,∑ x∈B,f y x:=by
            rw [← sum_union hdisj_img]
            exact sum_le_sum_of_subset (union_subset hsubV hsubG)
          have h2V : GoodV.card≤ ∑ y∈GoodV.image vNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
            calc GoodV.card=∑ _v∈GoodV,1:=by simp
              _≤ ∑ v∈GoodV,∑ x∈B,f (vNode v) x:=sum_le_sum fun v hv=>by
                have hscb : min 13 (sc v c)≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_vc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (vNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (vNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          have h2G : GoodG.card≤ ∑ y∈GoodG.image gNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hgNode_inj h)]
            calc GoodG.card=∑ _v∈GoodG,1:=by simp
              _≤ ∑ v∈GoodG,∑ x∈B,f (gNode v) x:=sum_le_sum fun v hv=>by
                have hscb : min 13 (sc v c)≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_gc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (gNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (gNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          omega
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch,hSch_card,hSch_disj,hSch_pair,hstair⟩
  ·
    exfalso
    have hdown : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
        cNode c ⟨k+1,hk⟩∈S→ cNode c ⟨k,by omega⟩∈S:=fun c k hk hmem=>by
      by_contra hnot
      have hcross : T+1≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
        calc T+1=cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩):=(hcap_chain c k hk).symm
          _≤ ∑ v∈Finset.univ \ S,cap' (cNode c ⟨k+1,hk⟩) v :=
              single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hnot⟩)
          _≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v :=
              single_le_sum (f:=fun u=>∑ v∈Finset.univ \ S,cap' u v) (fun _ _=>Nat.zero_le _) hmem
      omega
    have hprefix : ∀ (c : Fin m) (k1 k2 : Fin 13),k1.1≤ k2.1→ cNode c k2∈S→ cNode c k1∈S:=by
      intro c k1 k2 hle h2
      obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hle
      induction d generalizing k1 k2 with
      | zero=>have : k1=k2:=Fin.ext (by omega);subst this;exact h2
      | succ d ih =>
        have hk' : k1.1+d+1 < 13:=by omega
        have hstep : cNode c ⟨k1.1+d,by omega⟩∈S :=
          hdown c (k1.1+d) hk' (by convert h2 using 2;apply Fin.ext;simp;omega)
        exact ih k1 ⟨k1.1+d,by omega⟩ (by simp) hstep (by simp)
    let b (c : Fin m) : ℕ:=(Finset.univ.filter fun k : Fin 13=>cNode c k∈S).card
    have hb_le13 : ∀ c,b c≤ 13:=fun c=>(card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb_iff : ∀ (c : Fin m) (k : Fin 13),cNode c k∈S↔ k.1 < b c:=fun c k=>by
      constructor
      · intro hmem
        have hsub : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1) ⊆
            Finset.univ.filter fun j : Fin 13=>cNode c j∈S:=fun j hj =>
          mem_filter.mpr ⟨mem_univ _,hprefix c j k (mem_filter.mp hj).2 hmem⟩
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).card=k.1+1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).image Fin.val=Finset.range (k.1+1):=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,by simp;omega,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b];omega
      · intro hlt
        by_contra hnot
        have hsub : (Finset.univ.filter fun j : Fin 13=>cNode c j∈S) ⊆
            Finset.univ.filter fun j : Fin 13=>j.1 < k.1:=fun j hj=>by
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          by_contra hge
          exact hnot (hprefix c k j (by omega) (mem_filter.mp hj).2)
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).card=k.1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).image Fin.val=Finset.range k.1:=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b] at hlt;omega
    let X : Finset (Fin 13):=Finset.univ.filter fun v : Fin 13=>vNode v∈S
    let XG : Finset (Fin 13):=X.filter fun v : Fin 13=>gNode v∈S
    let S_src : Finset (Fin N):={src}
    let S_v : Finset (Fin N):=X.image vNode
    let S_g : Finset (Fin N):=XG.image gNode
    let S_c : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m =>
      (Finset.univ.filter fun k : Fin 13=>cNode c k∈S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,vNode] at this;omega
    have hdisj_sg : Disjoint S_src S_g:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,gNode] at this;omega
    have hdisj_sc : Disjoint S_src S_c:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [src,cNode] at this;omega
    have hdisj_vg : Disjoint S_v S_g:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
      have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
    have hdisj_vc : Disjoint S_v S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega
    have hdisj_gc : Disjoint S_g S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
    have hsubS : S_src∪S_v∪S_g∪S_c⊆S :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (biUnion_subset.mpr fun c _ x hx=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u∈S_src,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_v,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_g,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_c,∑ v∈Finset.univ \ S,cap' u v)≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
      rw [← sum_union hdisj_sv,← sum_union (disjoint_union_left.mpr ⟨hdisj_sg,hdisj_vg⟩),
          ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sc,hdisj_vc⟩,hdisj_gc⟩)]
      exact sum_le_sum_of_subset hsubS
    have hT1 : ∑ v∈Finset.univ \ X,need v≤ ∑ u∈S_src,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_singleton]
      have hsub : (Finset.univ \ X).image vNode⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _,fun hs=>(mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
      calc ∑ v∈Finset.univ \ X,need v
          = ∑ y∈(Finset.univ \ X).image vNode,cap' src y:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)];exact sum_congr rfl fun v _=>(hcap_src_v v).symm
        _≤ ∑ y∈Finset.univ \ S,cap' src y:=sum_le_sum_of_subset hsub
    have hT2 : ∑ v∈X,
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card) ≤
        (∑ u∈S_v,∑ y∈Finset.univ \ S,cap' u y)+(∑ u∈S_g,∑ y∈Finset.univ \ S,cap' u y):=by
      rw [sum_image (fun a _ b _ h=>hvNode_inj h),sum_image (fun a _ b _ h=>hgNode_inj h)]
      have hXg_rewrite : ∑ v∈XG,∑ y∈Finset.univ \ S,cap' (gNode v) y =
          ∑ v∈X,if gNode v∈S then ∑ y∈Finset.univ \ S,cap' (gNode v) y else 0:=by
        dsimp only [XG];rw [sum_filter]
      rw [hXg_rewrite,← sum_add_distrib]
      refine sum_le_sum fun v _=>?_
      let Cv0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let Cv1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1≤ sc v c then cNode c ⟨min 13 (sc v c) - 1,by omega⟩ else src
      have hfk_inj0 : Set.InjOn f_k (Cv0 : Set (Fin m)):=fun c1 h1 c2 h2 heq=>by
        have h1' : 1≤ sc v c1:=by have:=(mem_filter.mp (mem_coe.mp h1)).2.2.2;omega
        have h2' : 1≤ sc v c2:=by have:=(mem_filter.mp (mem_coe.mp h2)).2.2.2;omega
        dsimp only [f_k] at heq;rw [dif_pos h1',dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub0 : Cv0.image f_k⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
        have hlt:=(mem_filter.mp hc).2.2.2
        have h1 : 1≤ sc v c:=by omega
        dsimp only [f_k];rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
        have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
        simp at this;omega
      have hV0_le : Cv0.card≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
        rw [← card_image_of_injOn hfk_inj0]
        calc (Cv0.image f_k).card=∑ _y∈Cv0.image f_k,1:=by simp
          _≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=sum_le_sum fun y hy=>by
              obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
              have ⟨hnp,hnf,hlt⟩:=(mem_filter.mp hc).2
              have h1 : 1≤ sc v c:=by omega
              dsimp only [f_k];rw [dif_pos h1,hcap_vc,if_pos ⟨hnp,hnf,h1,by simp;omega⟩]
      by_cases hgS : gNode v∈S
      · rw [if_pos hgS]
        have hv_part : Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y :=
          hV0_le.trans (sum_le_sum_of_subset hfk_sub0)
        have hg_part : min 1 Cv1.card≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
          by_cases hne1 : Cv1.Nonempty
          · obtain ⟨c,hc⟩:=hne1
            have ⟨hp,hnf,hlt⟩:=(mem_filter.mp hc).2
            have h1 : 1≤ sc v c:=by omega
            have hmem_sdiff : f_k c∈Finset.univ \ S:=by
              dsimp only [f_k];rw [dif_pos h1]
              refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
              have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
              simp at this;omega
            have hcap1 : cap' (gNode v) (f_k c)=1:=by
              dsimp only [f_k];rw [dif_pos h1,hcap_gc,if_pos ⟨hp,hnf,h1,by simp;omega⟩]
            have hle : 1≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
              rw [← hcap1];exact single_le_sum (fun _ _=>Nat.zero_le _) hmem_sdiff
            omega
          · rw [not_nonempty_iff_eq_empty.mp hne1];simp
        dsimp only [Cv0,Cv1] at hv_part hg_part;omega
      · rw [if_neg hgS,add_zero]
        have hg_not_img : gNode v∉Cv0.image f_k:=fun h=>by
          obtain ⟨c,hc,heq⟩:=mem_image.mp h
          have h1 : 1≤ sc v c:=by have:=(mem_filter.mp hc).2.2.2;omega
          dsimp only [f_k] at heq;rw [dif_pos h1] at heq
          have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
        have hsub_ins : insert (gNode v) (Cv0.image f_k)⊆Finset.univ \ S :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _,hgS⟩) hfk_sub0
        have hsum_ins : 1+Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=by
          calc 1+Cv0.card
              ≤ cap' (vNode v) (gNode v)+∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
                rw [hcap_vg v];omega
            _=∑ y∈insert (gNode v) (Cv0.image f_k),cap' (vNode v) y:=(sum_insert hg_not_img).symm
            _≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=sum_le_sum_of_subset hsub_ins
        dsimp only [Cv0] at hsum_ins;omega
    have hT3 : ∑ c : Fin m,capC c (b c)≤ ∑ u∈S_c,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_biUnion (fun c1 _ c2 _ hne=>disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _=>?_
      rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
      have hfilt_eq : (Finset.univ.filter fun k : Fin 13=>cNode c k∈S) =
          (Finset.univ.filter fun k : Fin 13=>k.1 < b c):=by
        ext k;simp only [mem_filter,mem_univ,true_and];exact hb_iff c k
      rw [hfilt_eq,← sum_sinkCapGen_eq capC hcap0 hcap_mono c (b c) (hb_le13 c)]
      refine sum_le_sum fun k _=>?_
      calc sinkCapGen capC c k=cap' (cNode c k) sink:=(hcap_csink c k).symm
        _≤ ∑ y∈Finset.univ \ S,cap' (cNode c k) y :=
            single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hsinkS⟩)
    have hT_split : ∑ v∈Finset.univ \ X,need v+∑ v∈X,need v=T:=by
      dsimp only [T];rw [← sum_union disjoint_sdiff.symm,union_comm,union_sdiff_of_subset (subset_univ X)]
    have hcut_b:=hcut b hb_le13
    have hX_le : ∑ v∈X,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
        ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v∈X,need v ≤
        ∑ v∈X,(need v -
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) +
        ∑ v∈X,
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card):=by
      rw [← sum_add_distrib];exact sum_le_sum fun v _=>by omega
    omega
private def envCapAux (f : ℕ→ ℕ) : ℕ→ ℕ
  | 0=>f 13
  | d+1=>min (f (13 - (d+1))) (envCapAux f d)
private def envCap (f : ℕ→ ℕ) (b : ℕ) : ℕ:=envCapAux f (13 - b)
private lemma envCap_le (f : ℕ→ ℕ) (b : ℕ) (hb : b≤ 13) : envCap f b≤ f b:=by
  unfold envCap
  cases h : 13 - b with
  | zero =>
    have hb13 : b=13:=by omega
    subst hb13;simp [envCapAux]
  | succ d =>
    have hEq : 13 - (d+1)=b:=by omega
    simp only [envCapAux,hEq]
    exact Nat.min_le_left _ _
private lemma envCap_mono (f : ℕ→ ℕ) (b : ℕ) (hb : b < 13) : envCap f b≤ envCap f (b+1):=by
  unfold envCap
  have hEq : 13 - b=(13 - (b+1))+1:=by omega
  rw [hEq]
  exact Nat.min_le_right _ _
private lemma envCap_exists (f : ℕ→ ℕ) :
    ∀ d : ℕ,d≤ 13→ ∃ b',13 - d≤ b'∧b'≤ 13∧envCapAux f d=f b'
  | 0,_=>⟨13,by omega,le_rfl,rfl⟩
  | d+1,hd=>by
    obtain ⟨b',hb1,hb2,hbe⟩:=envCap_exists f d (by omega)
    dsimp only [envCapAux]
    by_cases hle : f (13 - (d+1))≤ envCapAux f d
    · exact ⟨13 - (d+1),le_rfl,by omega,Nat.min_eq_left hle⟩
    · exact ⟨b',by omega,hb2,(Nat.min_eq_right (Nat.le_of_not_le hle)).trans hbe⟩
private lemma eSSPF {m : ℕ} (need : Fin 13→ ℕ)
    (forb pairG forced : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (hF_disj_forb : ∀ v,Disjoint (forced v) (forb v))
    (hF_disj_pg : ∀ v,Disjoint (forced v) (pairG v))
    (hF_card : ∀ v,(forced v).card≤ need v)
    (hF_sc_pos : ∀ v c,c∈forced v→ 1≤ sc v c)
    (D : ℕ) (hD : 0 < D) (X : Fin 13→ Fin m→ ℕ)
    (hX_le : ∀ v c,X v c≤ D)
    (hX_forb : ∀ v c,c∈forb v→ X v c=0)
    (hX_forced : ∀ v c,c∈forced v→ X v c=D)
    (hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D)
    (hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c)
    (hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c≤ D*cumCap evenFree c b) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,forced v⊆Sch v)∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  let need' (v : Fin 13) : ℕ:=need v - (forced v).card
  let forb' (v : Fin 13) : Finset (Fin m):=forb v∪forced v
  let X' (v : Fin 13) (c : Fin m) : ℕ:=if c∈forced v then 0 else X v c
  let Fcnt (c : Fin m) (b : ℕ) : ℕ :=
    (Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b).card
  let capC (c : Fin m) (b : ℕ) : ℕ:=envCap (fun b'=>cumCap evenFree c b' - Fcnt c b') b
  have hFcnt_le : ∀ c b,b≤ 13→ Fcnt c b≤ cumCap evenFree c b:=fun c b hb=>by
    suffices hmul : D*Fcnt c b≤ D*cumCap evenFree c b from Nat.le_of_mul_le_mul_left hmul hD
    let FS:=Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b
    have hsub : FS⊆Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b):=fun v hv =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
    calc D*Fcnt c b=∑ _v∈FS,D:=by dsimp only [Fcnt,FS];rw [sum_const,smul_eq_mul,mul_comm]
      _=∑ v∈FS,X v c:=sum_congr rfl fun v hv=>(hX_forced v c (mem_filter.mp hv).2.1).symm
      _≤ ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c:=sum_le_sum_of_subset hsub
      _≤ D*cumCap evenFree c b:=hX_cap c b hb
  have hcap0 : ∀ c,capC c 0=0:=fun c=>by
    have hle:=envCap_le (fun b'=>cumCap evenFree c b' - Fcnt c b') 0 (by omega)
    have hc0 : cumCap evenFree c 0=0:=by dsimp only [cumCap];split_ifs <;> omega
    dsimp only [capC];omega
  have hcap_mono : ∀ c k,k < 13→ capC c k≤ capC c (k+1):=fun c k hk =>
    envCap_mono (fun b'=>cumCap evenFree c b' - Fcnt c b') k hk
  have hX'_cap : ∀ c b,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X' v c≤ D*capC c b:=fun c b hb=>by
    obtain ⟨b',hb1,hb2,hbe⟩:=envCap_exists (fun b'=>cumCap evenFree c b' - Fcnt c b') (13 - b) (by omega)
    have hbb' : b≤ b':=by omega
    have hcapEq : capC c b=cumCap evenFree c b' - Fcnt c b':=hbe
    rw [hcapEq]
    let Sb:=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Sb':=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b'
    let FS':=Sb'.filter fun v : Fin 13=>c∈forced v
    have hsub_bb' : Sb⊆Sb':=fun v hv =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans hbb'⟩
    have hFS'_card : FS'.card=Fcnt c b':=by
      dsimp only [FS',Sb',Fcnt];congr 1;ext v;simp only [mem_filter,mem_univ,true_and];tauto
    have hsum_split : (∑ v∈Sb',X' v c)+D*Fcnt c b'=∑ v∈Sb',X v c:=by
      rw [← sum_filter_add_sum_filter_not Sb' (fun v=>c∈forced v) (fun v=>X v c)]
      have h1 : ∑ v∈Sb',X' v c=∑ v∈Sb'.filter (fun v=>¬ c∈forced v),X v c:=by
        rw [← sum_filter_add_sum_filter_not Sb' (fun v=>c∈forced v) (fun v=>X' v c)]
        have hz : ∑ v∈Sb'.filter (fun v=>c∈forced v),X' v c=0 :=
          sum_eq_zero fun v hv=>by dsimp only [X'];rw [if_pos (mem_filter.mp hv).2]
        rw [hz,zero_add]
        exact sum_congr rfl fun v hv=>by dsimp only [X'];rw [if_neg (mem_filter.mp hv).2]
      have h2 : ∑ v∈Sb'.filter (fun v=>c∈forced v),X v c=D*Fcnt c b':=by
        rw [← hFS'_card]
        calc ∑ v∈FS',X v c=∑ _v∈FS',D:=sum_congr rfl fun v hv=>hX_forced v c (mem_filter.mp hv).2
          _=D*FS'.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      rw [h1,h2,add_comm]
    have hle1 : ∑ v∈Sb,X' v c≤ ∑ v∈Sb',X' v c:=sum_le_sum_of_subset hsub_bb'
    have hle2:=hX_cap c b' hb2
    have hle3:=hFcnt_le c b' hb2
    rw [Nat.mul_sub_left_distrib]
    dsimp only [Sb,Sb'] at hsum_split hle1
    omega
  have hX'_dem : ∀ v,D*need' v≤ ∑ c : Fin m,X' v c:=fun v=>by
    have hsp : (∑ c : Fin m,X' v c)+D*(forced v).card=∑ c : Fin m,X v c:=by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>c∈forced v) (fun c=>X v c)]
      have h1 : ∑ c : Fin m,X' v c=∑ c∈Finset.univ.filter (fun c : Fin m=>¬ c∈forced v),X v c:=by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>c∈forced v) (fun c=>X' v c)]
        have hz : ∑ c∈Finset.univ.filter (fun c : Fin m=>c∈forced v),X' v c=0 :=
          sum_eq_zero fun c hc=>by dsimp only [X'];rw [if_pos (mem_filter.mp hc).2]
        rw [hz,zero_add]
        exact sum_congr rfl fun c hc=>by dsimp only [X'];rw [if_neg (mem_filter.mp hc).2]
      have h2 : ∑ c∈Finset.univ.filter (fun c : Fin m=>c∈forced v),X v c=D*(forced v).card:=by
        have hfeq : Finset.univ.filter (fun c : Fin m=>c∈forced v)=forced v:=by ext c;simp
        rw [hfeq]
        calc ∑ c∈forced v,X v c=∑ _c∈forced v,D:=sum_congr rfl fun c hc=>hX_forced v c hc
          _=D*(forced v).card:=by rw [sum_const,smul_eq_mul,mul_comm]
      rw [h1,h2,add_comm]
    have hdm:=hX_dem v
    have hfc:=hF_card v
    dsimp only [need'];rw [Nat.mul_sub_left_distrib];omega
  have hX'_forb : ∀ v c,c∈forb' v→ X' v c=0:=fun v c hc=>by
    dsimp only [X']
    rcases mem_union.mp hc with h1 | h2
    · split_ifs;rfl;exact hX_forb v c h1
    · rw [if_pos h2]
  have hX'_le : ∀ v c,X' v c≤ D:=fun v c=>by
    dsimp only [X'];split_ifs;exact Nat.zero_le _;exact hX_le v c
  have hX'_pair : ∀ v,∑ c∈pairG v,X' v c≤ D:=fun v =>
    (sum_le_sum fun c _=>by dsimp only [X'];split_ifs;exact Nat.zero_le _;exact le_rfl).trans (hX_pair v)
  obtain ⟨Sch',hSch'_card,hSch'_disj,hSch'_pg,hSch'_cap⟩ :=
    eSSPG need' forb' pairG sc capC hcap0 hcap_mono fun b hb=>by
      suffices hmul : D*∑ v : Fin 13,(need' v -
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card)) ≤
          D*∑ c : Fin m,capC c (b c) from Nat.le_of_mul_le_mul_left hmul hD
      rw [mul_sum,mul_sum]
      have hper_v : ∀ v : Fin 13,
          D*(need' v -
            ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
             min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card)) ≤
          ∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=fun v=>by
        let G0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)
        let G1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)
        have hdisj : Disjoint G0 G1:=disjoint_left.mpr fun c h0 h1=>(mem_filter.mp h0).2.1 (mem_filter.mp h1).2.1
        have hsplit : ∑ c : Fin m,X' v c ≤
            (∑ c∈G0,X' v c)+(∑ c∈G1,X' v c)+∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=by
          rw [← sum_union hdisj,← sum_filter,
              ← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>min 13 (sc v c)≤ b c) (fun c=>X' v c),
              add_comm]
          refine Nat.add_le_add_right ?_ _
          calc ∑ c∈Finset.univ.filter (fun c : Fin m=>¬ min 13 (sc v c)≤ b c),X' v c
              = ∑ c∈G0∪G1,X' v c:=by
                symm;refine sum_subset ?_ ?_
                · intro c hc
                  rcases mem_union.mp hc with h0 | h1
                  · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h0).2.2.2⟩
                  · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h1).2.2.2⟩
                · intro c hc hng
                  have hlt : b c < min 13 (sc v c):=Nat.lt_of_not_ge (mem_filter.mp hc).2
                  by_contra hne
                  have hcf : c∉forb' v:=fun h=>hne (hX'_forb v c h)
                  by_cases hp : c∈pairG v
                  · exact hng (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
                  · exact hng (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
            _≤ ∑ c∈G0∪G1,X' v c:=le_rfl
        have hG0_le : ∑ c∈G0,X' v c≤ D*G0.card:=by
          calc ∑ c∈G0,X' v c≤ ∑ _c∈G0,D:=sum_le_sum fun c _=>hX'_le v c
            _=D*G0.card:=by rw [sum_const,smul_eq_mul,mul_comm]
        have hG1_le : ∑ c∈G1,X' v c≤ D*min 1 G1.card:=by
          by_cases hne : G1.Nonempty
          · have hpos : 1≤ G1.card:=card_pos.mpr hne
            rw [min_eq_left hpos,mul_one]
            exact (sum_le_sum_of_subset fun c hc=>(mem_filter.mp hc).2.1).trans (hX'_pair v)
          · rw [not_nonempty_iff_eq_empty.mp hne];simp
        have hdem:=hX'_dem v
        rw [Nat.mul_sub_left_distrib,mul_add]
        dsimp only [G0,G1] at hG0_le hG1_le hsplit
        omega
      calc ∑ v : Fin 13,D*(need' v -
            ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card +
             min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb' v∧b c < min 13 (sc v c)).card))
          ≤ ∑ v : Fin 13,∑ c : Fin m,(if min 13 (sc v c)≤ b c then X' v c else 0):=sum_le_sum fun v _=>hper_v v
        _=∑ c : Fin m,∑ v : Fin 13,(if min 13 (sc v c)≤ b c then X' v c else 0):=Finset.sum_comm
        _≤ ∑ c : Fin m,D*capC c (b c):=sum_le_sum fun c _=>by
            rw [← sum_filter];exact hX'_cap c (b c) (hb c)
  let Sch (v : Fin 13) : Finset (Fin m):=Sch' v∪forced v
  have hdisj_SF : ∀ v,Disjoint (Sch' v) (forced v):=fun v =>
    (hSch'_disj v).mono_right subset_union_right
  refine ⟨Sch,?_,?_,?_,?_,?_⟩
  · intro v
    rw [card_union_of_disjoint (hdisj_SF v),hSch'_card v]
    have:=hF_card v;dsimp only [need'];omega
  · intro v
    exact disjoint_union_left.mpr ⟨(hSch'_disj v).mono_right subset_union_left,hF_disj_forb v⟩
  · intro v;exact subset_union_right
  · intro v
    have hEq : Sch v∩pairG v=Sch' v∩pairG v:=by
      dsimp only [Sch];rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hF_disj_pg v),union_empty]
    rw [hEq];exact hSch'_pg v
  · intro c b
    by_cases hb13 : 13≤ b
    · have hle13 : ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card≤ 13 :=
        (card_le_univ _).trans (by rw [Fintype.card_fin])
      dsimp only [cumCap];omega
    · have hb : b≤ 13:=by omega
      have hsub : (Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter (fun v=>sc v c≤ b) ⊆
          ((Finset.univ.filter fun v : Fin 13=>c∈Sch' v).filter fun v=>min 13 (sc v c)≤ b) ∪
          (Finset.univ.filter fun v : Fin 13=>c∈forced v∧min 13 (sc v c)≤ b):=by
        intro v hv
        obtain ⟨hvS,hscb⟩:=mem_filter.mp hv
        have hmle : min 13 (sc v c)≤ b:=(min_le_right _ _).trans hscb
        rcases mem_union.mp (mem_filter.mp hvS).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,hmle⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h2,hmle⟩)
      have h1:=(card_le_card hsub).trans (card_union_le _ _)
      have h2:=hSch'_cap c b hb
      have h3:=envCap_le (fun b'=>cumCap evenFree c b' - Fcnt c b') b hb
      have h4:=hFcnt_le c b hb
      dsimp only [capC,Fcnt] at h2 h3 h4
      omega
private lemma future_slack_pairgroup_forced {m : ℕ} (Sch allow pairG forced : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hFsub : forced⊆Sch) (hcard : Sch.card=nd)
    (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card ≤
      min (nd - 1 - (forced.filter fun j=>c.1 < j.1).card) (pairGPrevBound allow pairG c):=by
  have h1:=future_slack_pairgroup Sch allow pairG nd c hsub hcard hpg hc
  have h2 : (forced.filter fun j=>c.1 < j.1).card≤ (Sch.filter fun j=>c.1 < j.1).card :=
    card_le_card fun j hj=>mem_filter.mpr ⟨hFsub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  omega
private def checkFlowTableForced (m nTF D : ℕ) (ndv : ℕ→ ℕ)
    (allowB pairGB forcedB : ℕ→ ℕ→ Bool) (avfT prevT scT XT : ℕ→ ℕ→ ℕ) : Bool :=
  Nat.blt 0 D &&
  (List.range nTF).all fun i =>
    Nat.ble (D*ndv i) (sumNat m (fun c=>XT i c)) &&
    Nat.ble (sumNat m (fun c=>if pairGB i c then XT i c else 0)) D &&
    Nat.ble (sumNat m (fun c=>if forcedB i c then 1 else 0)) (ndv i) &&
    (List.range m).all fun c =>
      Nat.ble (XT i c) D &&
      (if forcedB i c then allowB i c&&!pairGB i c&&Nat.beq (XT i c) D else true) &&
      if allowB i c then
        Nat.blt 0 (scT i c) &&
        Nat.ble (scT i c+prevT i c) (avfT i c) &&
        Nat.beq (prevT i c)
          (min (ndv i - 1 - sumNat m (fun j=>if Nat.blt c j&&forcedB i j then 1 else 0))
            (pairGPrevNat (allowB i) (pairGB i) c))
      else
        Nat.beq (XT i c) 0&&Nat.beq (scT i c) 0&&!forcedB i c
set_option maxHeartbeats 800000 in
private theorem cDSF (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    {m : ℕ} (hm : m≤ 11)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin (m+1))
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin (m+1))
    (cAct : Fin m→ Fin (m+1))
    (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i : Fin m,cAct i≠c_last)
    (ws : Fin m→ ℕ)
    (hws : ∀ i : Fin m,(cS c3 (cAct i)).card=ws i)
    (hSl_lt : (cS c3 c_last).card < 13 - m)
    (vstar : Option (Fin 13))
    (Vact : B13)
    (nTF D : ℕ) (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < nTF)
    (ndv : ℕ→ ℕ)
    (allowB pairGB forcedB : ℕ→ ℕ→ Bool)
    (avfT prevT scT XT : ℕ→ ℕ→ ℕ)
    (hFlow : checkFlowTableForced m nTF D ndv allowB pairGB forcedB avfT prevT scT XT=true)
    (hnd_Vact : ∀ v∈Vact,
      (L.filter fun e=>e.card=2∧v∈e).card - ndv (ty v) ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true→ v∉cS c3 (cAct c))
    (havf : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true →
      avfT (ty v) c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (hcap : ∀ c : Fin m,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>allowB (ty v) c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          prevT (ty v) c.1≤ b),
        XT (ty v) c.1≤ D*b) :
    False:=by
  let Slast : B13:=cS c3 c_last
  let d2 (v : Fin 13) : ℕ:=(L.filter fun e=>e.card=2∧v∈e).card
  let avail (v : Fin 13) (c : Fin m) : ℕ :=
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card
  unfold checkFlowTableForced at hFlow
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow
  obtain ⟨hDpos,hFlow_i⟩:=hFlow
  let need (v : Fin 13) : ℕ:=if v∈Vact then ndv (ty v) else 0
  let allow (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧allowB (ty v) c.1=true
  let forb (v : Fin 13) : Finset (Fin m):=Finset.univ \ allow v
  let pairG (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧pairGB (ty v) c.1=true
  let forced (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧forcedB (ty v) c.1=true
  let sc (v : Fin 13) (c : Fin m) : ℕ :=
    if v∈Vact∧allowB (ty v) c.1=true then avail v c - prevT (ty v) c.1 else 0
  let X (v : Fin 13) (c : Fin m) : ℕ:=if v∈Vact then XT (ty v) c.1 else 0
  let evenFree (c : Fin m) : ℕ:=if (13 - ws c) % 2=0 then 13 - ws c - 1 else 0
  have hF_prop : ∀ v∈Vact,∀ c : Fin m,forcedB (ty v) c.1=true →
      allowB (ty v) c.1=true∧pairGB (ty v) c.1=false∧XT (ty v) c.1=D:=fun v hv c hf=>by
    have h1:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1.2
    rw [if_pos hf] at h1
    simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h1
    exact ⟨h1.1.1,h1.1.2,h1.2⟩
  have hF_disj_forb : ∀ v,Disjoint (forced v) (forb v):=fun v=>disjoint_left.mpr fun c hcF hcForb=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hcF).2
    exact (mem_sdiff.mp hcForb).2 (mem_filter.mpr ⟨mem_univ _,hv,(hF_prop v hv c hf).1⟩)
  have hF_disj_pg : ∀ v,Disjoint (forced v) (pairG v):=fun v=>disjoint_left.mpr fun c hcF hcP=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hcF).2
    have hpg:=(mem_filter.mp hcP).2.2
    have:=(hF_prop v hv c hf).2.1
    simp [this] at hpg
  have hF_card : ∀ v,(forced v).card≤ need v:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.2
      rw [sNEq] at h1
      have hEq : (forced v).card=∑ c : Fin m,if forcedB (ty v) c.1=true then 1 else 0:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one];congr 1;ext c;simp [forced,hv]
      dsimp only [need];rw [if_pos hv,hEq];exact h1
    · have hemp : forced v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,card_empty];exact Nat.zero_le _
  have hF_sc_pos : ∀ v c,c∈forced v→ 1≤ sc v c:=fun v c hc=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hc).2
    have hal:=(hF_prop v hv c hf).1
    have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
    rw [hal] at hc0
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
    have hav:=havf v hv c hal
    dsimp only [sc,avail];rw [if_pos ⟨hv,hal⟩];omega
  have hX_le : ∀ v c,X v c≤ D:=fun v c=>by
    dsimp only [X];split_ifs with hv
    · exact ((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1.1
    · omega
  have hX_forb : ∀ v c,c∈forb v→ X v c=0:=fun v c hc=>by
    dsimp only [X];split_ifs with hv
    · have hna : allowB (ty v) c.1=false:=by
        have hnot : c∉allow v:=(mem_sdiff.mp hc).2
        cases h : allowB (ty v) c.1
        · rfl
        · exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,hv,h⟩)
      have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
      rw [hna] at hc0
      simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
      exact hc0.1.1
    · rfl
  have hX_forced : ∀ v c,c∈forced v→ X v c=D:=fun v c hc=>by
    obtain ⟨hv,hf⟩:=(mem_filter.mp hc).2
    dsimp only [X];rw [if_pos hv];exact (hF_prop v hv c hf).2.2
  have hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1.2
      rw [sNEq] at h1
      have hEq : ∑ c∈pairG v,X v c=∑ c : Fin m,if pairGB (ty v) c.1=true then XT (ty v) c.1 else 0:=by
        symm;rw [← sum_filter];refine sum_congr ?_ fun c _=>by dsimp only [X];rw [if_pos hv]
        ext c;simp [pairG,hv]
      rw [hEq];exact h1
    · have hemp : pairG v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,sum_empty];omega
  have hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1.1
      rw [sNEq] at h1
      dsimp only [need,X];rw [if_pos hv];simpa [hv] using h1
    · dsimp only [need];rw [if_neg hv,mul_zero];exact Nat.zero_le _
  have hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c ≤
        D*cumCap evenFree c b:=fun c b hb13=>by
    let Fset:=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Fsub:=Vact.filter fun v : Fin 13=>allowB (ty v) c.1=true∧min 13 (avail v c - prevT (ty v) c.1)≤ b
    have hsum_eq : ∑ v∈Fset,X v c=∑ v∈Fsub,XT (ty v) c.1:=by
      have h1 : ∑ v∈Fset,X v c=∑ v∈Fset.filter (fun v=>v∈Vact∧allowB (ty v) c.1=true),X v c:=by
        symm;refine sum_subset (filter_subset _ _) fun v hvF hnot=>?_
        by_cases hv : v∈Vact
        · have hna : allowB (ty v) c.1=false:=by
            cases h : allowB (ty v) c.1;rfl;exact absurd (mem_filter.mpr ⟨hvF,hv,h⟩) hnot
          have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
          rw [hna] at hc0
          simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
          dsimp only [X];rw [if_pos hv];exact hc0.1.1
        · dsimp only [X];rw [if_neg hv]
      rw [h1]
      refine sum_congr ?_ fun v hv=>by dsimp only [X];rw [if_pos (mem_filter.mp hv).1]
      ext v;simp only [Fset,Fsub,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hsc,hv,hal⟩;refine ⟨hv,hal,?_⟩;dsimp only [sc] at hsc;rw [if_pos ⟨hv,hal⟩] at hsc;exact hsc
      · rintro ⟨hv,hal,hsc⟩;refine ⟨?_,hv,hal⟩;dsimp only [sc];rw [if_pos ⟨hv,hal⟩];exact hsc
    rw [hsum_eq]
    by_cases hb0 : b=0
    · subst hb0
      have hemp : Fsub=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
        obtain ⟨hvA,hal,hle0⟩:=mem_filter.mp hv
        have hc0:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
        rw [hal] at hc0
        simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
        have hav:=havf v hvA c hal
        dsimp only [avail] at hle0;omega
      rw [hemp,sum_empty];exact Nat.zero_le _
    · have hb_ge1 : 1≤ b:=Nat.pos_of_ne_zero hb0
      have hcard_Fsub : Fsub.card≤ 13 - ws c:=by
        have hsub : Fsub⊆Finset.univ \ cS c3 (cAct c):=fun v hv=>by
          obtain ⟨hvA,hal,_⟩:=mem_filter.mp hv
          exact mem_sdiff.mpr ⟨mem_univ _,hallow_disj v hvA c hal⟩
        calc Fsub.card≤ (Finset.univ \ cS c3 (cAct c)).card:=card_le_card hsub
          _=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have htriv : ∑ v∈Fsub,XT (ty v) c.1≤ D*(13 - ws c):=by
        calc ∑ v∈Fsub,XT (ty v) c.1
            ≤ ∑ _v∈Fsub,D:=sum_le_sum fun v hv=>((hFlow_i (ty v) (hty_lt v (mem_filter.mp hv).1)).2 c.1 c.2).1.1
          _=D*Fsub.card:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ D*(13 - ws c):=Nat.mul_le_mul_left D hcard_Fsub
      by_cases hge : 13 - ws c≤ b
      · have hcc : 13 - ws c≤ cumCap evenFree c b:=by dsimp only [cumCap];omega
        exact htriv.trans (Nat.mul_le_mul_left D hcc)
      · have hlt : b < 13 - ws c:=by omega
        by_cases hev_skip : (13 - ws c) % 2=0∧b=13 - ws c - 1
        · have hcc : cumCap evenFree c b=13 - ws c:=by
            have h1:=hev_skip.1;have h2:=hev_skip.2
            dsimp only [cumCap,evenFree];split_ifs <;> omega
          rw [hcc];exact htriv
        · have hcc : b≤ cumCap evenFree c b:=by dsimp only [cumCap];split_ifs <;> omega
          have hFsub_eq : Fsub=Vact.filter (fun v=>allowB (ty v) c.1=true∧avail v c - prevT (ty v) c.1≤ b):=by
            ext v;simp only [Fsub,mem_filter]
            exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩,fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩⟩
          rw [hFsub_eq]
          exact (hcap c b hb_ge1 hlt hev_skip).trans (Nat.mul_le_mul_left D hcc)
  obtain ⟨Sch,hSch_card,hSch_disj,hSch_forced,hSch_pg,hSch_cap⟩ :=
    eSSPF need forb pairG forced sc evenFree
      hF_disj_forb hF_disj_pg hF_card hF_sc_pos D hDpos X
      hX_le hX_forb hX_forced hX_pair hX_dem hX_cap
  have hSch_allow : ∀ v,Sch v⊆allow v:=fun v c hc=>by
    have hnf : c∉forb v:=disjoint_left.mp (hSch_disj v) hc
    by_contra hna;exact hnf (mem_sdiff.mpr ⟨mem_univ _,hna⟩)
  let A (c : Fin m) : B13:=Finset.univ.filter fun v : Fin 13=>c∈Sch v
  have hsc_le_dyn : ∀ (c : Fin m) (v : Fin 13),c∈Sch v →
      0 < sc v c∧
      sc v c≤ avail v c - min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card):=fun c v hcSch=>by
    have hcal : c∈allow v:=hSch_allow v hcSch
    have hvA : v∈Vact:=(mem_filter.mp hcal).2.1
    have halc : allowB (ty v) c.1=true:=(mem_filter.mp hcal).2.2
    have hfc:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
    rw [halc] at hfc
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hfc
    obtain ⟨⟨hsc_pos,hsc_prev_le⟩,hprev_eq⟩:=hfc
    have hsc_val : sc v c=avail v c - prevT (ty v) c.1:=by dsimp only [sc];rw [if_pos ⟨hvA,halc⟩]
    have hav:=havf v hvA c halc
    refine ⟨by rw [hsc_val];dsimp only [avail];omega,?_⟩
    have hfut:=future_slack_pairgroup_forced (Sch v) (allow v) (pairG v) (forced v) (need v) c
      (hSch_allow v) (hSch_forced v) (hSch_card v) (hSch_pg v) hcSch
    have hfut_eq : (Sch v).filter (fun j : Fin m=>c.1 < j.1) =
        Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t':=by
      ext j;simp only [A,mem_filter,mem_univ,true_and,and_comm]
    rw [hfut_eq] at hfut
    have hma_eq : ((forced v).filter fun j : Fin m=>c.1 < j.1).card =
        sumNat m fun j=>if Nat.blt c.1 j&&forcedB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1;ext j
      simp only [forced,mem_filter,mem_univ,true_and,Bool.and_eq_true,Nat.blt_eq,hvA]
      tauto
    have hbef_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1).card =
        sumNat c.1 fun j=>if allowB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj;exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,(mem_filter.mp hj).2⟩,j.2⟩,Fin.ext rfl⟩
    have hbefPG_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1∧j∈pairG v).card =
        sumNat c.1 fun j=>if allowB (ty v) j&&pairGB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2.1⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2,(mem_filter.mp (mem_filter.mp hj).2.2).2.2⟩⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hba:=Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,hba.1⟩,j.2,mem_filter.mpr ⟨mem_univ _,hvA,hba.2⟩⟩,Fin.ext rfl⟩
    have hpg_iff : c∈pairG v↔ pairGB (ty v) c.1=true:=by simp [pairG,hvA]
    have hprev_match : prevT (ty v) c.1 =
        min (need v - 1 - ((forced v).filter fun j : Fin m=>c.1 < j.1).card) (pairGPrevBound (allow v) (pairG v) c):=by
      rw [hprev_eq,hma_eq]
      dsimp only [need,pairGPrevNat,pairGPrevBound]
      rw [if_pos hvA,hbef_eq,hbefPG_eq]
      simp only [Bool.and_eq_true,Nat.blt_eq]
      by_cases hpg : pairGB (ty v) c.1=true
      · rw [if_pos hpg,if_pos (hpg_iff.mpr hpg)]
      · rw [if_neg hpg,if_neg (fun h=>hpg (hpg_iff.mp h))]
    have hmin_le : min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card) ≤
        prevT (ty v) c.1:=by
      rw [hprev_match];exact (min_le_right _ _).trans hfut
    rw [hsc_val];dsimp only [avail] at hav ⊢;omega
  have hprec:=bPDFE L (cS c3) cAct hcAct_inj need A
    (fun c=>disjoint_left.mpr fun v hvA hvS=>by
      have hcal:=hSch_allow v (mem_filter.mp hvA).2
      exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS)
    (fun v=>by
      have : (Finset.univ.filter fun c : Fin m=>v∈A c)=Sch v:=by ext c;simp [A]
      rw [this,hSch_card v])
    (fun c=>by
      let U:=Finset.univ \ cS c3 (cAct c)
      have hU_card : U.card=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have hAU : A c⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
        have hcal:=hSch_allow v (mem_filter.mp hv).2
        exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS⟩
      by_cases hUev : U.card % 2=0
      · refine exists_staircase_enum_even (A c) U (fun v=>sc v c) hAU hUev (fun b hb=>by
          have h1:=hSch_cap c b
          have hblt : b < 13 - ws c - 1:=by rw [hU_card] at hb;omega
          have hev_c : (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hev_c,ite_true] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨hpos,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_pos hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            have hmin_pos : 0 < min (j.1+1) (U.card - 1):=by
              have hUpos : 2≤ U.card:=by have:=card_pos.mpr ⟨f j,hAU hfjA⟩;omega
              omega
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ hmin_pos hle_sub⟩
      · refine exists_staircase_enum (A c) (fun v=>sc v c) (fun b=>by
          have h1:=hSch_cap c b
          have hnev_c : ¬ (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hnev_c,ite_false] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨_,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_neg hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ (Nat.succ_pos j.1) hle_sub⟩)
  obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
  have hN0_last : N0 c_last=∅:=hN0_empty c_last fun i=>hcAct_ne i
  have hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e:=fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx=>mcS.mpr ⟨A,rfl,hx⟩)
  have hrem_le : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v:=fun v=>by
    have hc:=hN0_cov v
    have hpart : ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card=d2 v:=by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
    omega
  have hrem_bound : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      if vstar=some v then
        (if v∈Slast then 12 - m else 13 - m)
      else
        (if v∈Slast then 11 - m else 12 - m):=fun v=>by
    have h1:=hrem_le v
    by_cases hvA : v∈Vact
    · have h2:=hnd_Vact v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_pos hvA] at h1
      exact h1.trans h2
    · have h2:=hnd_out v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_neg hvA,Nat.sub_zero] at h1
      exact h1.trans h2
  cases hvs : vstar with
  | none =>
    exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last (0 : Fin 13) N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by
        have h:=hrem_bound v;rw [hvs,if_neg (by simp)] at h
        split_ifs at h <;> omega)
      (fun A hAc v hv _=>by
        have h:=hrem_bound v
        have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
        rw [hvs,if_neg (by simp),if_pos hsl] at h;omega)
  | some s =>
    by_cases hsSl : s∈Slast
    · exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last s N0
        hN0_sub hN0_match hN0_disjB hN0_last
        (fun v=>by
          have h:=hrem_bound v;rw [hvs] at h
          by_cases hvs' : v=s
          · subst hvs';rw [if_pos rfl,if_pos hsSl] at h;omega
          · rw [if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
        (fun A hAc v hv hvs'=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
    · exact cKSS L hMcore (m+1) (by omega) c3 hc3 c_last s
        (fun A hAc hsA=>hsSl (mcS.mpr ⟨A,hAc,hsA⟩))
        (by
          have heq : (Finset.univ.filter fun v : Fin 13 =>
              ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1)=Slast:=by
            ext v;simp only [mem_filter,mem_univ,true_and,Slast,mcS]
          rw [heq];dsimp only [Slast];omega)
        N0 hN0_sub hN0_match hN0_disjB hN0_last
        (by
          have h:=hrem_bound s;rw [hvs,if_pos rfl,if_neg hsSl] at h;omega)
        (fun v hvs'=>by
          have h:=hrem_bound v;rw [hvs,if_neg (by simp [Ne.symm hvs'])] at h
          split_ifs at h <;> omega)
        (fun A hAc v hv=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          have hvs' : v≠s:=fun h=>hsSl (h ▸ hsl)
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
private lemma avail_ge_d2_add_hits_sub_ws (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (S : B13) (v : Fin 13) (hvS : v∉S)
    (Fhit : Finset B13)
    (hFsub : Fhit⊆(L.filter fun b=>3≤ b.card).filter fun b=>v∈b)
    (hFint : ∀ b∈Fhit,(b∩S).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fhit.card - S.card ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e S).card:=by
  let E2v:=L.filter fun e=>e.card=2∧v∈e
  let Edisj:=E2v.filter fun e=>Disjoint e S
  let Ehit:=E2v.filter fun e=>¬ Disjoint e S
  have hpart : Edisj.card+Ehit.card=E2v.card:=card_filter_add_card_filter_not _
  have hEdisj_eq : Edisj=L.filter fun e=>e.card=2∧v∈e∧Disjoint e S:=by
    ext e;simp only [Edisj,E2v,mem_filter,and_assoc]
  have hdisj_EF : Disjoint Ehit Fhit:=disjoint_left.mpr fun b h1 h2=>by
    have hc2 : b.card=2:=(mem_filter.mp (mem_filter.mp h1).1).2.1
    have hc3 : 3≤ b.card:=(mem_filter.mp (mem_filter.mp (hFsub h2)).1).2
    omega
  let All:=Ehit∪Fhit
  have hAll_hit : ∀ b∈All,(b∩S).Nonempty:=fun b hb=>by
    rcases mem_union.mp hb with h1 | h2
    · obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (mem_filter.mp h1).2
      exact ⟨u,mem_inter.mpr ⟨hu1,hu2⟩⟩
    · exact hFint b h2
  have hAll_L : ∀ b∈All,b∈L∧v∈b:=fun b hb=>by
    rcases mem_union.mp hb with h1 | h2
    · have hf:=mem_filter.mp (mem_filter.mp h1).1;exact ⟨hf.1,hf.2.2⟩
    · have hf:=mem_filter.mp (hFsub h2);exact ⟨(mem_filter.mp hf.1).1,hf.2⟩
  let pick (b : B13) : Fin 13:=if h : b∈All then (hAll_hit b h).choose else v
  have hpick_mem : ∀ b∈All,pick b∈b∩S:=fun b hb=>by
    dsimp only [pick];rw [dif_pos hb];exact (hAll_hit b hb).choose_spec
  have hpick_inj : Set.InjOn pick (All : Set B13):=by
    intro b1 h1 b2 h2 heq
    have h1' : b1∈All:=Finset.mem_coe.mp h1
    have h2' : b2∈All:=Finset.mem_coe.mp h2
    by_contra hne
    set u:=pick b1
    have hu1 : u∈b1∧u∈S:=mem_inter.mp (hpick_mem b1 h1')
    have hu2 : u∈b2:=(mem_inter.mp (heq ▸ hpick_mem b2 h2')).1
    have huv : u≠v:=fun h=>hvS (h ▸ hu1.2)
    have hsub : ({v,u} : B13)⊆b1∩b2 :=
      insert_subset (mem_inter.mpr ⟨(hAll_L b1 h1').2,(hAll_L b2 h2').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1.1,hu2⟩))
    have hc:=card_le_card hsub
    rw [card_pair huv.symm] at hc
    have:=hlin b1 (hAll_L b1 h1').1 b2 (hAll_L b2 h2').1 hne
    omega
  have hAll_le_S : All.card≤ S.card:=by
    have himg : All.image pick⊆S:=fun u hu=>by
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hu
      exact (mem_inter.mp (hpick_mem b hb)).2
    rw [← card_image_of_injOn hpick_inj]
    exact card_le_card himg
  rw [card_union_of_disjoint hdisj_EF] at hAll_le_S
  rw [← hEdisj_eq]
  change E2v.card+Fhit.card - S.card≤ Edisj.card
  omega
private lemma inter_colorSupp_le_mul_sz (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (c1 c2 : Fin k) (hne : c1≠c2) :
    (cS c3 c1∩cS c3 c2).card ≤
      (Finset.univ.filter fun A=>c3 A=c1).card *
      (Finset.univ.filter fun B=>c3 B=c2).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let C1:=Finset.univ.filter fun A : ↑L3=>c3 A=c1
  let C2:=Finset.univ.filter fun B : ↑L3=>c3 B=c2
  have hsub : cS c3 c1∩cS c3 c2 ⊆
      (C1 ×ˢ C2).biUnion fun p=>p.1.1∩p.2.1:=fun v hv=>by
    obtain ⟨h1,h2⟩:=mem_inter.mp hv
    obtain ⟨A,hA1,hvA⟩:=mcS.mp h1
    obtain ⟨B,hB2,hvB⟩:=mcS.mp h2
    exact mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hA1⟩,
      mem_filter.mpr ⟨mem_univ _,hB2⟩⟩,mem_inter.mpr ⟨hvA,hvB⟩⟩
  calc (cS c3 c1∩cS c3 c2).card
      ≤ ((C1 ×ˢ C2).biUnion fun p=>p.1.1∩p.2.1).card:=card_le_card hsub
    _≤ ∑ p∈C1 ×ˢ C2,(p.1.1∩p.2.1).card:=card_biUnion_le
    _≤ ∑ _p∈C1 ×ˢ C2,1:=sum_le_sum fun p hp=>by
        obtain ⟨h1,h2⟩:=mem_product.mp hp
        have hneAB : p.1.1≠p.2.1:=fun heq=>hne
          (((mem_filter.mp h1).2.symm.trans (congrArg c3 (Subtype.ext heq))).trans (mem_filter.mp h2).2)
        exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
    _=C1.card*C2.card:=by rw [sum_const,smul_eq_mul,mul_one,card_product]
private lemma miss_colorSupp_card (S1 S2 : B13) :
    ((Finset.univ \ S1)∩(Finset.univ \ S2)).card+S1.card+S2.card =
      13+(S1∩S2).card:=by
  have h1 : (Finset.univ \ S1)∩(Finset.univ \ S2)=Finset.univ \ (S1∪S2):=by
    ext x;simp [not_or]
  rw [h1,card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hu:=card_union_add_card_inter S1 S2
  have hle13 : (S1∪S2).card≤ 13:=(card_le_univ _).trans (by rw [Fintype.card_fin])
  omega
private lemma block_not_in_S_le (B S : B13) (hint : (B∩S).Nonempty) :
    (B \ S).card≤ B.card - 1:=by
  have hpos : 1≤ (B∩S).card:=card_pos.mpr hint
  have hpart : (B \ S).card+(B∩S).card=B.card:=by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
  omega
private lemma sing3_int_tight (B : B13) (hB3 : B.card=3) (d3 : Fin 13→ ℕ)
    (hd3_le5 : ∀ v∈B,d3 v≤ 5) (hsum6 : 6≤ ∑ v∈B,(d3 v - 1)) :
    2*(B.filter fun v=>d3 v=1).card+(B.filter fun v=>d3 v=2).card≤ 2:=by
  let a:=(B.filter fun v=>d3 v=1).card
  let b:=(B.filter fun v=>d3 v=2).card
  have h43 : 4*a+3*b≤ 6:=by
    have hpt : ∀ v∈B,(if d3 v=1 then 4 else if d3 v=2 then 3 else 0)+(d3 v - 1)≤ 4:=fun v hv=>by
      have:=hd3_le5 v hv;split_ifs <;> omega
    have hsum:=sum_le_sum hpt
    rw [sum_add_distrib,sum_const,smul_eq_mul,hB3] at hsum
    have hsplit : ∑ v∈B,(if d3 v=1 then 4 else if d3 v=2 then 3 else 0)=4*a+3*b:=by
      have h1 : ∀ v∈B,(if d3 v=1 then 4 else if d3 v=2 then 3 else 0) =
          (if d3 v=1 then 4 else 0)+(if d3 v=2 then 3 else 0):=fun v _=>by split_ifs <;> omega
      rw [sum_congr rfl h1,sum_add_distrib]
      have ha : ∑ v∈B,(if d3 v=1 then 4 else 0)=4*a:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      have hb : ∑ v∈B,(if d3 v=2 then 3 else 0)=3*b:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      rw [ha,hb]
    omega
  change 2*a+b≤ 2
  omega
private lemma sing4_int_tight (B : B13) (hB4 : B.card=4) (d3 : Fin 13→ ℕ)
    (hd3_le5 : ∀ v∈B,d3 v≤ 5) (hsum6 : 6≤ ∑ v∈B,(d3 v - 1)) :
    (B.filter fun v=>d3 v=1).card≤ 2:=by
  let a:=(B.filter fun v=>d3 v=1).card
  have h4a : 4*a≤ 10:=by
    have hpt : ∀ v∈B,(if d3 v=1 then 4 else 0)+(d3 v - 1)≤ 4:=fun v hv=>by
      have:=hd3_le5 v hv;split_ifs <;> omega
    have hsum:=sum_le_sum hpt
    rw [sum_add_distrib,sum_const,smul_eq_mul,hB4] at hsum
    have ha : ∑ v∈B,(if d3 v=1 then 4 else 0)=4*a:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    omega
  change a≤ 2
  omega
private lemma exists_block_inter_le_one (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (B₁ B₂ U : B13) (h1 : B₁∈L) (h2 : B₂∈L) (hne : B₁≠B₂) (hU : U.card≤ 2) :
    (B₁∩U).card≤ 1∨(B₂∩U).card≤ 1:=by
  by_contra hboth
  push Not at hboth
  have hsub1 : U⊆B₁:=by
    have hle : (B₁∩U).card≤ U.card:=card_le_card inter_subset_right
    have heq : B₁∩U=U:=eq_of_subset_of_card_le inter_subset_right (by omega)
    exact heq ▸ inter_subset_left
  have hsub2 : U⊆B₂:=by
    have hle : (B₂∩U).card≤ U.card:=card_le_card inter_subset_right
    have heq : B₂∩U=U:=eq_of_subset_of_card_le inter_subset_right (by omega)
    exact heq ▸ inter_subset_left
  have hU_sub : U⊆B₁∩B₂:=subset_inter hsub1 hsub2
  have h2le : 2≤ U.card:=(by omega : 2≤ (B₁∩U).card).trans (card_le_card inter_subset_right)
  have:=h2le.trans ((card_le_card hU_sub).trans (hlin B₁ h1 B₂ h2 hne))
  omega
private lemma deg_identity_12 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (v : Fin 13) :
    (L.filter fun e=>e.card=2∧v∈e).card +
    2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
    ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
  let Lv:=L.filter fun b=>v∈b
  have hpart : Finset.univ.erase v=Lv.biUnion fun b=>b.erase v:=by
    ext u
    simp only [mem_erase,mem_univ,and_true,mem_biUnion,Lv,mem_filter]
    constructor
    · intro huv
      obtain ⟨e,heL,hve,hue⟩:=hcov v u huv.symm
      exact ⟨e,⟨heL,hve⟩,huv,hue⟩
    · rintro ⟨e,_,huv,_⟩;exact huv
  have hdisj : (Lv : Set B13).PairwiseDisjoint (fun b=>b.erase v):=by
    intro a ha b hb hab
    show Disjoint _ _;rw [Finset.disjoint_left]
    intro u hua hub
    have huv : u≠v:=(mem_erase.mp hua).1
    have hsub : ({v,u} : B13)⊆a∩b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2,(mem_erase.mp hub).2⟩))
    have hc:=card_le_card hsub;rw [card_pair huv.symm] at hc
    have:=hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsum12 : ∑ b∈Lv,(b.card - 1)=12:=by
    have h1:=congrArg Finset.card hpart
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,card_biUnion hdisj] at h1
    rw [show (12 : ℕ)=13 - 1 by rfl,h1]
    exact sum_congr rfl fun b hb=>(card_erase_of_mem (mem_filter.mp hb).2).symm
  have hsplit : ∑ b∈Lv,(b.card - 1) =
      (Lv.filter fun b=>b.card=2).card +
      2*(Lv.filter fun b=>3≤ b.card).card +
      (Lv.filter fun b=>b.card=4).card:=by
    have hpt : ∀ b∈Lv,b.card - 1 =
        (if b.card=2 then 1 else 0) +
        (if 3≤ b.card then 2 else 0) +
        (if b.card=4 then 1 else 0):=fun b hb=>by
      have h2:=hsize b (mem_filter.mp hb).1
      have h4:=hb4 b (mem_filter.mp hb).1
      split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib]
    have h1 : ∑ b∈Lv,(if b.card=2 then 1 else 0)=(Lv.filter fun b=>b.card=2).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have h2 : ∑ b∈Lv,(if 3≤ b.card then 2 else 0)=2*(Lv.filter fun b=>3≤ b.card).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    have h3 : ∑ b∈Lv,(if b.card=4 then 1 else 0)=(Lv.filter fun b=>b.card=4).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [h1,h2,h3]
  have heq2 : Lv.filter (fun b=>b.card=2)=L.filter fun e=>e.card=2∧v∈e:=by
    ext b;simp [Lv];tauto
  have heq3 : Lv.filter (fun b=>3≤ b.card)=(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  have heq4 : Lv.filter (fun b=>b.card=4)=(L.filter fun b=>b.card=4).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  rw [heq2,heq3,heq4] at hsplit
  omega
private lemma wSI {L3 : Finset B13} {k : ℕ}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin k)
    (hne_all : ∀ c : Fin k,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin k,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c1 : Fin k) (A : ↑L3)
    (huniq : (Finset.univ.filter fun B : ↑L3=>c3 B=c1)={A})
    (c2 : Fin k) (hne : c1≠c2) :
    ∃ B : ↑L3,c3 B=c2∧(A.1∩B.1).Nonempty:=by
  have hc1A : c3 A=c1:=by
    have : A∈Finset.univ.filter fun B=>c3 B=c1:=by rw [huniq];exact mem_singleton_self A
    exact (mem_filter.mp this).2
  have hS1 : cS c3 c1=A.1:=by
    ext v;simp only [mcS]
    constructor
    · rintro ⟨B,hBc,hvB⟩
      have : B∈Finset.univ.filter fun X=>c3 X=c1:=mem_filter.mpr ⟨mem_univ _,hBc⟩
      rw [huniq,mem_singleton] at this
      exact this ▸ hvB
    · intro hvA;exact ⟨A,hc1A,hvA⟩
  obtain ⟨B2,hB2⟩:=hne_all c2
  have hS2_ge3 : 3≤ (cS c3 c2).card:=by
    have hsub : B2.1⊆cS c3 c2:=fun v hv=>mcS.mpr ⟨B2,hB2,hv⟩
    exact (hL3_ge3 B2.1 B2.2).trans (card_le_card hsub)
  refine hwsq c1 c2 hne A hc1A ?_
  rw [hS1];omega
private lemma wsq_singleton_d3_sum {L3 : Finset B13} {k : ℕ}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (c3 : ↑L3→ Fin k)
    (hne_all : ∀ c : Fin k,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin k,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c1 : Fin k) (A : ↑L3)
    (huniq : (Finset.univ.filter fun B : ↑L3=>c3 B=c1)={A}) :
    k - 1≤ ∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=by
  let H:=(L3.erase A.1).filter fun B=>(A.1∩B).Nonempty
  have hH_ge : k - 1≤ H.card:=by
    let pick (c : Fin k) : B13 :=
      if h : c1≠c then (wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c h).choose.1 else A.1
    have hmem : ∀ c∈Finset.univ.erase c1,pick c∈H:=fun c hc=>by
      have hne : c1≠c:=(mem_erase.mp hc).1.symm
      dsimp only [pick];rw [dif_pos hne]
      set B:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c hne).choose
      have hBsp:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq c hne).choose_spec
      have hc1A : c3 A=c1:=by
        have : A∈Finset.univ.filter fun X=>c3 X=c1:=by rw [huniq];exact mem_singleton_self A
        exact (mem_filter.mp this).2
      have hBA : B.1≠A.1:=fun heq=>hne (hc1A.symm.trans ((congrArg c3 (Subtype.ext heq.symm)).trans hBsp.1))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBA,B.2⟩,hBsp.2⟩
    have hinj : Set.InjOn pick ((Finset.univ.erase c1 : Finset (Fin k)) : Set (Fin k)):=by
      intro x hx y hy heq
      have hnx : c1≠x:=(mem_erase.mp (Finset.mem_coe.mp hx)).1.symm
      have hny : c1≠y:=(mem_erase.mp (Finset.mem_coe.mp hy)).1.symm
      dsimp only [pick] at heq;rw [dif_pos hnx,dif_pos hny] at heq
      have hBx:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq x hnx).choose_spec.1
      have hBy:=(wSI hL3_ge3 c3 hne_all hwsq c1 A huniq y hny).choose_spec.1
      exact hBx.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hBy)
    have hle:=card_le_card (show (Finset.univ.erase c1).image pick⊆H from fun b hb=>by
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hb;exact hmem c hc)
    rw [card_image_of_injOn hinj,card_erase_of_mem (mem_univ c1),card_univ,Fintype.card_fin] at hle
    exact hle
  have hH_le : H.card≤ ∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=by
    have hsub : H⊆A.1.biUnion fun v=>(L3.erase A.1).filter fun b=>v∈b:=fun b hb=>by
      obtain ⟨hbE,⟨v,hv⟩⟩:=mem_filter.mp hb
      exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).1,mem_filter.mpr ⟨hbE,(mem_inter.mp hv).2⟩⟩
    calc H.card≤ (A.1.biUnion fun v=>(L3.erase A.1).filter fun b=>v∈b).card:=card_le_card hsub
      _≤ ∑ v∈A.1,((L3.erase A.1).filter fun b=>v∈b).card:=card_biUnion_le
      _=∑ v∈A.1,((L3.filter fun b=>v∈b).card - 1):=sum_congr rfl fun v hv=>by
          have heq : (L3.erase A.1).filter (fun b=>v∈b)=(L3.filter fun b=>v∈b).erase A.1:=by
            ext b;simp [and_comm,and_left_comm]
          rw [heq,card_erase_of_mem (mem_filter.mpr ⟨A.2,hv⟩)]
  exact hH_ge.trans hH_le
private lemma sum_five_sub_d3_Vact (L : Finset B13)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hd3_le5 : ∀ v : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card≤ 5)
    (Vact : B13) :
    ∑ v∈Vact,(5 - ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card) ≤
      65 - (3*(L.filter fun b=>3≤ b.card).card+(L.filter fun b=>b.card=4).card):=by
  let L3:=L.filter fun b=>3≤ b.card
  let d3 (v : Fin 13) : ℕ:=(L3.filter fun b=>v∈b).card
  have hsum_d3 : ∑ v : Fin 13,d3 v=3*L3.card+(L.filter fun b=>b.card=4).card:=by
    have h1 : ∑ v : Fin 13,d3 v=∑ b∈L3,b.card:=by
      simp only [d3,card_eq_sum_ones,sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have : (Finset.univ.filter fun v : Fin 13=>v∈b)=b:=by ext v;simp
      rw [this,card_eq_sum_ones]
    rw [h1]
    have hpt : ∀ b∈L3,b.card=3+(if b.card=4 then 1 else 0):=fun b hb=>by
      have h3:=(mem_filter.mp hb).2;have h4:=hb4 b (mem_filter.mp hb).1;split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← sum_filter,
      sum_const,smul_eq_mul,mul_one]
    congr 1
    apply congrArg Finset.card
    ext b;simp only [L3,mem_filter];constructor
    · rintro ⟨⟨hbL,_⟩,h4⟩;exact ⟨hbL,h4⟩
    · rintro ⟨hbL,h4⟩;exact ⟨⟨hbL,by omega⟩,h4⟩
  have hsub : ∑ v∈Vact,(5 - d3 v)≤ ∑ v : Fin 13,(5 - d3 v) :=
    sum_le_sum_of_subset (subset_univ Vact)
  have htot : ∑ v : Fin 13,(5 - d3 v)+∑ v : Fin 13,d3 v=65:=by
    rw [← sum_add_distrib]
    calc ∑ v : Fin 13,((5 - d3 v)+d3 v)=∑ _v : Fin 13,5:=sum_congr rfl fun v _=>by
          have:=hd3_le5 v;dsimp only [d3,L3] at *;omega
      _=65:=by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  change ∑ v∈Vact,(5 - d3 v)≤ 65 - (3*L3.card+(L.filter fun b=>b.card=4).card)
  omega
private lemma sum_out_five_sub_d3_n4_2 (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card≤ 5)
    (Vact : B13) :
    ∑ v∈Vact.filter (fun v=>((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=0),
      (5 - ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card) ≤
      5*(13 - (b₁∪b₂).card) - ((L.filter fun b=>3≤ b.card).card - 2):=by
  let L3:=L.filter fun b=>3≤ b.card
  let d3 (v : Fin 13) : ℕ:=(L3.filter fun b=>v∈b).card
  let d4 (v : Fin 13) : ℕ:=((L.filter fun b=>b.card=4).filter fun b=>v∈b).card
  let Vout : B13:=Finset.univ \ (b₁∪b₂)
  have hVout_eq : (Finset.univ.filter fun v : Fin 13=>d4 v=0)=Vout:=by
    ext v;simp only [mem_filter,mem_univ,true_and,Vout,mem_sdiff,mem_union,d4,card_eq_zero,
      eq_empty_iff_forall_notMem]
    constructor
    · intro h hmem
      rcases hmem with h1 | h2
      · exact h b₁ ⟨⟨hb₁L,hb₁4⟩,h1⟩
      · exact h b₂ ⟨⟨hb₂L,hb₂4⟩,h2⟩
    · intro hnot b ⟨⟨hbL,hb4'⟩,hvb⟩
      by_cases h1 : b=b₁
      · exact hnot (Or.inl (h1 ▸ hvb))
      · by_cases h2 : b=b₂
        · exact hnot (Or.inr (h2 ▸ hvb))
        · have:=hrest3 b hbL h1 h2;omega
  have hsub : Vact.filter (fun v=>d4 v=0)⊆Vout:=fun v hv=>by
    rw [← hVout_eq];exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hsum_le : ∑ v∈Vact.filter (fun v=>d4 v=0),(5 - d3 v)≤ ∑ v∈Vout,(5 - d3 v) :=
    sum_le_sum_of_subset hsub
  have hVout_card : Vout.card=13 - (b₁∪b₂).card:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot : ∑ v∈Vout,(5 - d3 v)+∑ v∈Vout,d3 v=5*Vout.card:=by
    rw [← sum_add_distrib]
    calc ∑ v∈Vout,((5 - d3 v)+d3 v)=∑ _v∈Vout,5:=sum_congr rfl fun v _=>by
          have:=hd3_le5 v;dsimp only [d3,L3] at *;omega
      _=5*Vout.card:=by rw [sum_const,smul_eq_mul,mul_comm]
  let L3only:=L3.filter fun b=>b≠b₁∧b≠b₂
  have hL3only_card : L3only.card=L3.card - 2:=by
    have heq : L3only=(L3.erase b₁).erase b₂:=by
      ext b;simp [L3only];tauto
    rw [heq,card_erase_of_mem (mem_erase.mpr ⟨hne12.symm,mem_filter.mpr ⟨hb₂L,by omega⟩⟩),
      card_erase_of_mem (mem_filter.mpr ⟨hb₁L,by omega⟩)]
    dsimp only [L3];omega
  have hsum_d3_out : L3only.card≤ ∑ v∈Vout,d3 v:=by
    have hswap : ∑ v∈Vout,d3 v=∑ b∈L3,(b∩Vout).card:=by
      simp only [d3,card_eq_sum_ones,sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have : (Vout.filter fun v=>v∈b)=b∩Vout:=by ext v;simp [and_comm]
      rw [this,card_eq_sum_ones]
    rw [hswap]
    calc L3only.card=∑ _b∈L3only,1:=by rw [sum_const,smul_eq_mul,mul_one]
      _≤ ∑ b∈L3only,(b∩Vout).card:=sum_le_sum fun b hb=>by
          obtain ⟨hbL3,hne1,hne2⟩:=mem_filter.mp hb
          obtain ⟨hbL,hb3⟩:=mem_filter.mp hbL3
          have h1:=hlin b hbL b₁ hb₁L hne1
          have h2:=hlin b hbL b₂ hb₂L hne2
          have hpart : (b∩Vout).card+(b∩(b₁∪b₂)).card=b.card:=by
            have hd : Disjoint (b∩Vout) (b∩(b₁∪b₂)):=disjoint_left.mpr fun x h1' h2' =>
              (mem_sdiff.mp (mem_inter.mp h1').2).2 (mem_inter.mp h2').2
            rw [← card_union_of_disjoint hd]
            congr 1;ext x;simp only [Vout,mem_union,mem_inter,mem_sdiff,mem_univ,true_and];tauto
          have hu : (b∩(b₁∪b₂)).card≤ 2:=by
            rw [inter_union_distrib_left]
            exact (card_union_le _ _).trans (by omega)
          omega
      _≤ ∑ b∈L3,(b∩Vout).card:=sum_le_sum_of_subset (filter_subset _ _)
  rw [hVout_card] at htot
  rw [hL3only_card] at hsum_d3_out
  change ∑ v∈Vact.filter (fun v=>d4 v=0),(5 - d3 v)≤ 5*(13 - (b₁∪b₂).card) - (L3.card - 2)
  omega
private lemma colorSupp_card_eq_sum_k7 {L3 : Finset B13}
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c : Fin 7) :
    (cS c3 c).card=∑ B∈Finset.univ.filter (fun B : ↑L3=>c3 B=c),B.1.card:=by
  let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=by
    intro B₁ h1 B₂ h2 hne
    show Disjoint B₁.1 B₂.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS c3 c=cls.biUnion fun B=>B.1:=by
    ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj]
private def k7Pair (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5) | 5=>(0,6)
  | 6=>(1,2) | 7=>(1,3) | 8=>(1,4) | 9=>(1,5) | 10=>(1,6)
  | 11=>(2,3) | 12=>(2,4) | 13=>(2,5) | 14=>(2,6)
  | 15=>(3,4) | 16=>(3,5) | 17=>(3,6)
  | 18=>(4,5) | 19=>(4,6)
  | _=>(5,6)
private def k7In7 (inCB : ℕ→ ℕ→ Bool) (slv : ℕ→ ℕ) (i c : ℕ) : Bool :=
  if c < 6 then inCB i c else Nat.beq (slv i) 1
private def k7BaseA0 (d3v d4v slv : ℕ→ ℕ) (r i : ℕ) : ℤ :=
  match r with
  | 0=>1
  | 1=>(d3v i : ℤ)
  | 2=>(d4v i : ℤ)
  | 3=>(5 : ℤ) - (d3v i : ℤ)
  | 4=>(1 : ℤ) - (d4v i : ℤ)
  | 5=>(slv i : ℤ)
  | 6=>if d4v i=0 then 1 else 0
  | _=>if d4v i=0 then (5 : ℤ) - (d3v i : ℤ) else 0
private def k7BaseB0 (L3c wl I : ℕ) (r : ℕ) : ℤ :=
  match r with
  | 0=>(13 : ℤ) - (I : ℤ)
  | 1=>3*(L3c : ℤ)+2 - 2*(I : ℤ)
  | 2=>8 - 2*(I : ℤ)
  | 3=>63 - 3*(L3c : ℤ)
  | 4=>6
  | 5=>(wl : ℤ)
  | 6=>5+(I : ℤ)
  | _=>5*(5+(I : ℤ)) - ((L3c : ℤ) - 2)
private def k7BaseA1 (szs7 ws7 : ℕ→ ℕ) (d3v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c1 sub i : ℕ) : ℤ :=
  let b1:=k7In7 inCB slv i c1
  match sub with
  | 0=>if b1 then 1 else 0
  | 1=>if b1 then 0 else 1
  | 2=>if szs7 c1=1&&ws7 c1=3&&b1 then
      if d3v i=1 then 2 else if d3v i=2 then 1 else 0
    else 0
  | _=>if szs7 c1=1&&ws7 c1=4&&b1 then
      if d3v i=1 then 1 else 0
    else 0
private def k7BaseB1 (cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ) (c1 sub : ℕ) : ℤ :=
  match sub with
  | 0=>(ws7 c1 : ℤ) - (if cb1≠cb2∧(c1=cb1∨c1=cb2) then (I : ℤ) else 0)
  | 1=>(13 : ℤ) - (ws7 c1 : ℤ)
  | 2=>if szs7 c1=1&&ws7 c1=3 then 2 else 0
  | _=>if szs7 c1=1&&ws7 c1=4 then 2 else 0
private def k7BaseA2 (szs7 : ℕ→ ℕ) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (p sub i : ℕ) : ℤ :=
  let (c1,c2):=k7Pair p
  let b1:=k7In7 inCB slv i c1
  let b2:=k7In7 inCB slv i c2
  match sub with
  | 0=>if b1&&b2 then 1 else 0
  | 1=>if (!b1)&&(!b2) then 1 else 0
  | 2=>if szs7 c1=1&&b1&&(!b2) then 1 else 0
  | _=>if szs7 c2=1&&b2&&(!b1) then 1 else 0
private def k7BaseB2 (cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ) (p sub : ℕ) : ℤ :=
  let (c1,c2):=k7Pair p
  match sub with
  | 0=>((szs7 c1*szs7 c2 : ℕ) : ℤ) - (if cb1≠cb2∧c1=cb1∧c2=cb2 then (I : ℤ) else 0)
  | 1=>(13 : ℤ) - (ws7 c1 : ℤ) - (ws7 c2 : ℤ)+((szs7 c1*szs7 c2 : ℕ) : ℤ)
  | 2=>if szs7 c1=1 then (ws7 c1 : ℤ) - 1 else 0
  | _=>if szs7 c2=1 then (ws7 c2 : ℤ) - 1 else 0
private def k7BaseA3 (useU01 hasStar : Bool) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool) (r i : ℕ) : ℤ :=
  match r with
  | 120=>if useU01&&k7In7 inCB slv i 6&&(!inCB i 0)&&(!inCB i 1) then 1 else 0
  | 121=>if hasStar&&isStarT i then 1 else 0
  | 122=>if hasStar&&isStarT i then -1 else 0
  | _=>0
private def k7BaseB3 (useU01 hasStar : Bool) (r : ℕ) : ℤ :=
  match r with
  | 120=>if useU01 then 1 else 0
  | 121=>if hasStar then 1 else 0
  | 122=>if hasStar then -1 else 0
  | _=>0
private def k7BaseA (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool)
    (d3v d4v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool) (r i : ℕ) : ℤ :=
  if r < 8 then k7BaseA0 d3v d4v slv r i
  else if r < 36 then k7BaseA1 szs7 ws7 d3v slv inCB ((r - 8) / 4) ((r - 8) % 4) i
  else if r < 120 then k7BaseA2 szs7 slv inCB ((r - 36) / 4) ((r - 36) % 4) i
  else k7BaseA3 useU01 hasStar slv inCB isStarT r i
private def k7BaseB (L3c wl cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool) (r : ℕ) : ℤ :=
  if r < 8 then k7BaseB0 L3c wl I r
  else if r < 36 then k7BaseB1 cb1 cb2 I szs7 ws7 ((r - 8) / 4) ((r - 8) % 4)
  else if r < 120 then k7BaseB2 cb1 cb2 I szs7 ws7 ((r - 36) / 4) ((r - 36) % 4)
  else k7BaseB3 useU01 hasStar r
private lemma k7Pair_lt (p : ℕ) (hp : p < 21) :
    (k7Pair p).1 < (k7Pair p).2∧(k7Pair p).2 < 7:=by
  have : ∀ q < 21,(k7Pair q).1 < (k7Pair q).2∧(k7Pair q).2 < 7:=by decide
  exact this p hp
private lemma sum_nat_cast_le_int {s : Finset (Fin 13)} {f : Fin 13→ ℕ} {B : ℤ}
    (h : ((∑ v∈s,f v : ℕ) : ℤ)≤ B) :
    ∑ v∈s,(f v : ℤ)≤ B:=by
  rw [← Nat.cast_sum];exact h
private lemma k7R0 (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hn4_eq2 : (L.filter fun b=>b.card=4).card=2)
    (hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂})
    (hd3_le5 : ∀ v : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card≤ 5)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 7) (c7 : Fin 7→ Fin 7)
    (L3c wl I : ℕ) (hL3c : (L.filter fun b=>3≤ b.card).card=L3c) (hL3_ge2 : 2≤ L3c)
    (hw6 : (cS c3 (c7 6)).card=wl) (hI : (b₁∩b₂).card=I)
    (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (ty : Fin 13→ ℕ) (d3v d4v slv : ℕ→ ℕ)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=d3v (ty v))
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=d4v (ty v))
    (hd4_le1 : ∀ v∈Vact,d4v (ty v)≤ 1)
    (hsl : ∀ v∈Vact,slv (ty v)=if v∈cS c3 (c7 6) then 1 else 0)
    (r : ℕ) (hr : r < 8) :
    ∑ v∈Vact,k7BaseA0 d3v d4v slv r (ty v)≤ k7BaseB0 L3c wl I r:=by
  let L3:=L.filter fun b=>3≤ b.card
  let d3 (v : Fin 13) : ℕ:=(L3.filter fun b=>v∈b).card
  let d4 (v : Fin 13) : ℕ:=((L.filter fun b=>b.card=4).filter fun b=>v∈b).card
  have hI_le1 : I≤ 1:=hI ▸ hlin b₁ hb₁L b₂ hb₂L hne12
  have hunion_card : (b₁∪b₂).card=8 - I:=by
    have:=card_union_add_card_inter b₁ b₂;omega
  have hsum_d3_all : ∑ v : Fin 13,d3 v=3*L3c+2:=by
    have h1 : ∑ v : Fin 13,d3 v=∑ b∈L3,b.card:=by
      simp only [d3,card_eq_sum_ones,sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have : (Finset.univ.filter fun v : Fin 13=>v∈b)=b:=by ext v;simp
      rw [this,card_eq_sum_ones]
    rw [h1]
    have hpt : ∀ b∈L3,b.card=3+(if b.card=4 then 1 else 0):=fun b hb=>by
      have h3:=(mem_filter.mp hb).2;have h4:=hb4 b (mem_filter.mp hb).1;split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,hL3c,← sum_filter,
      sum_const,smul_eq_mul,mul_one]
    have heq4 : L3.filter (fun b=>b.card=4)=L.filter fun b=>b.card=4:=by
      ext b;simp only [L3,mem_filter];constructor
      · rintro ⟨⟨h1',_⟩,h2'⟩;exact ⟨h1',h2'⟩
      · rintro ⟨h1',h2'⟩;exact ⟨⟨h1',by omega⟩,h2'⟩
    rw [heq4,hn4_eq2]
  have hL3_le21 : L3c≤ 21:=by
    have h65 : ∑ v : Fin 13,d3 v≤ 65 :=
      (sum_le_sum fun v _=>hd3_le5 v).trans (by rw [sum_const,card_univ,Fintype.card_fin];decide)
    omega
  have hsum_d4_all : ∑ v : Fin 13,d4 v=8:=by
    have hpt : ∀ v : Fin 13,d4 v=(if v∈b₁ then 1 else 0)+(if v∈b₂ then 1 else 0):=fun v=>by
      dsimp only [d4];rw [hL4_eq]
      by_cases h1' : v∈b₁ <;> by_cases h2' : v∈b₂
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁,b₂}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · exact fun h=>h.1
          · rintro (rfl | rfl);exact ⟨Or.inl rfl,h1'⟩;exact ⟨Or.inr rfl,h2'⟩
        rw [heq,card_pair hne12,if_pos h1',if_pos h2']
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · rintro ⟨rfl | rfl,hb⟩;rfl;exact absurd hb h2'
          · rintro rfl;exact ⟨Or.inl rfl,h1'⟩
        rw [heq,card_singleton,if_pos h1',if_neg h2']
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · rintro ⟨rfl | rfl,hb⟩;exact absurd hb h1';rfl
          · rintro rfl;exact ⟨Or.inr rfl,h2'⟩
        rw [heq,card_singleton,if_neg h1',if_pos h2']
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
          rintro (rfl | rfl);exact h1';exact h2'
        rw [heq,card_empty,if_neg h1',if_neg h2']
    rw [sum_congr rfl fun v _=>hpt v,sum_add_distrib,← sum_filter,← sum_filter,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    have hf1 : (Finset.univ.filter fun v : Fin 13=>v∈b₁)=b₁:=by ext v;simp
    have hf2 : (Finset.univ.filter fun v : Fin 13=>v∈b₂)=b₂:=by ext v;simp
    rw [hf1,hf2,hb₁4,hb₂4]
  have h_inter_d4 : ∀ v∈b₁∩b₂,d4 v=2∧2≤ d3 v:=fun v hv=>by
    obtain ⟨h1,h2⟩:=mem_inter.mp hv
    have hd4v : (L.filter fun b=>b.card=4).filter (fun b=>v∈b)={b₁,b₂}:=by
      rw [hL4_eq];ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
      · exact fun h=>h.1
      · rintro (rfl | rfl);exact ⟨Or.inl rfl,h1⟩;exact ⟨Or.inr rfl,h2⟩
    have hsub3 : ({b₁,b₂} : Finset B13)⊆L3.filter fun b=>v∈b:=by
      intro b hb;rcases mem_insert.mp hb with rfl | hb'
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L,by omega⟩,h1⟩
      · rw [mem_singleton.mp hb'];exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb₂L,by omega⟩,h2⟩
    exact ⟨by dsimp only [d4];rw [hd4v,card_pair hne12],(card_pair hne12).symm ▸ card_le_card hsub3⟩
  have hVact_sub : Vact⊆Finset.univ \ (b₁∩b₂):=fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hVact_disj hv⟩
  have hVact_card : Vact.card≤ 13 - I:=by
    calc Vact.card≤ (Finset.univ \ (b₁∩b₂)).card:=card_le_card hVact_sub
      _=13 - I:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hI]
  have hd4_0_card : (Vact.filter fun v=>d4 v=0).card≤ 5+I:=by
    have hsub : Vact.filter (fun v=>d4 v=0)⊆Finset.univ \ (b₁∪b₂):=fun v hv=>by
      obtain ⟨_,hd0⟩:=mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_univ _,fun hu=>?_⟩
      have hpos : 1≤ d4 v:=card_pos.mpr (by
        rcases mem_union.mp hu with h1' | h2'
        · exact ⟨b₁,mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L,hb₁4⟩,h1'⟩⟩
        · exact ⟨b₂,mem_filter.mpr ⟨mem_filter.mpr ⟨hb₂L,hb₂4⟩,h2'⟩⟩)
      omega
    calc (Vact.filter fun v=>d4 v=0).card≤ (Finset.univ \ (b₁∪b₂)).card:=card_le_card hsub
      _=5+I:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hunion_card];omega
  interval_cases r <;> simp only [k7BaseA0,k7BaseB0]
  · rw [sum_const,nsmul_eq_mul,mul_one];omega
  · have hsum_nat : ∑ v∈Vact,d3v (ty v)≤ 3*L3c+2 - 2*I:=by
      rw [sum_congr rfl fun v hv=>(hd3 v hv).symm]
      have hge : 2*I≤ ∑ v∈b₁∩b₂,d3 v:=by
        calc 2*I=∑ _v∈b₁∩b₂,2:=by rw [sum_const,smul_eq_mul,hI,mul_comm]
          _≤ ∑ v∈b₁∩b₂,d3 v:=sum_le_sum fun v hv=>(h_inter_d4 v hv).2
      have hsub:=sum_le_sum_of_subset (f:=d3) hVact_sub
      have hpart : ∑ v∈Finset.univ \ (b₁∩b₂),d3 v+∑ v∈b₁∩b₂,d3 v=∑ v : Fin 13,d3 v:=by
        rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
      change ∑ v∈Vact,d3 v≤ 3*L3c+2 - 2*I;omega
    exact sum_nat_cast_le_int (by omega)
  · have hsum_nat : ∑ v∈Vact,d4v (ty v)≤ 8 - 2*I:=by
      rw [sum_congr rfl fun v hv=>(hd4 v hv).symm]
      have heq2 : ∑ v∈b₁∩b₂,d4 v=2*I:=by
        calc ∑ v∈b₁∩b₂,d4 v=∑ _v∈b₁∩b₂,2:=sum_congr rfl fun v hv=>(h_inter_d4 v hv).1
          _=2*I:=by rw [sum_const,smul_eq_mul,hI,mul_comm]
      have hsub:=sum_le_sum_of_subset (f:=d4) hVact_sub
      have hpart : ∑ v∈Finset.univ \ (b₁∩b₂),d4 v+∑ v∈b₁∩b₂,d4 v=∑ v : Fin 13,d4 v:=by
        rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
      change ∑ v∈Vact,d4 v≤ 8 - 2*I;omega
    exact sum_nat_cast_le_int (by omega)
  · have h5:=sum_five_sub_d3_Vact L hb4 hd3_le5 Vact
    rw [hL3c,hn4_eq2] at h5
    have hcongr : ∑ v∈Vact,((5 : ℤ) - (d3v (ty v) : ℤ)) =
        ((∑ v∈Vact,(5 - d3 v) : ℕ) : ℤ):=by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun v hv=>?_
      rw [← hd3 v hv];have:=hd3_le5 v;dsimp only [d3,L3] at *;omega
    rw [hcongr];dsimp only [d3,L3] at *;omega
  · have hcongr : ∑ v∈Vact,((1 : ℤ) - (d4v (ty v) : ℤ)) =
        ((Vact.filter fun v=>d4 v=0).card : ℤ):=by
      have hpt : ∀ v∈Vact,((1 : ℤ) - (d4v (ty v) : ℤ))=if d4 v=0 then 1 else 0:=fun v hv=>by
        have hle:=hd4_le1 v hv;have heq:=hd4 v hv;dsimp only [d4] at *;split_ifs <;> omega
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr];omega
  · have hsum_nat : ∑ v∈Vact,slv (ty v)≤ wl:=by
      rw [sum_congr rfl fun v hv=>hsl v hv,← sum_filter,sum_const,smul_eq_mul,mul_one]
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 6))⊆cS c3 (c7 6) :=
        fun _ hv=>(mem_filter.mp hv).2
      exact (card_le_card hsub).trans (le_of_eq hw6)
    exact sum_nat_cast_le_int (by omega)
  · have hcongr : ∑ v∈Vact,(if d4v (ty v)=0 then (1 : ℤ) else 0) =
        ((Vact.filter fun v=>d4 v=0).card : ℤ):=by
      have hpt : ∀ v∈Vact,(if d4v (ty v)=0 then (1 : ℤ) else 0)=if d4 v=0 then 1 else 0 :=
        fun v hv=>by simp [d4,hd4 v hv]
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr];omega
  · have hout:=sum_out_five_sub_d3_n4_2 L hlin b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3_le5 Vact
    rw [hunion_card,hL3c] at hout
    have hcongr : ∑ v∈Vact,(if d4v (ty v)=0 then (5 : ℤ) - (d3v (ty v) : ℤ) else 0) =
        ((∑ v∈Vact.filter (fun v=>d4 v=0),(5 - d3 v) : ℕ) : ℤ):=by
      rw [Nat.cast_sum,sum_filter]
      refine sum_congr rfl fun v hv=>?_
      rw [← hd4 v hv,← hd3 v hv]
      have:=hd3_le5 v;dsimp only [d3,d4,L3] at *;split_ifs <;> omega
    rw [hcongr];dsimp only [d3,d4,L3] at *;omega
set_option maxHeartbeats 400000 in
private lemma k7R1 (L L3 : Finset B13) (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hcb1_lt : cb1 < 7) (hcb2_lt : cb2 < 7)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,hcb1_lt⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,hcb2_lt⟩)
    (hI : (b₁∩b₂).card=I) (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (ty : Fin 13→ ℕ) (d3v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=d3v (ty v))
    (hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c))
    (c1n sub : ℕ) (hc1_lt : c1n < 7) (hsub_lt : sub < 4) :
    ∑ v∈Vact,k7BaseA1 szs7 ws7 d3v slv inCB c1n sub (ty v)≤ k7BaseB1 cb1 cb2 I szs7 ws7 c1n sub:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  let d3 (v : Fin 13) : ℕ:=(L3.filter fun b=>v∈b).card
  let c1 : Fin 7:=⟨c1n,hc1_lt⟩
  have hsing_block : szs7 c1n=1 →
      ∃ A : ↑L3,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c1)={A}∧cS c3 (c7 c1)=A.1:=by
    intro h1
    obtain ⟨A,hA⟩:=card_eq_one.mp ((hszs7 c1).trans h1)
    have hcA : c3 A=c7 c1:=by
      have hmem : A∈Finset.univ.filter fun B : ↑L3=>c3 B=c7 c1:=by rw [hA];exact mem_singleton_self A
      exact (mem_filter.mp hmem).2
    refine ⟨A,hA,?_⟩
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hB,hvB⟩
      have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 c1:=mem_filter.mpr ⟨mem_univ _,hB⟩
      rw [hA,mem_singleton] at this;exact this ▸ hvB
    · intro hvA;exact ⟨A,hcA,hvA⟩
  interval_cases sub <;> simp only [k7BaseA1,k7BaseB1]
  · have hcongr : ∑ v∈Vact,(if k7In7 inCB slv (ty v) c1n=true then (1 : ℤ) else 0) =
        ((Vact.filter fun v=>v∈cS c3 (c7 c1)).card : ℤ):=by
      have hpt : ∀ v∈Vact,(if k7In7 inCB slv (ty v) c1n=true then (1 : ℤ) else 0) =
          if v∈cS c3 (c7 c1) then 1 else 0:=fun v hv=>by
        by_cases hm : v∈cS c3 (c7 c1)
        · rw [if_pos ((hin7 v hv c1).mpr hm),if_pos hm]
        · rw [if_neg (fun ht=>hm ((hin7 v hv c1).mp ht)),if_neg hm]
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr]
    by_cases hcb : cb1≠cb2∧(c1n=cb1∨c1n=cb2)
    · rw [if_pos hcb]
      have hI_sub : b₁∩b₂⊆cS c3 (c7 c1):=fun v hv=>by
        rcases hcb.2 with heq | heq
        · have hc1e : c1=⟨cb1,hcb1_lt⟩:=Fin.ext heq
          rw [hc1e];exact mcS.mpr ⟨⟨b₁,hb₁3⟩,hcb1,(mem_inter.mp hv).1⟩
        · have hc1e : c1=⟨cb2,hcb2_lt⟩:=Fin.ext heq
          rw [hc1e];exact mcS.mpr ⟨⟨b₂,hb₂3⟩,hcb2,(mem_inter.mp hv).2⟩
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 c1))⊆cS c3 (c7 c1) \ (b₁∩b₂) :=
        fun v hv=>mem_sdiff.mpr ⟨(mem_filter.mp hv).2,disjoint_left.mp hVact_disj (mem_filter.mp hv).1⟩
      have hle:=card_le_card hsub
      rw [card_sdiff_of_subset hI_sub,hws7 c1,hI] at hle
      have : I≤ ws7 c1n:=by have:=card_le_card hI_sub;rw [hws7 c1,hI] at this;exact this
      dsimp only [c1] at hle ⊢;omega
    · rw [if_neg hcb,sub_zero]
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 c1))⊆cS c3 (c7 c1) :=
        fun _ hv=>(mem_filter.mp hv).2
      have hle:=(card_le_card hsub).trans (le_of_eq (hws7 c1))
      dsimp only [c1] at hle ⊢;omega
  · have hcongr : ∑ v∈Vact,(if k7In7 inCB slv (ty v) c1n=true then (0 : ℤ) else 1) =
        ((Vact.filter fun v=>v∉cS c3 (c7 c1)).card : ℤ):=by
      have hpt : ∀ v∈Vact,(if k7In7 inCB slv (ty v) c1n=true then (0 : ℤ) else 1) =
          if v∉cS c3 (c7 c1) then 1 else 0:=fun v hv=>by
        by_cases hm : v∈cS c3 (c7 c1)
        · rw [if_pos ((hin7 v hv c1).mpr hm),if_neg (not_not.mpr hm)]
        · rw [if_neg (fun ht=>hm ((hin7 v hv c1).mp ht)),if_pos hm]
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr]
    have hsub : Vact.filter (fun v=>v∉cS c3 (c7 c1))⊆Finset.univ \ cS c3 (c7 c1) :=
      fun _ hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws7 c1] at hle
    have hw13 : ws7 c1n≤ 13:=(hws7 c1) ▸ ((card_le_univ _).trans (by rw [Fintype.card_fin]))
    dsimp only [c1] at hle ⊢;omega
  · by_cases hcond : szs7 c1n=1∧ws7 c1n=3
    · have hbt : (decide (szs7 c1n=1)&&decide (ws7 c1n=3))=true:=by simp [hcond.1,hcond.2]
      rw [if_pos hbt]
      obtain ⟨A,hAuniq,hAS⟩:=hsing_block hcond.1
      have hA3 : A.1.card=3:=by rw [← hAS,hws7 c1,hcond.2]
      have hsum6:=wsq_singleton_d3_sum hL3_ge3 c3 hne_all hwsq (c7 c1) A hAuniq
      have ht:=sing3_int_tight A.1 hA3 d3 (fun v _=>hd3_le5 v) (by simpa using hsum6)
      have hle_sum : ∑ v∈Vact,(if (decide (szs7 c1n=1)&&decide (ws7 c1n=3)&&k7In7 inCB slv (ty v) c1n)=true
          then (if d3v (ty v)=1 then (2 : ℤ) else if d3v (ty v)=2 then 1 else 0) else 0) ≤
          ((2*(A.1.filter fun v=>d3 v=1).card+(A.1.filter fun v=>d3 v=2).card : ℕ) : ℤ):=by
        have hpt : ∀ v∈Vact,
            (if (decide (szs7 c1n=1)&&decide (ws7 c1n=3)&&k7In7 inCB slv (ty v) c1n)=true
              then (if d3v (ty v)=1 then (2 : ℤ) else if d3v (ty v)=2 then 1 else 0) else 0) =
            ((if v∈A.1 then (if d3 v=1 then 2 else if d3 v=2 then 1 else 0) else 0 : ℕ) : ℤ):=fun v hv=>by
          rw [hbt,Bool.true_and,← hd3 v hv]
          by_cases hm : v∈A.1
          · rw [if_pos ((hin7 v hv c1).mpr (hAS.symm ▸ hm)),if_pos hm];split_ifs <;> rfl
          · rw [if_neg (fun h'=>hm (hAS ▸ (hin7 v hv c1).mp h')),if_neg hm];rfl
        rw [sum_congr rfl hpt,← Nat.cast_sum]
        refine Nat.cast_le.mpr ?_
        calc ∑ v∈Vact,(if v∈A.1 then (if d3 v=1 then 2 else if d3 v=2 then 1 else 0) else 0)
            ≤ ∑ v : Fin 13,(if v∈A.1 then (if d3 v=1 then 2 else if d3 v=2 then 1 else 0) else 0) :=
                sum_le_sum_of_subset (subset_univ Vact)
          _=∑ v∈A.1,(if d3 v=1 then 2 else if d3 v=2 then 1 else 0):=by
                rw [← sum_filter];congr 1;ext v;simp
          _=2*(A.1.filter fun v=>d3 v=1).card+(A.1.filter fun v=>d3 v=2).card:=by
                have hsp : ∀ v∈A.1,(if d3 v=1 then 2 else if d3 v=2 then 1 else 0) =
                    (if d3 v=1 then 2 else 0)+(if d3 v=2 then 1 else 0):=fun v _=>by split_ifs <;> omega
                rw [sum_congr rfl hsp,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm,
                  ← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact hle_sum.trans (by exact_mod_cast ht)
    · have hbf : (decide (szs7 c1n=1)&&decide (ws7 c1n=3))=false:=by
        cases hd : (decide (szs7 c1n=1)&&decide (ws7 c1n=3))
        · rfl
        · rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hd
          exact absurd hd hcond
      rw [if_neg (by rw [hbf];decide)]
      have h0s : ∀ v∈Vact,(if (decide (szs7 c1n=1)&&decide (ws7 c1n=3)&&k7In7 inCB slv (ty v) c1n)=true
          then (if d3v (ty v)=1 then (2 : ℤ) else if d3v (ty v)=2 then 1 else 0) else 0)=0:=fun v _=>by
        rw [hbf,Bool.false_and];rfl
      rw [sum_congr rfl h0s,sum_const_zero]
  · by_cases hcond : szs7 c1n=1∧ws7 c1n=4
    · have hbt : (decide (szs7 c1n=1)&&decide (ws7 c1n=4))=true:=by simp [hcond.1,hcond.2]
      rw [if_pos hbt]
      obtain ⟨A,hAuniq,hAS⟩:=hsing_block hcond.1
      have hA4 : A.1.card=4:=by rw [← hAS,hws7 c1,hcond.2]
      have hsum6:=wsq_singleton_d3_sum hL3_ge3 c3 hne_all hwsq (c7 c1) A hAuniq
      have ht:=sing4_int_tight A.1 hA4 d3 (fun v _=>hd3_le5 v) (by simpa using hsum6)
      have hle_sum : ∑ v∈Vact,(if (decide (szs7 c1n=1)&&decide (ws7 c1n=4)&&k7In7 inCB slv (ty v) c1n)=true
          then (if d3v (ty v)=1 then (1 : ℤ) else 0) else 0) ≤
          ((A.1.filter fun v=>d3 v=1).card : ℤ):=by
        have hpt : ∀ v∈Vact,
            (if (decide (szs7 c1n=1)&&decide (ws7 c1n=4)&&k7In7 inCB slv (ty v) c1n)=true
              then (if d3v (ty v)=1 then (1 : ℤ) else 0) else 0) =
            ((if v∈A.1 then (if d3 v=1 then 1 else 0) else 0 : ℕ) : ℤ):=fun v hv=>by
          rw [hbt,Bool.true_and,← hd3 v hv]
          by_cases hm : v∈A.1
          · rw [if_pos ((hin7 v hv c1).mpr (hAS.symm ▸ hm)),if_pos hm];split_ifs <;> rfl
          · rw [if_neg (fun h'=>hm (hAS ▸ (hin7 v hv c1).mp h')),if_neg hm];rfl
        rw [sum_congr rfl hpt,← Nat.cast_sum]
        refine Nat.cast_le.mpr ?_
        calc ∑ v∈Vact,(if v∈A.1 then (if d3 v=1 then 1 else 0) else 0)
            ≤ ∑ v : Fin 13,(if v∈A.1 then (if d3 v=1 then 1 else 0) else 0) :=
                sum_le_sum_of_subset (subset_univ Vact)
          _=∑ v∈A.1,(if d3 v=1 then 1 else 0):=by rw [← sum_filter];congr 1;ext v;simp
          _=(A.1.filter fun v=>d3 v=1).card:=by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact hle_sum.trans (by exact_mod_cast ht)
    · have hbf : (decide (szs7 c1n=1)&&decide (ws7 c1n=4))=false:=by
        cases hd : (decide (szs7 c1n=1)&&decide (ws7 c1n=4))
        · rfl
        · rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hd
          exact absurd hd hcond
      rw [if_neg (by rw [hbf];decide)]
      have h0s : ∀ v∈Vact,(if (decide (szs7 c1n=1)&&decide (ws7 c1n=4)&&k7In7 inCB slv (ty v) c1n)=true
          then (if d3v (ty v)=1 then (1 : ℤ) else 0) else 0)=0:=fun v _=>by
        rw [hbf,Bool.false_and];rfl
      rw [sum_congr rfl h0s,sum_const_zero]
set_option maxHeartbeats 400000 in
private lemma k7R2 (L L3 : Finset B13) (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hcb1_lt : cb1 < 7) (hcb2_lt : cb2 < 7)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,hcb1_lt⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,hcb2_lt⟩)
    (hI : (b₁∩b₂).card=I) (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (ty : Fin 13→ ℕ) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool)
    (hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c))
    (p sub : ℕ) (hp_lt : p < 21) (hsub_lt : sub < 4) :
    ∑ v∈Vact,k7BaseA2 szs7 slv inCB p sub (ty v)≤ k7BaseB2 cb1 cb2 I szs7 ws7 p sub:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  have hplt:=k7Pair_lt p hp_lt
  let c1n:=(k7Pair p).1
  let c2n:=(k7Pair p).2
  let c1 : Fin 7:=⟨c1n,by omega⟩
  let c2 : Fin 7:=⟨c2n,hplt.2⟩
  have hne12c : c7 c1≠c7 c2:=fun heq=>by
    have:=congrArg Fin.val (hc7_inj heq);dsimp only [c1,c2] at this;omega
  have hinter_le : (cS c3 (c7 c1)∩cS c3 (c7 c2)).card≤ szs7 c1n*szs7 c2n:=by
    subst hL3_def
    have h1:=inter_colorSupp_le_mul_sz L hlin c3 (c7 c1) (c7 c2) hne12c
    rw [hszs7 c1,hszs7 c2] at h1;exact h1
  have hsing_block : ∀ c : Fin 7,szs7 c.1=1 →
      ∃ A : ↑L3,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c)={A}∧cS c3 (c7 c)=A.1:=by
    intro c h1
    obtain ⟨A,hA⟩:=card_eq_one.mp ((hszs7 c).trans h1)
    have hcA : c3 A=c7 c:=by
      have hmem : A∈Finset.univ.filter fun B : ↑L3=>c3 B=c7 c:=by rw [hA];exact mem_singleton_self A
      exact (mem_filter.mp hmem).2
    refine ⟨A,hA,?_⟩
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hB,hvB⟩
      have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 c:=mem_filter.mpr ⟨mem_univ _,hB⟩
      rw [hA,mem_singleton] at this;exact this ▸ hvB
    · intro hvA;exact ⟨A,hcA,hvA⟩
  interval_cases sub <;> simp only [k7BaseA2,k7BaseB2]
  · have hcongr : ∑ v∈Vact,(if (k7In7 inCB slv (ty v) c1n&&k7In7 inCB slv (ty v) c2n)=true then (1 : ℤ) else 0) =
        ((Vact.filter fun v=>v∈cS c3 (c7 c1)∧v∈cS c3 (c7 c2)).card : ℤ):=by
      have hpt : ∀ v∈Vact,(if (k7In7 inCB slv (ty v) c1n&&k7In7 inCB slv (ty v) c2n)=true then (1 : ℤ) else 0) =
          if v∈cS c3 (c7 c1)∧v∈cS c3 (c7 c2) then 1 else 0:=fun v hv=>by
        by_cases hm : v∈cS c3 (c7 c1)∧v∈cS c3 (c7 c2)
        · rw [if_pos (Bool.and_eq_true_iff.mpr ⟨(hin7 v hv c1).mpr hm.1,(hin7 v hv c2).mpr hm.2⟩),if_pos hm]
        · rw [if_neg (fun ht=>hm ⟨(hin7 v hv c1).mp (Bool.and_eq_true_iff.mp ht).1,
            (hin7 v hv c2).mp (Bool.and_eq_true_iff.mp ht).2⟩),if_neg hm]
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr]
    by_cases hcb : cb1≠cb2∧c1n=cb1∧c2n=cb2
    · rw [if_pos hcb]
      have hI_sub : b₁∩b₂⊆cS c3 (c7 c1)∩cS c3 (c7 c2):=fun v hv=>by
        have hc1e : c1=⟨cb1,hcb1_lt⟩:=Fin.ext hcb.2.1
        have hc2e : c2=⟨cb2,hcb2_lt⟩:=Fin.ext hcb.2.2
        rw [hc1e,hc2e]
        exact mem_inter.mpr ⟨mcS.mpr ⟨⟨b₁,hb₁3⟩,hcb1,(mem_inter.mp hv).1⟩,
          mcS.mpr ⟨⟨b₂,hb₂3⟩,hcb2,(mem_inter.mp hv).2⟩⟩
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 c1)∧v∈cS c3 (c7 c2)) ⊆
          (cS c3 (c7 c1)∩cS c3 (c7 c2)) \ (b₁∩b₂):=fun v hv =>
        mem_sdiff.mpr ⟨mem_inter.mpr (mem_filter.mp hv).2,disjoint_left.mp hVact_disj (mem_filter.mp hv).1⟩
      have hle:=card_le_card hsub
      rw [card_sdiff_of_subset hI_sub,hI] at hle
      have hIle : I≤ (cS c3 (c7 c1)∩cS c3 (c7 c2)).card:=hI ▸ card_le_card hI_sub
      dsimp only [c1n,c2n] at hinter_le ⊢;omega
    · rw [if_neg hcb,sub_zero]
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 c1)∧v∈cS c3 (c7 c2)) ⊆
          cS c3 (c7 c1)∩cS c3 (c7 c2):=fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2
      have hle:=(card_le_card hsub).trans hinter_le
      dsimp only [c1n,c2n] at hle ⊢;omega
  · have hcongr : ∑ v∈Vact,(if ((!k7In7 inCB slv (ty v) c1n)&&(!k7In7 inCB slv (ty v) c2n))=true then (1 : ℤ) else 0) =
        ((Vact.filter fun v=>v∉cS c3 (c7 c1)∧v∉cS c3 (c7 c2)).card : ℤ):=by
      have hpt : ∀ v∈Vact,(if ((!k7In7 inCB slv (ty v) c1n)&&(!k7In7 inCB slv (ty v) c2n))=true then (1 : ℤ) else 0) =
          if v∉cS c3 (c7 c1)∧v∉cS c3 (c7 c2) then 1 else 0:=fun v hv=>by
        by_cases hm : v∉cS c3 (c7 c1)∧v∉cS c3 (c7 c2)
        · have h1f : k7In7 inCB slv (ty v) c1n=false:=by cases h' : k7In7 inCB slv (ty v) c1n;rfl;exact absurd ((hin7 v hv c1).mp h') hm.1
          have h2f : k7In7 inCB slv (ty v) c2n=false:=by cases h' : k7In7 inCB slv (ty v) c2n;rfl;exact absurd ((hin7 v hv c2).mp h') hm.2
          rw [h1f,h2f];simp [hm]
        · rw [if_neg hm,if_neg (fun ht=>by
            have hboth:=Bool.and_eq_true_iff.mp ht
            refine hm ⟨fun h1m=>?_,fun h2m=>?_⟩
            · rw [(hin7 v hv c1).mpr h1m] at hboth;exact absurd hboth.1 (by decide)
            · rw [(hin7 v hv c2).mpr h2m] at hboth;exact absurd hboth.2 (by decide))]
      rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hcongr]
    have hsub : Vact.filter (fun v=>v∉cS c3 (c7 c1)∧v∉cS c3 (c7 c2)) ⊆
        (Finset.univ \ cS c3 (c7 c1))∩(Finset.univ \ cS c3 (c7 c2)):=fun v hv =>
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩,mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩⟩
    have hle:=card_le_card hsub
    have hmiss:=miss_colorSupp_card (cS c3 (c7 c1)) (cS c3 (c7 c2))
    rw [hws7 c1,hws7 c2] at hmiss
    dsimp only [c1,c2,c1n,c2n] at hle hmiss hinter_le ⊢;omega
  · by_cases h1s : szs7 c1n=1
    · rw [if_pos h1s]
      obtain ⟨A,hAuniq,hAS⟩:=hsing_block c1 h1s
      obtain ⟨B2,hB2c,hAB2⟩:=wSI hL3_ge3 c3 hne_all hwsq (c7 c1) A hAuniq (c7 c2) hne12c
      have hint : (A.1∩cS c3 (c7 c2)).Nonempty:=by
        obtain ⟨u,hu⟩:=hAB2
        exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
      have hbl:=block_not_in_S_le A.1 (cS c3 (c7 c2)) hint
      have hAcard : A.1.card=ws7 c1n:=by rw [← hAS,hws7 c1]
      have hcongr : ∑ v∈Vact,(if (decide (szs7 c1n=1)&&k7In7 inCB slv (ty v) c1n&&!k7In7 inCB slv (ty v) c2n)=true
          then (1 : ℤ) else 0) =
          ((Vact.filter fun v=>v∈A.1∧v∉cS c3 (c7 c2)).card : ℤ):=by
        have hpt : ∀ v∈Vact,
            (if (decide (szs7 c1n=1)&&k7In7 inCB slv (ty v) c1n&&!k7In7 inCB slv (ty v) c2n)=true then (1 : ℤ) else 0) =
            if v∈A.1∧v∉cS c3 (c7 c2) then 1 else 0:=fun v hv=>by
          simp only [h1s,decide_true,Bool.true_and]
          by_cases hm : v∈A.1∧v∉cS c3 (c7 c2)
          · have h2f : k7In7 inCB slv (ty v) c2n=false:=by
              cases h' : k7In7 inCB slv (ty v) c2n;rfl;exact absurd ((hin7 v hv c2).mp h') hm.2
            rw [(hin7 v hv c1).mpr (hAS.symm ▸ hm.1),h2f];simp [hm]
          · rw [if_neg hm,if_neg (fun ht=>by
              have hb:=Bool.and_eq_true_iff.mp ht
              refine hm ⟨hAS ▸ (hin7 v hv c1).mp hb.1,fun h2m=>?_⟩
              rw [(hin7 v hv c2).mpr h2m] at hb;exact absurd hb.2 (by decide))]
        rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [hcongr]
      have hsub : Vact.filter (fun v=>v∈A.1∧v∉cS c3 (c7 c2))⊆A.1 \ cS c3 (c7 c2) :=
        fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2
      have hle:=(card_le_card hsub).trans hbl
      have hAge1 : 1≤ ws7 c1n:=by rw [← hAcard];have:=hL3_ge3 A.1 A.2;omega
      dsimp only [c1n] at hAcard hAge1 ⊢;omega
    · rw [if_neg h1s]
      have h0s : ∀ v∈Vact,(if (decide (szs7 c1n=1)&&k7In7 inCB slv (ty v) c1n&&!k7In7 inCB slv (ty v) c2n)=true
          then (1 : ℤ) else 0)=0:=fun v _=>by simp [h1s]
      rw [sum_congr rfl h0s,sum_const_zero]
  · by_cases h2s : szs7 c2n=1
    · rw [if_pos h2s]
      obtain ⟨A,hAuniq,hAS⟩:=hsing_block c2 h2s
      obtain ⟨B1,hB1c,hAB1⟩:=wSI hL3_ge3 c3 hne_all hwsq (c7 c2) A hAuniq (c7 c1) hne12c.symm
      have hint : (A.1∩cS c3 (c7 c1)).Nonempty:=by
        obtain ⟨u,hu⟩:=hAB1
        exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B1,hB1c,(mem_inter.mp hu).2⟩⟩⟩
      have hbl:=block_not_in_S_le A.1 (cS c3 (c7 c1)) hint
      have hAcard : A.1.card=ws7 c2n:=by rw [← hAS,hws7 c2]
      have hcongr : ∑ v∈Vact,(if (decide (szs7 c2n=1)&&k7In7 inCB slv (ty v) c2n&&!k7In7 inCB slv (ty v) c1n)=true
          then (1 : ℤ) else 0) =
          ((Vact.filter fun v=>v∈A.1∧v∉cS c3 (c7 c1)).card : ℤ):=by
        have hpt : ∀ v∈Vact,
            (if (decide (szs7 c2n=1)&&k7In7 inCB slv (ty v) c2n&&!k7In7 inCB slv (ty v) c1n)=true then (1 : ℤ) else 0) =
            if v∈A.1∧v∉cS c3 (c7 c1) then 1 else 0:=fun v hv=>by
          simp only [h2s,decide_true,Bool.true_and]
          by_cases hm : v∈A.1∧v∉cS c3 (c7 c1)
          · have h1f : k7In7 inCB slv (ty v) c1n=false:=by
              cases h' : k7In7 inCB slv (ty v) c1n;rfl;exact absurd ((hin7 v hv c1).mp h') hm.2
            rw [(hin7 v hv c2).mpr (hAS.symm ▸ hm.1),h1f];simp [hm]
          · rw [if_neg hm,if_neg (fun ht=>by
              have hb:=Bool.and_eq_true_iff.mp ht
              refine hm ⟨hAS ▸ (hin7 v hv c2).mp hb.1,fun h1m=>?_⟩
              rw [(hin7 v hv c1).mpr h1m] at hb;exact absurd hb.2 (by decide))]
        rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [hcongr]
      have hsub : Vact.filter (fun v=>v∈A.1∧v∉cS c3 (c7 c1))⊆A.1 \ cS c3 (c7 c1) :=
        fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2
      have hle:=(card_le_card hsub).trans hbl
      have hAge1 : 1≤ ws7 c2n:=by rw [← hAcard];have:=hL3_ge3 A.1 A.2;omega
      dsimp only [c2n] at hAcard hAge1 ⊢;omega
    · rw [if_neg h2s]
      have h0s : ∀ v∈Vact,(if (decide (szs7 c2n=1)&&k7In7 inCB slv (ty v) c2n&&!k7In7 inCB slv (ty v) c1n)=true
          then (1 : ℤ) else 0)=0:=fun v _=>by simp [h2s]
      rw [sum_congr rfl h0s,sum_const_zero]
private lemma k7_rows_120_122 (L3 : Finset B13)
    (c3 : ↑L3→ Fin 7) (c7 : Fin 7→ Fin 7)
    (Vact : B13) (useU01 hasStar : Bool)
    (hU01 : useU01=true →
      ((cS c3 (c7 6))∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1)))).card≤ 1)
    (ty : Fin 13→ ℕ) (slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,inCB (ty v) c.1=true↔ v∈cS c3 (c7 ⟨c.1,by omega⟩))
    (hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c))
    (hstar_card : hasStar=true→ (Vact.filter fun v=>isStarT (ty v)=true).card=1)
    (r : ℕ) :
    ∑ v∈Vact,k7BaseA3 useU01 hasStar slv inCB isStarT r (ty v)≤ k7BaseB3 useU01 hasStar r:=by
  by_cases h120 : r=120
  · subst h120;simp only [k7BaseA3,k7BaseB3]
    cases hu : useU01
    · simp
    · simp only [Bool.true_and,↓reduceIte]
      have hcongr : ∑ v∈Vact,(if (k7In7 inCB slv (ty v) 6&&!inCB (ty v) 0&&!inCB (ty v) 1)=true then (1 : ℤ) else 0) =
          ((Vact.filter fun v=>v∈cS c3 (c7 6)∧v∉cS c3 (c7 0)∧v∉cS c3 (c7 1)).card : ℤ):=by
        have hpt : ∀ v∈Vact,
            (if (k7In7 inCB slv (ty v) 6&&!inCB (ty v) 0&&!inCB (ty v) 1)=true then (1 : ℤ) else 0) =
            if v∈cS c3 (c7 6)∧v∉cS c3 (c7 0)∧v∉cS c3 (c7 1) then 1 else 0:=fun v hv=>by
          by_cases hm : v∈cS c3 (c7 6)∧v∉cS c3 (c7 0)∧v∉cS c3 (c7 1)
          · have h0i : inCB (ty v) 0=true↔ v∈cS c3 (c7 0):=by simpa using hinCB v hv 0
            have h1i : inCB (ty v) 1=true↔ v∈cS c3 (c7 1):=by simpa using hinCB v hv 1
            have h6i : k7In7 inCB slv (ty v) 6=true↔ v∈cS c3 (c7 6):=by simpa using hin7 v hv 6
            have h0f : inCB (ty v) 0=false:=by cases h' : inCB (ty v) 0;rfl;exact absurd (h0i.mp h') hm.2.1
            have h1f : inCB (ty v) 1=false:=by cases h' : inCB (ty v) 1;rfl;exact absurd (h1i.mp h') hm.2.2
            rw [h6i.mpr hm.1,h0f,h1f];simp [hm]
          · rw [if_neg hm,if_neg (fun ht=>by
              have h0i : inCB (ty v) 0=true↔ v∈cS c3 (c7 0):=by simpa using hinCB v hv 0
              have h1i : inCB (ty v) 1=true↔ v∈cS c3 (c7 1):=by simpa using hinCB v hv 1
              have h6i : k7In7 inCB slv (ty v) 6=true↔ v∈cS c3 (c7 6):=by simpa using hin7 v hv 6
              have hb1:=Bool.and_eq_true_iff.mp ht
              have hb2:=Bool.and_eq_true_iff.mp hb1.1
              refine hm ⟨h6i.mp hb2.1,fun h0m=>?_,fun h1m=>?_⟩
              · rw [h0i.mpr h0m] at hb2;exact absurd hb2.2 (by decide)
              · rw [h1i.mpr h1m] at hb1;exact absurd hb1.2 (by decide))]
        rw [sum_congr rfl hpt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [hcongr]
      have hsub : Vact.filter (fun v=>v∈cS c3 (c7 6)∧v∉cS c3 (c7 0)∧v∉cS c3 (c7 1)) ⊆
          cS c3 (c7 6)∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1))) :=
        fun _ hv=>by
          obtain ⟨_,h6',h0',h1'⟩:=mem_filter.mp hv
          exact mem_inter.mpr ⟨h6',mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h0'⟩,mem_sdiff.mpr ⟨mem_univ _,h1'⟩⟩⟩
      have hle:=(card_le_card hsub).trans (hU01 hu)
      omega
  by_cases h121 : r=121
  · subst h121;simp only [k7BaseA3,k7BaseB3]
    cases hs : hasStar
    · simp
    · simp only [Bool.true_and,↓reduceIte]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hstar_card hs];rfl
  by_cases h122 : r=122
  · subst h122;simp only [k7BaseA3,k7BaseB3]
    cases hs : hasStar
    · simp
    · simp only [Bool.true_and,↓reduceIte]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,hstar_card hs];rfl
  have h0A : ∀ v∈Vact,k7BaseA3 useU01 hasStar slv inCB isStarT r (ty v)=0:=fun _ _=>by
    unfold k7BaseA3;split <;> first | exact absurd rfl h120 | exact absurd rfl h121 | exact absurd rfl h122 | rfl
  have h0B : k7BaseB3 useU01 hasStar r=0:=by
    unfold k7BaseB3;split <;> first | exact absurd rfl h120 | exact absurd rfl h121 | exact absurd rfl h122 | rfl
  rw [sum_congr rfl h0A,sum_const_zero,h0B]
private theorem k7BRS (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (L3c wl cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hL3c : L3.card=L3c)
    (hL3_ge2 : 2≤ L3c)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hwl : ws7 6=wl)
    (hcb1_lt : cb1 < 7) (hcb2_lt : cb2 < 7)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,hcb1_lt⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,hcb2_lt⟩)
    (hI : (b₁∩b₂).card=I)
    (Vact : B13)
    (hVact_disj : Disjoint Vact (b₁∩b₂))
    (useU01 hasStar : Bool)
    (hU01 : useU01=true →
      ((cS c3 (c7 6))∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1)))).card≤ 1)
    (ty : Fin 13→ ℕ) (d3v d4v slv : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (isStarT : ℕ→ Bool)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=d3v (ty v))
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=d4v (ty v))
    (hd4_le1 : ∀ v∈Vact,d4v (ty v)≤ 1)
    (hsl : ∀ v∈Vact,slv (ty v)=if v∈cS c3 (c7 6) then 1 else 0)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,inCB (ty v) c.1=true↔ v∈cS c3 (c7 ⟨c.1,by omega⟩))
    (hstar_card : hasStar=true→ (Vact.filter fun v=>isStarT (ty v)=true).card=1) :
    ∀ r : ℕ,∑ v∈Vact,k7BaseA szs7 ws7 useU01 hasStar d3v d4v slv inCB isStarT r (ty v) ≤
      k7BaseB L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r:=by
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hn4_eq2 : (L.filter fun b=>b.card=4).card=2:=by rw [hL4_eq,card_pair hne12]
  have hin7 : ∀ v∈Vact,∀ c : Fin 7,k7In7 inCB slv (ty v) c.1=true↔ v∈cS c3 (c7 c):=by
    intro v hv c;unfold k7In7
    by_cases hlt : c.1 < 6
    · rw [if_pos hlt];exact hinCB v hv ⟨c.1,hlt⟩
    · have hc6 : c=6:=Fin.ext (by omega)
      subst hc6;rw [if_neg (by decide),Nat.beq_eq,hsl v hv]
      by_cases hm : v∈cS c3 (c7 6) <;> simp [hm]
  intro r
  unfold k7BaseA k7BaseB
  by_cases h8 : r < 8
  · simp only [h8,↓reduceIte]
    subst hL3_def
    exact k7R0 L hlin b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hb4 hn4_eq2 hL4_eq hd3_le5
      c3 c7 L3c wl I hL3c hL3_ge2 ((hws7 6).trans hwl) hI Vact hVact_disj ty d3v d4v slv hd3 hd4 hd4_le1 hsl r h8
  simp only [h8,↓reduceIte]
  by_cases h36 : r < 36
  · simp only [h36,↓reduceIte]
    exact k7R1 L L3 hL3_def b₁ b₂ hb₁L hb₂L hb₁4 hb₂4 hd3_le5 c3 hne_all hwsq c7 cb1 cb2 I szs7 ws7
      hszs7 hws7 hcb1_lt hcb2_lt hb₁3 hb₂3 hcb1 hcb2 hI Vact hVact_disj ty d3v slv inCB hd3 hin7
      ((r - 8) / 4) ((r - 8) % 4) (by omega) (by omega)
  simp only [h36,↓reduceIte]
  by_cases h120 : r < 120
  · simp only [h120,↓reduceIte]
    exact k7R2 L L3 hL3_def hlin b₁ b₂ hb₁L hb₂L hb₁4 hb₂4 c3 hne_all hwsq c7 hc7_inj cb1 cb2 I szs7 ws7
      hszs7 hws7 hcb1_lt hcb2_lt hb₁3 hb₂3 hcb1 hcb2 hI Vact hVact_disj ty slv inCB hin7
      ((r - 36) / 4) ((r - 36) % 4) (by omega) (by omega)
  simp only [h120,↓reduceIte]
  exact k7_rows_120_122 L3 c3 c7 Vact useU01 hasStar hU01 ty slv inCB isStarT hinCB hin7 hstar_card r
private lemma wsq_avail_k7 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (v : Fin 13) (c : Fin 6) (hv_notc : v∉cS c3 (c7 ⟨c.1,by omega⟩))
    (Fcols : Finset (Fin 7))
    (hFcols : ∀ f∈Fcols,v∈cS c3 (c7 f)∧
      (szs7 f.1=1∨ws7 f.1≤ ws7 c.1+2∨
        (ws7 f.1≤ ws7 c.1+3∧∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧A.1.card=4))) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fcols.card - ws7 c.1 ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c7 ⟨c.1,by omega⟩))).card:=by
  have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
  let cF : Fin 7:=⟨c.1,by omega⟩
  have hhit_f : ∀ f∈Fcols,∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧(A.1∩cS c3 (c7 cF)).Nonempty:=by
    intro f hf
    obtain ⟨hvS,hcond⟩:=hFcols f hf
    have hne : c7 f≠c7 cF:=fun heq=>hv_notc (heq ▸ hvS)
    rcases hcond with hsz1 | hw2 | ⟨hw3,A,hAc,hvA,hA4⟩
    · have hcard1 : (Finset.univ.filter fun B : ↑L3=>c3 B=c7 f).card=1:=(hszs7 f).trans hsz1
      obtain ⟨A,hAuniq⟩:=card_eq_one.mp hcard1
      have hcA : c3 A=c7 f:=by
        have : A∈Finset.univ.filter fun B : ↑L3=>c3 B=c7 f:=by rw [hAuniq];exact mem_singleton_self A
        exact (mem_filter.mp this).2
      have hvA : v∈A.1:=by
        obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
        have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 f:=mem_filter.mpr ⟨mem_univ _,hBc⟩
        rw [hAuniq,mem_singleton] at this;exact this ▸ hvB
      obtain ⟨B2,hB2c,hAB2⟩:=wSI hL3_ge3 c3 hne_all hwsq (c7 f) A hAuniq (c7 cF) hne
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hcA,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
    · obtain ⟨A,hAc,hvA⟩:=mcS.mp hvS
      have hA3 : 3≤ A.1.card:=hL3_ge3 A.1 A.2
      obtain ⟨B2,hB2c,hAB2⟩:=hwsq (c7 f) (c7 cF) hne A hAc (by rw [hws7 f,hws7 cF];dsimp only [cF];omega)
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hAc,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
    · obtain ⟨B2,hB2c,hAB2⟩:=hwsq (c7 f) (c7 cF) hne A hAc (by rw [hws7 f,hws7 cF,hA4];dsimp only [cF];omega)
      obtain ⟨u,hu⟩:=hAB2
      exact ⟨A,hAc,hvA,u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B2,hB2c,(mem_inter.mp hu).2⟩⟩⟩
  let pick (f : Fin 7) : B13:=if h : f∈Fcols then (hhit_f f h).choose.1 else ∅
  have hpick_inj : Set.InjOn pick (Fcols : Set (Fin 7)):=by
    intro f1 h1 f2 h2 heq
    have hf1 : f1∈Fcols:=Finset.mem_coe.mp h1
    have hf2 : f2∈Fcols:=Finset.mem_coe.mp h2
    dsimp only [pick] at heq;rw [dif_pos hf1,dif_pos hf2] at heq
    have h1c:=(hhit_f f1 hf1).choose_spec.1
    have h2c:=(hhit_f f2 hf2).choose_spec.1
    exact hc7_inj (h1c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans h2c))
  let Fhit : Finset B13:=Fcols.image pick
  have hFhit_card : Fhit.card=Fcols.card:=card_image_of_injOn hpick_inj
  have hFsub : Fhit⊆(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=fun b hb=>by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hb
    dsimp only [pick];rw [dif_pos hf]
    exact mem_filter.mpr ⟨hL3_def ▸ (hhit_f f hf).choose.2,(hhit_f f hf).choose_spec.2.1⟩
  have hFint : ∀ b∈Fhit,(b∩cS c3 (c7 cF)).Nonempty:=fun b hb=>by
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hb
    dsimp only [pick];rw [dif_pos hf]
    exact (hhit_f f hf).choose_spec.2.2
  have hav:=avail_ge_d2_add_hits_sub_ws L hlin (cS c3 (c7 cF)) v hv_notc Fhit hFsub hFint
  rw [hFhit_card,hws7 cF] at hav
  exact hav
private lemma exists_cLast_u01_swap (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 7)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz5 : szs7 5=1) (hsz6 : szs7 6=1)
    (hu01_le2 : (13 : ℤ) - (ws7 0 : ℤ) - (ws7 1 : ℤ)+((szs7 0*szs7 1 : ℕ) : ℤ)≤ 2) :
    ((cS c3 (c7 6))∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1)))).card≤ 1∨
    ((cS c3 (c7 5))∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1)))).card≤ 1:=by
  let U:=(Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1))
  have hU_le2 : U.card≤ 2:=by
    have hne01 : c7 0≠c7 1:=fun h=>by have:=hc7_inj h;exact absurd this (by decide)
    have hint : (cS c3 (c7 0)∩cS c3 (c7 1)).card≤ szs7 0*szs7 1:=by
      subst hL3_def
      have h1:=inter_colorSupp_le_mul_sz L hlin c3 (c7 0) (c7 1) hne01
      rw [hszs7 0,hszs7 1] at h1;exact h1
    have hmiss:=miss_colorSupp_card (cS c3 (c7 0)) (cS c3 (c7 1))
    rw [hws7 0,hws7 1] at hmiss
    simp only [Fin.val_zero,Fin.val_one] at hint hmiss
    dsimp only [U] at *
    omega
  obtain ⟨A5,hA5⟩:=card_eq_one.mp ((hszs7 5).trans hsz5)
  obtain ⟨A6,hA6⟩:=card_eq_one.mp ((hszs7 6).trans hsz6)
  have hS5 : cS c3 (c7 5)=A5.1:=by
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hB,hv⟩
      have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 5:=mem_filter.mpr ⟨mem_univ _,hB⟩
      rw [hA5,mem_singleton] at this;exact this ▸ hv
    · intro hv
      have hc5 : c3 A5=c7 5:=by
        have hmem : A5∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 5:=by rw [hA5];exact mem_singleton_self A5
        exact (mem_filter.mp hmem).2
      exact ⟨A5,hc5,hv⟩
  have hS6 : cS c3 (c7 6)=A6.1:=by
    ext v;simp only [mcS];constructor
    · rintro ⟨B,hB,hv⟩
      have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 6:=mem_filter.mpr ⟨mem_univ _,hB⟩
      rw [hA6,mem_singleton] at this;exact this ▸ hv
    · intro hv
      have hc6 : c3 A6=c7 6:=by
        have hmem : A6∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 6:=by rw [hA6];exact mem_singleton_self A6
        exact (mem_filter.mp hmem).2
      exact ⟨A6,hc6,hv⟩
  have hne56 : A6.1≠A5.1:=fun heq=>by
    have hc5 : c3 A5=c7 5:=by
      have hmem : A5∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 5:=by rw [hA5];exact mem_singleton_self A5
      exact (mem_filter.mp hmem).2
    have hc6 : c3 A6=c7 6:=by
      have hmem : A6∈Finset.univ.filter fun X : ↑L3=>c3 X=c7 6:=by rw [hA6];exact mem_singleton_self A6
      exact (mem_filter.mp hmem).2
    have h56:=hc6.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hc5)
    exact absurd (hc7_inj h56) (by decide)
  have hL3_sub : ∀ b∈L3,b∈L:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.1
  rw [hS6,hS5]
  exact exists_block_inter_le_one L hlin A6.1 A5.1 U (hL3_sub A6.1 A6.2) (hL3_sub A5.1 A5.2) hne56 hU_le2
private def pop6 (m6 : ℕ) : ℕ :=
  (List.range 6).countP fun c=>Nat.testBit m6 c
private def k7Bonus (szs7 ws7 : ℕ→ ℕ) (cb1 cb2 m6 sl b4id c : ℕ) : ℕ :=
  (List.range 7).countP fun f =>
    f != c &&
    (if f < 6 then Nat.testBit m6 f else Nat.beq sl 1) &&
    (Nat.beq (szs7 f) 1||Nat.ble (ws7 f) (ws7 c+2) ||
      (Nat.ble (ws7 f) (ws7 c+3) &&
        ((Nat.beq b4id 1&&Nat.beq f cb1)||(Nat.beq b4id 2&&Nat.beq f cb2))))
private noncomputable def mask6Of (p : Fin 6→ Prop) : ℕ :=
  ∑ c : Fin 6,if p c then 2 ^ c.1 else 0
private lemma mask6_rec (p : Fin 6→ Prop) :
    mask6Of p =
      (if p 0 then 1 else 0)+2*((if p 1 then 1 else 0)+2*((if p 2 then 1 else 0) +
      2*((if p 3 then 1 else 0)+2*((if p 4 then 1 else 0)+2*(if p 5 then 1 else 0))))):=by
  unfold mask6Of
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  have h3 : (3 : Fin 6).1=3:=rfl
  have h4 : (4 : Fin 6).1=4:=rfl
  have h5 : (5 : Fin 6).1=5:=rfl
  rw [h3,h4,h5]
  split_ifs <;> omega
private lemma mask6Of_lt (p : Fin 6→ Prop) : mask6Of p < 64:=by
  rw [mask6_rec];split_ifs <;> omega
private lemma tbM6 (p : Fin 6→ Prop) (c : Fin 6) :
    Nat.testBit (mask6Of p) c.1=true↔ p c:=by
  rw [mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    fin_cases c <;> simp [h0,h1,h2,h3,h4,h5] <;> decide
private lemma pop6_mask6Of (p : Fin 6→ Prop) :
    pop6 (mask6Of p)=(Finset.univ.filter fun c : Fin 6=>p c).card:=by
  have hcard : (Finset.univ.filter fun c : Fin 6=>p c).card =
      ∑ c : Fin 6,if p c then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hcard,Fin.sum_univ_six,pop6,mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    decide
private lemma d3_eq_color_count {L3 : Finset B13}
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7) (v : Fin 13) :
    (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)).card +
      (if v∈cS c3 (c7 6) then 1 else 0):=by
  have hc7_bij : Function.Bijective c7:=Finite.injective_iff_bijective.mp hc7_inj
  have hcard7 : (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card:=by
    refine Finset.card_bij (fun b hb=>(hc7_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
    · intro b hb
      have hsp:=(hc7_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
      exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,hsp.symm,(mem_filter.mp hb).2⟩⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1:=(hc7_bij.2 (c3 ⟨b₁,(mem_filter.mp hb₁).1⟩)).choose_spec
      have h2:=(hc7_bij.2 (c3 ⟨b₂,(mem_filter.mp hb₂).1⟩)).choose_spec
      have hc_eq : c3 ⟨b₁,(mem_filter.mp hb₁).1⟩=c3 ⟨b₂,(mem_filter.mp hb₂).1⟩:=by
        rw [← h1,← h2,heq]
      by_contra hne
      have hne' : (⟨b₁,(mem_filter.mp hb₁).1⟩ : ↑L3)≠⟨b₂,(mem_filter.mp hb₂).1⟩:=fun h=>hne (congrArg Subtype.val h)
      exact hc3 _ _ hne' ⟨v,mem_inter.mpr ⟨(mem_filter.mp hb₁).2,(mem_filter.mp hb₂).2⟩⟩ hc_eq
    · intro c hc
      obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
      refine ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,?_⟩
      have hsp:=(hc7_bij.2 (c3 B)).choose_spec
      exact hc7_inj (hsp.trans hBc)
  rw [hcard7]
  have hsplit : (Finset.univ.filter fun c : Fin 7=>v∈cS c3 (c7 c)).card =
      ∑ c : Fin 7,if v∈cS c3 (c7 c) then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hsplit6 : (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)).card =
      ∑ c : Fin 6,if v∈cS c3 (c7 ⟨c.1,by omega⟩) then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hsplit,hsplit6,Fin.sum_univ_castSucc]
  rfl
private def k7Rank (m6 sl b4id : ℕ) : ℕ :=
  let d3:=pop6 m6+sl
  let d4:=if b4id=0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let in0:=Nat.testBit m6 0
  if d2=12 then 0
  else if d2=10&&sl=1 then 1
  else if d2=10&&!in0 then 2
  else if d2=10 then 3
  else if d2=9&&!in0 then 4
  else if d2=9 then 5
  else if d2=8&&sl=1&&!in0 then 6
  else if d2=8&&sl=1 then 7
  else if d2=8&&!in0 then 8
  else if d2=8 then 9
  else 10
private lemma k7Rank_le_10 (m6 sl b4id : ℕ) : k7Rank m6 sl b4id≤ 10:=by
  unfold k7Rank
  by_cases h0 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=12
  · rw [if_pos h0];omega
  rw [if_neg h0]
  by_cases h1 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&(sl==1))=true
  · rw [if_pos (by simpa using h1)];omega
  rw [if_neg (by simpa using h1)]
  by_cases h2 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h2)];omega
  rw [if_neg (by simpa using h2)]
  by_cases h3 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=10
  · rw [if_pos h3];omega
  rw [if_neg h3]
  by_cases h4 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==9&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h4)];omega
  rw [if_neg (by simpa using h4)]
  by_cases h5 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=9
  · rw [if_pos h5];omega
  rw [if_neg h5]
  by_cases h6 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1)&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h6)];omega
  rw [if_neg (by simpa using h6)]
  by_cases h7 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1))=true
  · rw [if_pos (by simpa using h7)];omega
  rw [if_neg (by simpa using h7)]
  by_cases h8 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h8)];omega
  rw [if_neg (by simpa using h8)]
  by_cases h9 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=8
  · rw [if_pos h9];omega
  rw [if_neg h9]
private lemma k7Rank_eq_0 (m6 sl b4id : ℕ) (h : k7Rank m6 sl b4id=0) :
    12 - 2*(pop6 m6+sl) - (if b4id=0 then 0 else 1)=12:=by
  by_contra h0
  unfold k7Rank at h
  rw [if_neg h0] at h
  by_cases h1 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&(sl==1))=true
  · rw [if_pos (by simpa using h1)] at h;omega
  rw [if_neg (by simpa using h1)] at h
  by_cases h2 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h2)] at h;omega
  rw [if_neg (by simpa using h2)] at h
  by_cases h3 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=10
  · rw [if_pos h3] at h;omega
  rw [if_neg h3] at h
  by_cases h4 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==9&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h4)] at h;omega
  rw [if_neg (by simpa using h4)] at h
  by_cases h5 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=9
  · rw [if_pos h5] at h;omega
  rw [if_neg h5] at h
  by_cases h6 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1)&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h6)] at h;omega
  rw [if_neg (by simpa using h6)] at h
  by_cases h7 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1))=true
  · rw [if_pos (by simpa using h7)] at h;omega
  rw [if_neg (by simpa using h7)] at h
  by_cases h8 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h8)] at h;omega
  rw [if_neg (by simpa using h8)] at h
  by_cases h9 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=8
  · rw [if_pos h9] at h;omega
  rw [if_neg h9] at h;omega
private lemma k7Rank_eq_1 (m6 sl b4id : ℕ) (h : k7Rank m6 sl b4id=1) :
    12 - 2*(pop6 m6+sl) - (if b4id=0 then 0 else 1)=10∧sl=1:=by
  unfold k7Rank at h
  by_cases h0 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=12
  · rw [if_pos h0] at h;omega
  rw [if_neg h0] at h
  by_cases h1 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&(sl==1))=true
  · simpa [Bool.and_eq_true,beq_iff_eq] using h1
  rw [if_neg (by simpa using h1)] at h
  by_cases h2 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==10&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h2)] at h;omega
  rw [if_neg (by simpa using h2)] at h
  by_cases h3 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=10
  · rw [if_pos h3] at h;omega
  rw [if_neg h3] at h
  by_cases h4 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==9&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h4)] at h;omega
  rw [if_neg (by simpa using h4)] at h
  by_cases h5 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=9
  · rw [if_pos h5] at h;omega
  rw [if_neg h5] at h
  by_cases h6 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1)&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h6)] at h;omega
  rw [if_neg (by simpa using h6)] at h
  by_cases h7 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&(sl==1))=true
  · rw [if_pos (by simpa using h7)] at h;omega
  rw [if_neg (by simpa using h7)] at h
  by_cases h8 : ((12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)==8&&!m6.testBit 0)=true
  · rw [if_pos (by simpa using h8)] at h;omega
  rw [if_neg (by simpa using h8)] at h
  by_cases h9 : (12 - 2*(pop6 m6+sl) - if b4id=0 then 0 else 1)=8
  · rw [if_pos h9] at h;omega
  rw [if_neg h9] at h;omega
private def k7BaseSigOk (cb1 cb2 : ℕ) (szs7 ws7 : ℕ→ ℕ) (m6 sl b4id : ℕ) : Bool :=
  let d3:=pop6 m6+sl
  let d4:=if b4id=0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let active:=Nat.blt (if sl=1 then 5 else 6) d2
  let d3ok:=Nat.ble d3 5
  let colOk :=
    if b4id=0 then
      (List.range 6).all fun c=>!Nat.testBit m6 c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c)
    else
      let cb:=if b4id=1 then cb1 else cb2
      Nat.testBit m6 cb &&
      (List.range 6).all fun c=>c==cb||!Nat.testBit m6 c||Nat.blt (ws7 c - 3*szs7 c) (szs7 c)
  active&&d3ok&&colOk
private def k7ValidSigStd (cb1 cb2 mode : ℕ) (szs7 ws7 : ℕ→ ℕ) (m6 sl b4id : ℕ) (isS : Bool) : Bool :=
  let r:=k7Rank m6 sl b4id
  let modeOk :=
    if mode < 10 then
      if isS then r==mode
      else if mode=0 then Nat.blt 0 r
      else if mode=1 then Nat.blt 1 r
      else Nat.ble mode r
    else (!isS)&&(r==10)
  k7BaseSigOk cb1 cb2 szs7 ws7 m6 sl b4id&&modeOk
private lemma k7ValidSigStd_rank {cb1 cb2 mode : ℕ} {szs7 ws7 : ℕ→ ℕ} {m6 sl b4id : ℕ} {isS : Bool}
    (h : k7ValidSigStd cb1 cb2 mode szs7 ws7 m6 sl b4id isS=true) :
    (mode < 10→ (isS=true→ k7Rank m6 sl b4id=mode)∧(isS=false→ mode≤ k7Rank m6 sl b4id))∧
    (mode=10→ isS=false∧k7Rank m6 sl b4id=10):=by
  unfold k7ValidSigStd at h
  have hm : (if mode < 10 then if isS then k7Rank m6 sl b4id==mode
      else if mode=0 then Nat.blt 0 (k7Rank m6 sl b4id)
      else if mode=1 then Nat.blt 1 (k7Rank m6 sl b4id)
      else Nat.ble mode (k7Rank m6 sl b4id)
    else (!isS)&&(k7Rank m6 sl b4id==10))=true:=(Bool.and_eq_true _ _ |>.mp h).2
  constructor
  · intro hlt
    rw [if_pos hlt] at hm
    constructor
    · intro hs;rw [hs] at hm;simpa using hm
    · intro hf;rw [hf] at hm;simp only [Bool.false_eq_true,↓reduceIte] at hm
      split_ifs at hm <;> simp only [Nat.blt_eq,Nat.ble_eq] at hm <;> omega
  · intro h10;subst h10;simp only [lt_irrefl,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hm
    exact hm
private lemma sing3_other_d3_ge3 {L3 : Finset B13}
    (hL3_ge3 : ∀ b∈L3,3≤ b.card)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c : Fin 7) (hsz1 : (Finset.univ.filter fun B : ↑L3=>c3 B=c).card=1)
    (hw3 : (cS c3 c).card=3)
    (u v : Fin 13) (hu : u∈cS c3 c) (hv : v∈cS c3 c) (hne : v≠u)
    (hu1 : (L3.filter fun b=>u∈b).card=1) :
    3≤ (L3.filter fun b=>v∈b).card:=by
  obtain ⟨A,hA⟩:=card_eq_one.mp hsz1
  have hSc : cS c3 c=A.1:=by
    ext x;simp only [mcS];constructor
    · rintro ⟨B,hBc,hxB⟩
      have : B∈Finset.univ.filter fun X : ↑L3=>c3 X=c:=mem_filter.mpr ⟨mem_univ _,hBc⟩
      rw [hA,mem_singleton] at this;exact this ▸ hxB
    · intro hxA
      have hmem : A∈Finset.univ.filter fun X : ↑L3=>c3 X=c:=by rw [hA];exact mem_singleton_self A
      exact ⟨A,(mem_filter.mp hmem).2,hxA⟩
  have hA3 : A.1.card=3:=hSc ▸ hw3
  have huA : u∈A.1:=hSc ▸ hu
  have hvA : v∈A.1:=hSc ▸ hv
  have hsum:=wsq_singleton_d3_sum hL3_ge3 c3 hne_all hwsq c A hA
  have h1 : (A.1.erase u).card=2:=by rw [card_erase_of_mem huA,hA3]
  have hvE : v∈A.1.erase u:=mem_erase.mpr ⟨hne,hvA⟩
  have h2 : ((A.1.erase u).erase v).card=1:=by rw [card_erase_of_mem hvE,h1]
  obtain ⟨w,hw_eq⟩:=card_eq_one.mp h2
  have hsum_split : ∑ x∈A.1,((L3.filter fun b=>x∈b).card - 1) =
      ((L3.filter fun b=>u∈b).card - 1)+((L3.filter fun b=>v∈b).card - 1) +
      ((L3.filter fun b=>w∈b).card - 1):=by
    rw [← add_sum_erase _ _ huA,← add_sum_erase _ _ hvE,hw_eq,sum_singleton,add_assoc]
  have hw5:=hd3_le5 w
  omega
private lemma n4cS (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c7 : Fin 7→ Fin 7) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (v : Fin 13) (c : Fin 6) (hvS : v∈cS c3 (c7 ⟨c.1,by omega⟩))
    (hnot4 : ∀ B : ↑L3,c3 B=c7 ⟨c.1,by omega⟩→ v∈B.1→ B.1.card=3) :
    ws7 c.1 - 3*szs7 c.1 < szs7 c.1:=by
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  obtain ⟨A,hAc,hvA⟩:=mcS.mp hvS
  have hA3 : A.1.card=3:=hnot4 A hAc hvA
  let cF : Fin 7:=⟨c.1,by omega⟩
  let cls : Finset (↑L3):=Finset.univ.filter fun B : ↑L3=>c3 B=c7 cF
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=by
    intro B₁ h1 B₂ h2 hne
    show Disjoint B₁.1 B₂.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have h1c : c3 B₁=c7 cF:=(mem_filter.mp h1).2
    have h2c : c3 B₂=c7 cF:=(mem_filter.mp h2).2
    exact hc3 B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne_int) (h1c.trans h2c.symm)
  have hS_eq : cS c3 (c7 cF)=cls.biUnion fun B=>B.1:=by
    ext u;simp only [mcS,mem_biUnion,cls,mem_filter,mem_univ,true_and]
  have hw_eq : ws7 c.1=∑ B∈cls,B.1.card:=by
    have h1:=hws7 cF
    dsimp only [cF] at h1
    rw [← h1,hS_eq,card_biUnion hdisj]
  have hA_mem : A∈cls:=mem_filter.mpr ⟨mem_univ _,hAc⟩
  have hL3_sub : ∀ b∈L3,b∈L∧3≤ b.card:=fun b hb=>mem_filter.mp (hL3_def ▸ hb)
  have hsum_lt : ∑ B∈cls,B.1.card < 4*cls.card:=by
    have hlt_A : A.1.card < 4:=by omega
    have hle_all : ∀ B∈cls,B.1.card≤ 4:=fun B _=>hb4 B.1 (hL3_sub B.1 B.2).1
    have hlt:=Finset.sum_lt_sum hle_all ⟨A,hA_mem,hlt_A⟩
    rw [sum_const,smul_eq_mul,mul_comm] at hlt
    exact hlt
  have hsz_eq : cls.card=szs7 c.1:=by simpa [cls,cF] using hszs7 cF
  have hsum_ge : 3*cls.card≤ ∑ B∈cls,B.1.card:=by
    have hge_all : ∀ B∈cls,3≤ B.1.card:=fun B _=>(hL3_sub B.1 B.2).2
    calc 3*cls.card=∑ _B∈cls,3:=by rw [sum_const,smul_eq_mul,mul_comm]
      _≤ ∑ B∈cls,B.1.card:=sum_le_sum hge_all
  omega
set_option maxHeartbeats 600000 in
private theorem k7_max3_vact_base (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (cb1 cb2 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hcb1_lt : cb1 < 6) (hcb2_lt : cb2 < 6)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,by omega⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,by omega⟩) :
    let Vact : B13:=Finset.univ.filter fun v : Fin 13 =>
      (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card
    Disjoint Vact (b₁∩b₂)∧
    (∀ vstar : Option (Fin 13),∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
        else (if v∈cS c3 (c7 6) then 5 else 6))∧
    (∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)∧
    (∀ v : Fin 13,v∈Vact ↔
      (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card)∧
    (∀ v∈Vact,
      let m6:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
      let sl:=if v∈cS c3 (c7 6) then 1 else 0
      let b4id:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
      (L3.filter fun b=>v∈b).card=pop6 m6+sl∧
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(if b4id=0 then 0 else 1)∧
      (L.filter fun e=>e.card=2∧v∈e).card=12 - 2*(pop6 m6+sl) - (if b4id=0 then 0 else 1)∧
      k7BaseSigOk cb1 cb2 szs7 ws7 m6 sl b4id=true):=by
  intro Vact
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c7 6) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  have hVact_disj : Disjoint Vact (b₁∩b₂):=by
    rw [Finset.disjoint_left]
    intro v hvV hvI
    have hv1 : v∈b₁:=(mem_inter.mp hvI).1
    have hv2 : v∈b₂:=(mem_inter.mp hvI).2
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    have hd4_2 : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2:=by
      rw [hL4_eq]
      have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁,b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
        · exact fun h=>h.1
        · rintro (rfl | rfl);exact ⟨Or.inl rfl,hv1⟩;exact ⟨Or.inr rfl,hv2⟩
      rw [heq,card_pair hne12]
    have hd3_ge2 : 2≤ (L3.filter fun b=>v∈b).card:=by
      have hsub : ({b₁,b₂} : Finset B13)⊆L3.filter fun b=>v∈b:=by
        intro b hb;rcases mem_insert.mp hb with rfl | hb'
        · exact mem_filter.mpr ⟨hb₁3,hv1⟩
        · rw [mem_singleton.mp hb'];exact mem_filter.mpr ⟨hb₂3,hv2⟩
      exact (card_pair hne12).symm ▸ card_le_card hsub
    have hv_gt : (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card :=
      (mem_filter.mp hvV).2
    by_cases hsl6 : v∈cS c3 (c7 6)
    · obtain ⟨A6,hA6c,hvA6⟩:=mcS.mp hsl6
      have hneA1 : A6.1≠b₁:=fun h=>by
        have h1:=hA6c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb1)
        have h2:=congrArg Fin.val (hc7_inj h1);simp at h2;omega
      have hneA2 : A6.1≠b₂:=fun h=>by
        have h1:=hA6c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb2)
        have h2:=congrArg Fin.val (hc7_inj h1);simp at h2;omega
      have hd3_ge3 : 3≤ (L3.filter fun b=>v∈b).card:=by
        have hsub : ({A6.1,b₁,b₂} : Finset B13)⊆L3.filter fun b=>v∈b:=by
          intro b hb;rcases mem_insert.mp hb with rfl | hb'
          · exact mem_filter.mpr ⟨A6.2,hvA6⟩
          · rcases mem_insert.mp hb' with rfl | hb''
            · exact mem_filter.mpr ⟨hb₁3,hv1⟩
            · rw [mem_singleton.mp hb''];exact mem_filter.mpr ⟨hb₂3,hv2⟩
        have hc3' : ({A6.1,b₁,b₂} : Finset B13).card=3:=by
          rw [card_insert_of_notMem (by simp [hneA1,hneA2]),card_pair hne12]
        exact hc3' ▸ card_le_card hsub
      rw [if_pos hsl6] at hv_gt;rw [← hL3_def] at hdeg;omega
    · rw [if_neg hsl6] at hv_gt;rw [← hL3_def] at hdeg;omega
  have hnd_out : ∀ vstar : Option (Fin 13),∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
        else (if v∈cS c3 (c7 6) then 5 else 6):=fun vstar v hnv=>by
    have hle : (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c7 6) then 5 else 6:=by
      by_contra hlt;push Not at hlt;exact hnv (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    split_ifs at hle ⊢ <;> omega
  have hout_T6sl : ∀ v : Fin 13,v∉Vact →
      6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
        2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=fun v hnv=>by
    have hle : (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c7 6) then 5 else 6:=by
      by_contra hlt;push Not at hlt;exact hnv (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def] at hdeg
    split_ifs at hle ⊢ <;> omega
  have hVact_iff : ∀ v : Fin 13,v∈Vact ↔
      (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card:=fun v=>by
    simp [Vact]
  refine ⟨hVact_disj,hnd_out,hout_T6sl,hVact_iff,?_⟩
  intro v hv
  have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
  have hd3v : (L3.filter fun b=>v∈b).card=pop6 (m6 v)+sl v:=by
    rw [d3_eq_color_count c3 hc3 c7 hc7_inj v,pop6_mask6Of];dsimp only [sl]
    congr 1;congr 1;ext c;simp
  have hd4v : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=if b4id v=0 then 0 else 1:=by
    rw [hL4_eq];dsimp only [b4id]
    by_cases h1 : v∈b₁
    · have h2 : v∉b₂:=fun h2=>hnot12 ⟨h1,h2⟩
      have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
        · rintro ⟨rfl | rfl,hb⟩;rfl;exact absurd hb h2
        · rintro rfl;exact ⟨Or.inl rfl,h1⟩
      rw [heq,card_singleton];simp [h1]
    · by_cases h2 : v∈b₂
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · rintro ⟨rfl | rfl,hb⟩;exact absurd hb h1;rfl
          · rintro rfl;exact ⟨Or.inr rfl,h2⟩
        rw [heq,card_singleton];simp [h1,h2]
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
          rintro (rfl | rfl);exact h1;exact h2
        rw [heq,card_empty];simp [h1,h2]
  have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
  rw [← hL3_def,hd3v,hd4v] at hdeg
  have hd2v : (L.filter fun e=>e.card=2∧v∈e).card=12 - 2*(pop6 (m6 v)+sl v) - (if b4id v=0 then 0 else 1):=by omega
  have hact : (if sl v=1 then 5 else 6) < 12 - 2*(pop6 (m6 v)+sl v) - (if b4id v=0 then 0 else 1):=by
    have hv_gt:=(mem_filter.mp hv).2;rw [hd2v] at hv_gt
    dsimp only [sl] at hv_gt ⊢;by_cases hs : v∈cS c3 (c7 6)
    · simp only [if_pos hs,↓reduceIte] at hv_gt ⊢;exact hv_gt
    · simp only [if_neg hs,zero_ne_one,↓reduceIte] at hv_gt ⊢;exact hv_gt
  have hL3_sub : ∀ b∈L3,b∈L∧3≤ b.card:=fun b hb=>mem_filter.mp (hL3_def ▸ hb)
  have hd35 : pop6 (m6 v)+sl v≤ 5:=hd3v ▸ hd3_le5 v
  refine ⟨hd3v,hd4v,hd2v,?_⟩
  unfold k7BaseSigOk
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq]
  refine ⟨⟨hact,hd35⟩,?_⟩
  by_cases hb0 : b4id v=0
  · rw [if_pos hb0]
    simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq]
    have hn1 : v∉b₁:=by dsimp only [b4id] at hb0;by_contra h;rw [if_pos h] at hb0;omega
    have hn2 : v∉b₂:=by dsimp only [b4id] at hb0;by_contra h;rw [if_neg hn1,if_pos h] at hb0;omega
    intro c hc
    cases htb : Nat.testBit (m6 v) c
    · exact Or.inl rfl
    · refine Or.inr (n4cS L hL3_def b₁ b₂ hb₁4 hb₂4 hrest3 c3 hc3 c7 szs7 ws7 hszs7 hws7 v ⟨c,hc⟩
        ((tbM6 _ ⟨c,hc⟩).mp htb) fun B _ hvB=>?_)
      have hB:=hL3_sub B.1 B.2
      have hBne1 : B.1≠b₁:=fun h=>hn1 (h ▸ hvB)
      have hBne2 : B.1≠b₂:=fun h=>hn2 (h ▸ hvB)
      have:=hrest3 B.1 hB.1 hBne1 hBne2;omega
  · rw [if_neg hb0]
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
      Bool.not_eq_true',beq_iff_eq,Nat.blt_eq]
    by_cases hb1 : b4id v=1
    · rw [if_pos hb1]
      have hv1 : v∈b₁:=by dsimp only [b4id] at hb1;by_contra h;rw [if_neg h] at hb1;split_ifs at hb1 <;> omega
      have hn2 : v∉b₂:=fun h2=>hnot12 ⟨hv1,h2⟩
      have htb1 : Nat.testBit (m6 v) cb1=true :=
        (tbM6 _ ⟨cb1,hcb1_lt⟩).mpr (mcS.mpr ⟨⟨b₁,hb₁3⟩,hcb1,hv1⟩)
      refine ⟨htb1,fun c hc=>?_⟩
      by_cases hceq : c=cb1
      · exact Or.inl (Or.inl hceq)
      · cases htb : Nat.testBit (m6 v) c
        · exact Or.inl (Or.inr rfl)
        · refine Or.inr (n4cS L hL3_def b₁ b₂ hb₁4 hb₂4 hrest3 c3 hc3 c7 szs7 ws7 hszs7 hws7 v ⟨c,hc⟩
            ((tbM6 _ ⟨c,hc⟩).mp htb) fun B hBc hvB=>?_)
          have hB:=hL3_sub B.1 B.2
          have hBne1 : B.1≠b₁:=fun h=>hceq (by
            have h1:=hBc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb1)
            have h2:=congrArg Fin.val (hc7_inj h1);exact h2)
          have hBne2 : B.1≠b₂:=fun h=>hn2 (h ▸ hvB)
          have:=hrest3 B.1 hB.1 hBne1 hBne2;omega
    · rw [if_neg hb1]
      have hn1 : v∉b₁:=by dsimp only [b4id] at hb1;by_contra h;rw [if_pos h] at hb1;omega
      have hv2 : v∈b₂:=by dsimp only [b4id] at hb0;rw [if_neg hn1] at hb0;by_contra h;rw [if_neg h] at hb0;omega
      have htb2 : Nat.testBit (m6 v) cb2=true :=
        (tbM6 _ ⟨cb2,hcb2_lt⟩).mpr (mcS.mpr ⟨⟨b₂,hb₂3⟩,hcb2,hv2⟩)
      refine ⟨htb2,fun c hc=>?_⟩
      by_cases hceq : c=cb2
      · exact Or.inl (Or.inl hceq)
      · cases htb : Nat.testBit (m6 v) c
        · exact Or.inl (Or.inr rfl)
        · refine Or.inr (n4cS L hL3_def b₁ b₂ hb₁4 hb₂4 hrest3 c3 hc3 c7 szs7 ws7 hszs7 hws7 v ⟨c,hc⟩
            ((tbM6 _ ⟨c,hc⟩).mp htb) fun B hBc hvB=>?_)
          have hB:=hL3_sub B.1 B.2
          have hBne1 : B.1≠b₁:=fun h=>hn1 (h ▸ hvB)
          have hBne2 : B.1≠b₂:=fun h=>hceq (by
            have h1:=hBc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcb2)
            have h2:=congrArg Fin.val (hc7_inj h1);exact h2)
          have:=hrest3 B.1 hB.1 hBne1 hBne2;omega
set_option maxHeartbeats 600000 in
private theorem k7_max3_std_cascade (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hW12 : 12≤ (L3.biUnion id).card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (cb1 cb2 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hsz6 : szs7 6=1) (hw6 : ws7 6=3)
    (hcb1_lt : cb1 < 6) (hcb2_lt : cb2 < 6)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,by omega⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,by omega⟩)
    (hclose : ∀ (m : ℕ),m≤ 10 →
      ∀ (vstar : Option (Fin 13)) (Vact : B13),
        Disjoint Vact (b₁∩b₂) →
        (∀ v : Fin 13,v∉Vact →
          (L.filter fun e=>e.card=2∧v∈e).card ≤
            if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
            else (if v∈cS c3 (c7 6) then 5 else 6)) →
        (∀ v : Fin 13,v∉Vact →
          6+(if v∈cS c3 (c7 6) then 1 else 0) ≤
            2*(L3.filter fun b=>v∈b).card+((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) →
        (∀ v : Fin 13,v∈Vact ↔
          (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card) →
        (∀ v∈Vact,
          (L.filter fun e=>e.card=2∧v∈e).card =
            12 - 2*(pop6 (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)) +
              (if v∈cS c3 (c7 6) then 1 else 0)) - (if (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)=0 then 0 else 1)) →
        (∀ v∈Vact,
          (L3.filter fun b=>v∈b).card =
            pop6 (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)) +
              (if v∈cS c3 (c7 6) then 1 else 0)) →
        (∀ v∈Vact,
          k7ValidSigStd cb1 cb2 m szs7 ws7
            (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩))
            (if v∈cS c3 (c7 6) then 1 else 0)
            (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)
            (decide (vstar=some v))=true) →
        (decide (m < 10)=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1) →
        False) :
    False:=by
  let Vact : B13:=Finset.univ.filter fun v : Fin 13 =>
    (if v∈cS c3 (c7 6) then 5 else 6) < (L.filter fun e=>e.card=2∧v∈e).card
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c7 6) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  let rk (v : Fin 13) : ℕ:=k7Rank (m6 v) (sl v) (b4id v)
  obtain ⟨hVact_disj,hnd_out,hout_T6sl,hVact_iff,hbase_v⟩ :=
    k7_max3_vact_base L hL3_def hsize hlin hcov b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3_le5
      c3 hc3 c7 hc7_inj cb1 cb2 szs7 ws7 hszs7 hws7 hcb1_lt hcb2_lt hb₁3 hb₂3 hcb1 hcb2
  have huniq0 : ∀ u v : Fin 13,u∈Vact→ v∈Vact→ rk u=0→ rk v=0→ u=v:=by
    intro u v hu hv hru hrv
    by_contra hne
    have hd3_0 : ∀ x∈Vact,rk x=0→ (L3.filter fun b=>x∈b).card=0:=fun x hx hrx=>by
      have hb:=hbase_v x hx
      have h12:=k7Rank_eq_0 (m6 x) (sl x) (b4id x) hrx
      dsimp only [m6,sl] at h12
      rw [hb.1];omega
    have hu_notW : u∉L3.biUnion id:=by
      rw [mem_biUnion];rintro ⟨b,hb,hub⟩
      have hpos : 1≤ (L3.filter fun b=>u∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hub⟩⟩
      have:=hd3_0 u hu hru;omega
    have hv_notW : v∉L3.biUnion id:=by
      rw [mem_biUnion];rintro ⟨b,hb,hvb⟩
      have hpos : 1≤ (L3.filter fun b=>v∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hvb⟩⟩
      have:=hd3_0 v hv hrv;omega
    have hsub : L3.biUnion id⊆Finset.univ \ {u,v}:=fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,fun hmem=>by rcases mem_insert.mp hmem with rfl | h';exact hu_notW hx;exact hv_notW (mem_singleton.mp h' ▸ hx)⟩
    have hc:=card_le_card hsub
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,card_pair hne] at hc;omega
  have huniq1 : ∀ u v : Fin 13,u∈Vact→ v∈Vact→ rk u=1→ rk v=1→ u=v:=by
    intro u v hu hv hru hrv
    by_contra hne
    have hL3_ge3 : ∀ b∈L3,3≤ b.card:=fun b hb=>by rw [hL3_def,mem_filter] at hb;exact hb.2
    have hbu:=hbase_v u hu;have hbv:=hbase_v v hv
    have hu10:=k7Rank_eq_1 (m6 u) (sl u) (b4id u) hru
    have hv10:=k7Rank_eq_1 (m6 v) (sl v) (b4id v) hrv
    have huS : u∈cS c3 (c7 6):=by
      have hs:=hu10.2;dsimp only [sl] at hs;by_contra hnm;rw [if_neg hnm] at hs;omega
    have hvS : v∈cS c3 (c7 6):=by
      have hs:=hv10.2;dsimp only [sl] at hs;by_contra hnm;rw [if_neg hnm] at hs;omega
    have hv3:=sing3_other_d3_ge3 hL3_ge3 hd3_le5 c3 hne_all hwsq (c7 6)
      ((hszs7 6).trans hsz6) ((hws7 6).trans hw6) u v huS hvS (Ne.symm hne) (by rw [hbu.1];dsimp only [m6,sl] at hu10;omega)
    rw [hbv.1] at hv3;dsimp only [m6,sl] at hv10;omega
  by_cases hlt10 : ∃ v∈Vact,rk v < 10
  · let rks:=Vact.image rk
    have hrks_ne : rks.Nonempty:=by obtain ⟨v,hv,_⟩:=hlt10;exact ⟨rk v,mem_image_of_mem rk hv⟩
    let m:=rks.min' hrks_ne
    have hm_mem : m∈rks:=min'_mem rks hrks_ne
    obtain ⟨v0,hv0V,hrv0⟩:=mem_image.mp hm_mem
    have hm_le : ∀ v∈Vact,m≤ rk v:=fun v hv=>min'_le rks (rk v) (mem_image_of_mem rk hv)
    have hm_lt10 : m < 10:=by
      obtain ⟨v,hv,hlt⟩:=hlt10;exact lt_of_le_of_lt (hm_le v hv) hlt
    refine hclose m (by omega) (some v0) Vact hVact_disj (hnd_out (some v0)) hout_T6sl hVact_iff
      (fun v hv=>(hbase_v v hv).2.2.1) (fun v hv=>(hbase_v v hv).1) ?_ ?_
    · intro v hv
      have hb:=hbase_v v hv
      unfold k7ValidSigStd
      rw [Bool.and_eq_true]
      refine ⟨hb.2.2.2,?_⟩
      rw [if_pos hm_lt10]
      by_cases hveq : v0=v
      · subst hveq;simp only [decide_true,↓reduceIte,beq_iff_eq];exact hrv0
      · have hne : some v0≠some v:=fun h=>hveq (Option.some.inj h)
        rw [if_neg (by simp [hne])]
        have hle:=hm_le v hv
        by_cases hm0 : m=0
        · rw [if_pos hm0];simp only [Nat.blt_eq]
          by_contra h0;push Not at h0
          exact hne (congrArg some (huniq0 v0 v hv0V hv (hrv0.trans hm0) (Nat.le_zero.mp h0)))
        · rw [if_neg hm0]
          by_cases hm1 : m=1
          · rw [if_pos hm1];simp only [Nat.blt_eq]
            by_contra h1;push Not at h1
            have h1' : rk v≤ 1:=h1
            exact hne (congrArg some (huniq1 v0 v hv0V hv (hrv0.trans hm1) (by omega)))
          · rw [if_neg hm1];exact Nat.ble_eq.mpr hle
    · intro _
      have heq : Vact.filter (fun v=>decide (some v0=some v)=true)={v0}:=by
        ext v;simp only [mem_filter,decide_eq_true_eq,Option.some.injEq,mem_singleton]
        constructor;· exact fun h=>h.2.symm
        · rintro rfl;exact ⟨hv0V,rfl⟩
      rw [heq,card_singleton]
  · push Not at hlt10
    refine hclose 10 (le_refl 10) none Vact hVact_disj (hnd_out none) hout_T6sl hVact_iff
      (fun v hv=>(hbase_v v hv).2.2.1) (fun v hv=>(hbase_v v hv).1) ?_ (by intro h;exact absurd h (by decide))
    intro v hv
    have hb:=hbase_v v hv
    have hrk10 : rk v=10:=by
      have hge:=hlt10 v hv
      have hle : rk v≤ 10:=k7Rank_le_10 (m6 v) (sl v) (b4id v)
      omega
    unfold k7ValidSigStd
    rw [Bool.and_eq_true]
    refine ⟨hb.2.2.2,?_⟩
    simp only [lt_irrefl,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,reduceCtorEq,not_false_eq_true,beq_iff_eq,true_and]
    exact hrk10
private structure K7TRow where
  (d3 d4 sl nd m6 b4 : ℕ)
  (isS : Bool)
  (al pg : ℕ)
  (av0 pr0 sc0 x0 av1 pr1 sc1 x1 av2 pr2 sc2 x2 av3 pr3 sc3 x3 av4 pr4 sc4 x4 av5 pr5 sc5 x5 : ℕ)
private def K7TRow.cAllow (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.al c
private def K7TRow.cPairG (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.pg c
private def K7TRow.inC (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.m6 c
private def K7TRow.cAvf (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.av0 | 1=>t.av1 | 2=>t.av2 | 3=>t.av3 | 4=>t.av4 | _=>t.av5
private def K7TRow.cPrev (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.pr0 | 1=>t.pr1 | 2=>t.pr2 | 3=>t.pr3 | 4=>t.pr4 | _=>t.pr5
private def K7TRow.cSc (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.sc0 | 1=>t.sc1 | 2=>t.sc2 | 3=>t.sc3 | 4=>t.sc4 | _=>t.sc5
private def K7TRow.cX (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.x0 | 1=>t.x1 | 2=>t.x2 | 3=>t.x3 | 4=>t.x4 | _=>t.x5
private inductive FastCap where
  | univ (s : ℕ) (lam : List (ℕ × ℕ))
  | byHuc (get : ℕ→ ℕ→ ℕ × ℕ × List (ℕ × ℕ))
private def eRAN (nR0 : ℕ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (c : ℕ) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowAN r t
  else match r - nR0 with
    | 0=>(1,0)
    | 1=>(0,1)
    | 2=>(0,2*t.d3)
    | 3=>if t.inC c then (0,0) else (1,0)
    | 4=>if t.inC c then (0,0) else (0,1)
    | _=>(0,0)
private def extRowBNat (nR0 L3c n4 H uc : ℕ) (rowBN : ℕ→ ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowBN r
  else match r - nR0 with
    | 0=>(13 - H,0)
    | 1=>(0,13 - H)
    | 2=>(H*(H - 1),4*L3c+2*n4)
    | 3=>(uc,0)
    | 4=>(0,uc)
    | _=>(0,0)
private def dNL (f : ℕ→ ℕ × ℕ) : List (ℕ × ℕ)→ ℕ→ ℕ→ ℕ × ℕ
  | [],ap,an=>(ap,an)
  | (r,v) :: rest,ap,an =>
    match f r with
    | (p,n)=>dNL f rest (ap+v*p) (an+v*n)
private lemma sparseDot_foldl_shift__d2 (l : List (ℕ × ℕ)) (g : ℕ→ ℤ) (init : ℤ) :
    l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) init =
      init+l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) 0:=by
  induction l generalizing init with
  | nil=>simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih,ih (0+(hd.2 : ℤ)*g hd.1)]
    ring
private lemma dotNatLoop_spec (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) :
    ∀ (lam : List (ℕ × ℕ)) (ap an : ℕ),
      ((dNL f lam ap an).1 : ℤ) - ((dNL f lam ap an).2 : ℤ) =
        ((ap : ℤ) - (an : ℤ))+sDot lam g:=by
  intro lam
  induction lam with
  | nil=>intro ap an;simp [dNL,sDot]
  | cons hd tl ih =>
    intro ap an
    rcases hd with ⟨r,v⟩
    simp only [dNL,sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl g ((v : ℤ)*g r)]
    have h1:=ih (ap+v*(f r).1) (an+v*(f r).2)
    have h2:=hfg r
    rw [h1]
    unfold sDot
    push_cast
    rw [← h2];ring
private lemma dNLeq (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) (lam : List (ℕ × ℕ)) :
    ((dNL f lam 0 0).1 : ℤ) - ((dNL f lam 0 0).2 : ℤ)=sDot lam g:=by
  have h:=dotNatLoop_spec f g hfg lam 0 0
  linarith
private def checkInfeasFast (rows : List K7TRow) (nR0 L3c n4 H uc c : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  match lam with
  | []=>false
  | h :: tl =>
    let lamF:=h :: tl
    match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lamF 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      rows.all fun t =>
        match dNL (fun r=>eRAN nR0 rowAN c r t) lamF 0 0 with
        | (ap,an)=>Nat.ble an ap
private def checkCapFast (rows : List K7TRow) (nR0 L3c n4 D H uc c b s mu : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0 with
  | (bp,bn) =>
    Nat.ble (bp+mu*(H*(H - 1))) (bn+s*D*b+mu*(6*L3c+6*n4)) &&
    rows.all fun t =>
      match dNL (fun r=>eRAN nR0 rowAN c r t) lam 0 0 with
      | (ap,an) =>
        let df:=if Nat.blt 0 mu then uc - 1 - b - t.cPrev c else 0
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c - mu*df else 0
        Nat.ble (termA+mu*(4*t.d3+2*t.d4)+an) ap
private def checkUnivCapFast (rows : List K7TRow) (D c b s : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL rowBN lam 0 0 with
  | (bp,bn) =>
    Nat.ble bp (bn+s*D*b) &&
    rows.all fun t =>
      match dNL (fun r=>rowAN r t) lam 0 0 with
      | (ap,an) =>
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c else 0
        Nat.ble (termA+an) ap
private def checkAllCapFast (rows : List K7TRow) (nR0 L3c n4 D : ℕ) (wsN : ℕ→ ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap) : Bool :=
  ((List.range 14).all fun H =>
    match hInfeas H with
    | []=>true
    | lam =>
      (lam.all fun rv=>Nat.blt rv.1 (nR0+3)) &&
      checkInfeasFast rows nR0 L3c n4 H 0 0 rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range 14).all fun H =>
      match hInfeas H with
      | _ :: _=>true
      | [] =>
        let ucMax:=min (13 - H) ucLim
        (List.range (ucMax+1)).all fun uc =>
          match cHucInfeas c H uc with
          | []=>true
          | lam=>checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range ucLim).all fun b =>
      if Nat.blt 0 b&&!(Nat.beq (ucLim % 2) 0&&Nat.beq b (ucLim - 1)) then
        match capOf c b with
        | FastCap.univ s lam=>checkUnivCapFast rows D c b s rowAN rowBN lam
        | FastCap.byHuc get =>
          (List.range 14).all fun H =>
            match hInfeas H with
            | _ :: _=>true
            | [] =>
              let ucMax:=min (13 - H) ucLim
              (List.range (ucMax+1)).all fun uc =>
                if Nat.blt b uc then
                  match cHucInfeas c H uc with
                  | _ :: _=>true
                  | [] =>
                    match get H uc with
                    | (s,mu,lam) =>
                      if Nat.beq s 0 then
                        checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam
                      else
                        checkCapFast rows nR0 L3c n4 D H uc c b s mu rowAN rowBN lam
                else true
      else true)
private lemma extRowANat_spec (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ)
    (rows : List K7TRow) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c i : ℕ) (hi : i < rows.length)
    (hd3 : (rows.get ⟨i,hi⟩).d3=d3v i)
    (hinC : (rows.get ⟨i,hi⟩).inC c=inCB i c)
    (hrowA : ∀ r < nR0,((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (r : ℕ) :
    ((eRAN nR0 rowAN c r (rows.get ⟨i,hi⟩)).1 : ℤ) -
      ((eRAN nR0 rowAN c r (rows.get ⟨i,hi⟩)).2 : ℤ) =
      extRowA nR0 baseA d3v inCB c r i:=by
  unfold eRAN extRowA
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowA r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hd3 ⊢;simp [hd3]
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma extRowBNat_spec (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowB : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r) (r : ℕ) :
    ((extRowBNat nR0 L3c n4 H uc rowBN r).1 : ℤ) - ((extRowBNat nR0 L3c n4 H uc rowBN r).2 : ℤ) =
      extRowB nR0 L3c n4 H uc baseB r:=by
  unfold extRowBNat extRowB
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowB r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · simp
    · simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma sparseDot_congr {lam : List (ℕ × ℕ)} {f g : ℕ→ ℤ}
    (h : ∀ p∈lam,f p.1=g p.1) : sDot lam f=sDot lam g:=by
  induction lam with
  | nil=>rfl
  | cons hd tl ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl f,sparseDot_foldl_shift__d2 tl g,h hd List.mem_cons_self]
    congr 1
    exact ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
set_option maxHeartbeats 800000 in
private theorem hCapF (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 7)
    (cAct : Fin 6→ Fin 7)
    (ws : Fin 6→ ℕ) (wsN : ℕ→ ℕ)
    (hws : ∀ c : Fin 6,(cS c3 (cAct c)).card=ws c)
    (hwsN : ∀ c : Fin 6,wsN c.1=ws c)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (Vact : B13) (rows : List K7TRow) (nR0 D : ℕ)
    (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < rows.length)
    (rowD : ℕ→ K7TRow) (hrowD : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (cAct c))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (cAct c))
    (hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D)
    (hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true→ (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c)
    (havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (baseA : ℕ→ ℕ→ ℤ) (baseB : ℕ→ ℤ)
    (hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowA_eq : ∀ r < nR0,∀ i (hi : i < rows.length),((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (hrowA_ge : ∀ r≥ nR0,∀ i < rows.length,((rowAN r (rowD i)).1 : ℤ) - ((rowAN r (rowD i)).2 : ℤ)=baseA r i)
    (hrowB_eq : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hrowB_ge : ∀ r≥ nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap)
    (hchk : checkAllCapFast rows nR0 L3c n4 D wsN rowAN rowBN hInfeas cHucInfeas capOf=true) :
    ∀ c : Fin 6,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>(rowD (ty v)).cAllow c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          (rowD (ty v)).cPrev c.1≤ b),
        (rowD (ty v)).cX c.1≤ D*b:=by
  unfold checkAllCapFast at hchk
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hchk
  obtain ⟨⟨hChkH,hChkCHuc⟩,hChkCap⟩:=hchk
  let d3v : ℕ→ ℕ:=fun i=>(rowD i).d3
  let d4v : ℕ→ ℕ:=fun i=>(rowD i).d4
  let inCB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).inC c
  let allowB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).cAllow c
  let prevT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cPrev c
  let scT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cSc c
  let XT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cX c
  have hrowA_all : ∀ i (hi : i < rows.length) (r : ℕ),
      ((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i:=fun i hi r=>by
    by_cases hr : r < nR0
    · exact hrowA_eq r hr i hi
    · rw [← hrowD i hi];exact hrowA_ge r (by omega) i hi
  have hrowB_all : ∀ r : ℕ,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r:=fun r=>by
    by_cases hr : r < nR0
    · exact hrowB_eq r hr
    · exact hrowB_ge r (by omega)
  have hInfeas_sound : ∀ (c : Fin 6) (H uc : ℕ) (lam : List (ℕ × ℕ)),
      (∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v)≤ extRowB nR0 L3c n4 H uc baseB r) →
      checkInfeasFast rows nR0 L3c n4 H uc c.1 rowAN rowBN lam=true→ False:=by
    intro c H uc lam hext hci
    unfold checkInfeasFast at hci
    cases lam with
    | nil=>simp at hci
    | cons hd tl =>
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci
      obtain ⟨hrhs,hcols⟩:=hci
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext (hd :: tl) ?_ ?_
      · intro v hv
        have hi : ty v < rows.length:=hty_lt v hv
        have hmem : rows.get ⟨ty v,hi⟩∈rows:=List.get_mem rows ⟨ty v,hi⟩
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) hmem
        have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
          (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) (hd :: tl)
        omega
  intro c b hb1 hblt hev_skip
  have hcb_ok:=hChkCap c.1 c.2 b (by rw [hwsN c];exact hblt)
  have hcond : Nat.blt 0 b=true∧(!(Nat.beq ((13 - wsN c.1) % 2) 0&&Nat.beq b (13 - wsN c.1 - 1)))=true:=by
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff,Nat.blt_eq,hwsN c]
    refine ⟨by omega,?_⟩
    by_cases h1 : (13 - ws c) % 2=0
    · right;cases hb_eq : Nat.beq b (13 - ws c - 1);rfl
      exact absurd ⟨h1,Nat.beq_eq.mp hb_eq⟩ hev_skip
    · left;cases h1b : Nat.beq ((13 - ws c) % 2) 0;rfl
      exact absurd (Nat.beq_eq.mp h1b) h1
  rw [if_pos hcond] at hcb_ok
  let Ac : B13:=Vact.filter fun v=>allowB (ty v) c.1=true∧
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card - prevT (ty v) c.1≤ b
  have hAc_sub : Ac⊆Vact:=filter_subset _ _
  have hinAc : ∀ v∈Ac,(allowB (ty v) c.1&&Nat.ble (scT (ty v) c.1) b)=true:=by
    intro v hv
    obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
    have hi:=hty_lt v hvV
    have hsc:=hsc_le_avf (ty v) hi c.1 c.2 hal
    have hav:=havf v hvV c hal
    simp only [Bool.and_eq_true,Nat.ble_eq,allowB,scT,prevT] at hsc hav hle ⊢
    exact ⟨hal,by omega⟩
  cases hcap_eq : capOf c.1 b with
  | univ s_lam lam =>
    rw [hcap_eq] at hcb_ok
    unfold checkUnivCapFast at hcb_ok
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hcb_ok
    obtain ⟨hs_pos,hrhs,hcols⟩:=hcb_ok
    refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1) (fun _=>0) d3v d4v
      D b 0 0 0 (by simp) baseA baseB hbase s_lam 0 hs_pos lam ?_ ?_ ?_
    · intro v hvA
      have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hin:=hinAc v hvA
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
        rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
      have hXeq : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
      rw [if_pos hAeq,hXeq] at hcol
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((s_lam*XT (ty v) c.1 : ℕ) : ℤ)+((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by exact_mod_cast hcol
      simp only [zero_mul,Nat.sub_zero,Nat.cast_zero,add_zero]
      push_cast at hcolZ ⊢;linarith
    · intro v hvV _
      have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by
        have : (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 ≤
            (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1:=by omega
        exact_mod_cast this
      simp only [Nat.cast_zero,zero_mul,add_zero];linarith
    · have hdotB:=dNLeq rowBN baseB hrowB_all lam
      have hrhsZ : ((dNL rowBN lam 0 0).1 : ℤ)≤ ((dNL rowBN lam 0 0).2 : ℤ)+((s_lam*D*b : ℕ) : ℤ):=by
        exact_mod_cast hrhs
      push_cast at hrhsZ ⊢;linarith
  | byHuc get =>
    rw [hcap_eq] at hcb_ok
    let H : ℕ:=13 - Vact.card
    let uc : ℕ:=(Vact.filter fun v=>v∉cS c3 (cAct c)).card
    have hVact_le13 : Vact.card≤ 13:=(card_le_card (subset_univ Vact)).trans (by simp)
    have hH_lt14 : H < 14:=by omega
    have huc_le_Vact : uc≤ 13 - H:=by
      have : uc≤ Vact.card:=card_le_card (filter_subset _ _)
      omega
    have huc_le_ws : uc≤ 13 - ws c:=by
      have hsub : Vact.filter (fun v=>v∉cS c3 (cAct c))⊆Finset.univ \ cS c3 (cAct c) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hcard:=card_le_card hsub
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c] at hcard
      exact hcard
    have hAc_sub_uc : Ac⊆Vact.filter (fun v=>v∉cS c3 (cAct c)):=fun v hv=>by
      obtain ⟨hvV,hal,_⟩:=mem_filter.mp hv
      exact mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
    by_cases huc_le_b : uc≤ b
    · calc ∑ v∈Ac,XT (ty v) c.1
          ≤ ∑ _v∈Ac,D:=sum_le_sum fun v hv=>hXT_le (ty v) (hty_lt v (hAc_sub hv)) c.1 c.2
        _=D*Ac.card:=by rw [sum_const,smul_eq_mul,mul_comm]
        _≤ D*uc:=Nat.mul_le_mul_left D (card_le_card hAc_sub_uc)
        _≤ D*b:=Nat.mul_le_mul_left D huc_le_b
    have hb_lt_uc : b < uc:=by omega
    have hext_rows : ∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v) ≤
        extRowB nR0 L3c n4 H uc baseB r:=by
      intro r;unfold extRowA extRowB
      by_cases hr0 : r < nR0
      · simp only [hr0,↓reduceIte];exact hbase r
      simp only [hr0,↓reduceIte]
      by_cases h0 : r=nR0
      · simp only [h0,↓reduceIte,sum_const,nsmul_eq_mul,mul_one];omega
      simp only [h0,↓reduceIte]
      by_cases h1 : r=nR0+1
      · simp only [h1,↓reduceIte,sum_const,nsmul_eq_mul,mul_neg_one];omega
      simp only [h1,↓reduceIte]
      by_cases h2 : r=nR0+2
      · simp only [h2,↓reduceIte]
        have hrb:=hrow_L3_bound L hsize hlin hcov hb4 Vact
        have hVeq : ∑ v∈Vact,(-2*(d3v (ty v) : ℤ)) =
            -2*((∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card : ℕ) : ℤ):=by
          rw [← mul_sum,Nat.cast_sum]
          congr 1;exact sum_congr rfl fun v hv=>by rw [hd3 v hv]
        rw [hVeq]
        dsimp only at hrb;rw [hL3c,hn4] at hrb
        change 4*L3c+2*n4≤ 2*(∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card)+H*(H - 1) at hrb
        omega
      simp only [h2,↓reduceIte]
      have hnotc_card : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)=(uc : ℤ):=by
        have hfilt : Vact.filter (fun v=>¬ inCB (ty v) c.1=true)=Vact.filter (fun v=>v∉cS c3 (cAct c)):=by
          ext v;simp only [mem_filter]
          exact ⟨fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mpr hm)⟩,
                 fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mp hm)⟩⟩
        rw [sum_ite,sum_const_zero,zero_add,hfilt,sum_const,nsmul_eq_mul,mul_one]
      by_cases h3 : r=nR0+3
      · simp only [h3,↓reduceIte,hnotc_card];exact le_rfl
      simp only [h3,↓reduceIte]
      by_cases h4 : r=nR0+4
      · simp only [h4,↓reduceIte]
        have hneg : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else -1) =
            -(∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)):=by
          rw [← sum_neg_distrib];exact sum_congr rfl fun v _=>by split_ifs <;> simp
        rw [hneg,hnotc_card]
      · simp [h4]
    cases hh_eq : hInfeas H with
    | cons hd tl =>
      have hh_ok:=hChkH H hH_lt14
      rw [hh_eq] at hh_ok
      simp only [Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hh_ok
      obtain ⟨hlt3,hci0⟩:=hh_ok
      exfalso
      unfold checkInfeasFast at hci0
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci0
      obtain ⟨hrhs,hcols⟩:=hci0
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext_rows (hd :: tl) ?_ ?_
      · intro v hv
        have hi:=hty_lt v hv
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
        have hdot:=dNLeq (fun r=>eRAN nR0 rowAN 0 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB 0 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        have hcg : sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v)) =
            sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v)) :=
          sparseDot_congr fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowA
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H 0 rowBN)
          (extRowB nR0 L3c n4 H 0 baseB) (extRowBNat_spec nR0 L3c n4 H 0 baseB rowBN hrowB_eq) (hd :: tl)
        have hcg : sDot (hd :: tl) (extRowB nR0 L3c n4 H 0 baseB) =
            sDot (hd :: tl) (extRowB nR0 L3c n4 H uc baseB) :=
          sparseDot_congr fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowB
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
    | nil =>
      have huc_lt : uc < min (13 - H) (13 - wsN c.1)+1:=by rw [hwsN c];omega
      cases hchu_eq : cHucInfeas c.1 H uc with
      | cons hd tl =>
        have hchu_ok:=hChkCHuc c.1 c.2 H hH_lt14
        rw [hh_eq] at hchu_ok
        simp only [List.all_eq_true,List.mem_range] at hchu_ok
        have hchu_uc:=hchu_ok uc huc_lt
        rw [hchu_eq] at hchu_uc
        exact absurd (hInfeas_sound c H uc (hd :: tl) hext_rows hchu_uc) id
      | nil =>
        simp only [List.all_eq_true,List.mem_range] at hcb_ok
        have hslice:=hcb_ok H hH_lt14
        rw [hh_eq] at hslice
        simp only [List.all_eq_true,List.mem_range] at hslice
        have hslice_uc:=hslice uc huc_lt
        rw [if_pos (by simp [Nat.blt_eq,hb_lt_uc]),hchu_eq] at hslice_uc
        rcases hget : get H uc with ⟨s_lam,mu,lam⟩
        rw [hget] at hslice_uc
        by_cases hs0 : s_lam=0
        · rw [if_pos (by simp [Nat.beq_eq,hs0])] at hslice_uc
          exact absurd (hInfeas_sound c H uc lam hext_rows hslice_uc) id
        · rw [if_neg (by simp [Nat.beq_eq,hs0])] at hslice_uc
          unfold checkCapFast at hslice_uc
          simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hslice_uc
          obtain ⟨hs_pos,hrhs,hcols⟩:=hslice_uc
          have hPAA : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1)+(6*L3c+6*n4) ≤
              ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1):=by
            have hbc:=bc_pen_ordered_pairs_bound L hsize hlin hcov hb4 Vact
            dsimp only at hbc;rw [hL3c,hn4] at hbc
            have hsum_d : ∑ v∈Vact,(4*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
                2*((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) =
                ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) :=
              sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
            have hdf_le : ∀ v∈Ac,uc - 1 - b - prevT (ty v) c.1 ≤
                (Vact.filter fun w=>nL2R L v w).card:=by
              intro v hv
              obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
              let U:=Vact.filter fun w=>w∉cS c3 (cAct c)
              have hvU : v∈U:=mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
              have hUe : (U.erase v).card=uc - 1:=card_erase_of_mem hvU
              have hpart : ((U.erase v).filter fun w=>nL2R L v w).card +
                  ((U.erase v).filter fun w=>¬ nL2R L v w).card=uc - 1:=by
                rw [Finset.card_filter_add_card_filter_not,hUe]
              have hsub1 : (U.erase v).filter (fun w=>nL2R L v w)⊆Vact.filter (fun w=>nL2R L v w) :=
                fun w hw=>mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp hw).1).2).1,(mem_filter.mp hw).2⟩
              have hsub2 : ((U.erase v).filter fun w=>¬ nL2R L v w).card ≤
                  (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card:=by
                let f : Fin 13→ B13:=fun w=>{v,w}
                have hinj : Set.InjOn f (((U.erase v).filter fun w=>¬ nL2R L v w : Finset (Fin 13)) : Set (Fin 13)):=by
                  intro w1 hw1 w2 hw2 heq
                  have hne1 : w1≠v:=(mem_erase.mp (mem_filter.mp hw1).1).1
                  have hm : w1∈({v,w2} : B13):=by
                    have h1 : w1∈f w1:=mem_insert_of_mem (mem_singleton_self w1)
                    rw [heq] at h1;exact h1
                  rcases mem_insert.mp hm with rfl | hm2
                  · exact absurd rfl hne1
                  · exact mem_singleton.mp hm2
                have himg : ((U.erase v).filter fun w=>¬ nL2R L v w).image f ⊆
                    L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c)):=by
                  intro e he
                  obtain ⟨w,hw,rfl⟩:=mem_image.mp he
                  obtain ⟨hwUe,hnotR⟩:=mem_filter.mp hw
                  obtain ⟨hwne,hwU⟩:=mem_erase.mp hwUe
                  obtain ⟨_,hw_nc⟩:=mem_filter.mp hwU
                  have hv_nc:=hallow_disj v hvV c hal
                  unfold nL2R at hnotR;push Not at hnotR
                  obtain ⟨e',he'L,he'2,hve',hwe'⟩:=hnotR hwne.symm
                  have heq_e : {v,w}=e':=eq_of_subset_of_card_le
                    (fun x hx=>by rcases mem_insert.mp hx with rfl | hx';exact hve';rw [mem_singleton.mp hx'];exact hwe')
                    (by rw [he'2,card_pair hwne.symm])
                  refine mem_filter.mpr ⟨show ({v,w} : B13)∈L from heq_e.symm ▸ he'L,card_pair hwne.symm,mem_insert_self v {w},
                    disjoint_left.mpr fun x hx hxc=>?_⟩
                  rcases mem_insert.mp hx with rfl | hx'
                  · exact hv_nc hxc
                  · rw [mem_singleton.mp hx'] at hxc;exact hw_nc hxc
                calc ((U.erase v).filter fun w=>¬ nL2R L v w).card
                    = (((U.erase v).filter fun w=>¬ nL2R L v w).image f).card:=(card_image_of_injOn hinj).symm
                  _≤ _:=card_le_card himg
              have h1:=card_le_card hsub1
              omega
            have hsum_le : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1) ≤
                ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card :=
              (sum_le_sum hdf_le).trans (sum_le_sum_of_subset hAc_sub)
            rw [hsum_d] at hbc
            change _+(6*L3c+6*n4)≤ _+H*(H - 1) at hbc
            omega
          refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1)
            (fun i=>uc - 1 - b - prevT i c.1) d3v d4v D b L3c n4 H hPAA
            (extRowA nR0 baseA d3v inCB c.1) (extRowB nR0 L3c n4 H uc baseB) hext_rows
            s_lam mu hs_pos lam ?_ ?_ ?_
          · intro v hvA
            have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hin:=hinAc v hvA
            have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
            have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
              rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            have hXe : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            have hpe : (rows.get ⟨ty v,hi⟩).cPrev c.1=prevT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            rw [if_pos hAeq,hd3e,hd4e,hXe,hpe] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : (s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1)) +
                mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by
              by_cases hmu0 : mu=0
              · subst hmu0;simp at hcol ⊢;omega
              · have hmup : 0 < mu:=by omega
                rw [if_pos hmup] at hcol;exact hcol
            have hcolZ : (((s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1) : ℕ) : ℤ) +
                ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ)) ≤
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · intro v hvV _
            have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hdot:=dNLeq (fun r=>eRAN nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            rw [hd3e,hd4e] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by omega
            have hcolZ : ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ) ≤
                ((dNL (fun r=>eRAN nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
              (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) lam
            have hrhsZ : ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).1 : ℤ) +
                ((mu*(H*(H - 1)) : ℕ) : ℤ) ≤
                ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).2 : ℤ) +
                ((s_lam*D*b : ℕ) : ℤ)+((mu*(6*L3c+6*n4) : ℕ) : ℤ):=by
              exact_mod_cast hrhs
            push_cast at hrhsZ ⊢;linarith
private def k7In7Row123 (t : K7TRow) (c : ℕ) : Bool :=
  if Nat.blt c 6 then t.inC c else Nat.beq t.sl 1
private def s123AN (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  if Nat.blt r 8 then
    match r with
    | 0=>(1,0)
    | 1=>(t.d3,0)
    | 2=>(t.d4,0)
    | 3=>(5,t.d3)
    | 4=>(1,t.d4)
    | 5=>(t.sl,0)
    | 6=>if Nat.beq t.d4 0 then (1,0) else (0,0)
    | _=>if Nat.beq t.d4 0 then (5,t.d3) else (0,0)
  else if Nat.blt r 36 then
    let c1:=(r - 8) / 4
    let sub:=(r - 8) % 4
    let b1:=k7In7Row123 t c1
    match sub with
    | 0=>if b1 then (1,0) else (0,0)
    | 1=>if b1 then (0,0) else (1,0)
    | 2=>if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 3&&b1 then
        if Nat.beq t.d3 1 then (2,0) else if Nat.beq t.d3 2 then (1,0) else (0,0)
      else (0,0)
    | _=>if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 4&&b1 then
        if Nat.beq t.d3 1 then (1,0) else (0,0)
      else (0,0)
  else if Nat.blt r 120 then
    let p:=(r - 36) / 4
    let sub:=(r - 36) % 4
    let (c1,c2):=k7Pair p
    let b1:=k7In7Row123 t c1
    let b2:=k7In7Row123 t c2
    match sub with
    | 0=>if b1&&b2 then (1,0) else (0,0)
    | 1=>if (!b1)&&(!b2) then (1,0) else (0,0)
    | 2=>if Nat.beq (szs7 c1) 1&&b1&&(!b2) then (1,0) else (0,0)
    | _=>if Nat.beq (szs7 c2) 1&&b2&&(!b1) then (1,0) else (0,0)
  else if Nat.blt r 123 then
    if Nat.beq r 120 then if useU01&&Nat.beq t.sl 1&&(!t.inC 0)&&(!t.inC 1) then (1,0) else (0,0)
    else if Nat.beq r 121 then if hasStar&&t.isS then (1,0) else (0,0)
    else if hasStar&&t.isS then (0,1) else (0,0)
  else (0,0)
private def s123BN (L3c wl cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r 8 then
    match r with
    | 0=>(13,I)
    | 1=>(3*L3c+2,2*I)
    | 2=>(8,2*I)
    | 3=>(63,3*L3c)
    | 4=>(6,0)
    | 5=>(wl,0)
    | 6=>(5+I,0)
    | _=>(5*(5+I)+2,L3c)
  else if Nat.blt r 36 then
    let c1:=(r - 8) / 4
    let sub:=(r - 8) % 4
    match sub with
    | 0=>(ws7 c1,if !(Nat.beq cb1 cb2)&&(Nat.beq c1 cb1||Nat.beq c1 cb2) then I else 0)
    | 1=>(13,ws7 c1)
    | 2=>(if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 3 then 2 else 0,0)
    | _=>(if Nat.beq (szs7 c1) 1&&Nat.beq (ws7 c1) 4 then 2 else 0,0)
  else if Nat.blt r 120 then
    let p:=(r - 36) / 4
    let sub:=(r - 36) % 4
    let (c1,c2):=k7Pair p
    match sub with
    | 0=>(szs7 c1*szs7 c2,if !(Nat.beq cb1 cb2)&&Nat.beq c1 cb1&&Nat.beq c2 cb2 then I else 0)
    | 1=>(13+szs7 c1*szs7 c2,ws7 c1+ws7 c2)
    | 2=>if Nat.beq (szs7 c1) 1 then (ws7 c1,1) else (0,0)
    | _=>if Nat.beq (szs7 c2) 1 then (ws7 c2,1) else (0,0)
  else if Nat.blt r 123 then
    if Nat.beq r 120 then (if useU01 then 1 else 0,0)
    else if Nat.beq r 121 then (if hasStar then 1 else 0,0)
    else (0,if hasStar then 1 else 0)
  else (0,0)
private lemma k7In7Row123_eq (rowD : ℕ→ K7TRow) (i c : ℕ) :
    k7In7Row123 (rowD i) c=k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i c:=by
  unfold k7In7Row123 k7In7
  by_cases h : c < 6
  · simp [Nat.blt_eq,h]
  · simp [Nat.blt_eq,h]
set_option maxHeartbeats 600000 in
private lemma k7Std123RowAN_spec (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool)
    (rowD : ℕ→ K7TRow) (r i : ℕ) :
    ((s123AN szs7 ws7 useU01 hasStar r (rowD i)).1 : ℤ) -
      ((s123AN szs7 ws7 useU01 hasStar r (rowD i)).2 : ℤ) =
      k7BaseA szs7 ws7 useU01 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
        (fun j=>(rowD j).sl) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS) r i:=by
  unfold s123AN k7BaseA
  by_cases h8 : r < 8
  · simp only [Nat.blt_eq,h8,decide_true,↓reduceIte,k7BaseA0]
    match r with
    | 0=>simp
    | 1=>simp
    | 2=>simp
    | 3=>simp
    | 4=>simp
    | 5=>simp
    | 6=>by_cases hd : (rowD i).d4=0 <;> simp [Nat.beq_eq,hd]
    | n+7=>by_cases hd : (rowD i).d4=0 <;> simp [Nat.beq_eq,hd]
  · simp only [Nat.blt_eq,h8,decide_false,Bool.false_eq_true,↓reduceIte]
    by_cases h36 : r < 36
    · simp only [h36,decide_true,↓reduceIte,k7BaseA1,k7In7Row123_eq]
      match (r - 8) % 4 with
      | 0=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;> simp
      | 1=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;> simp
      | 2 =>
        by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=3 <;>
          cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;>
          by_cases hd1 : (rowD i).d3=1 <;> by_cases hd2 : (rowD i).d3=2 <;>
          simp [Nat.beq_eq,h1,h2,hd1,hd2]
      | n+3 =>
        by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=4 <;>
          cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i ((r - 8) / 4) <;>
          by_cases hd1 : (rowD i).d3=1 <;>
          simp [Nat.beq_eq,h1,h2,hd1]
    · simp only [h36,decide_false,Bool.false_eq_true,↓reduceIte]
      by_cases h120 : r < 120
      · simp only [h120,decide_true,↓reduceIte,k7BaseA2,k7In7Row123_eq]
        match (r - 36) % 4 with
        | 0=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;> simp
        | 1=>cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;> simp
        | 2=>by_cases hs : szs7 (k7Pair ((r - 36) / 4)).1=1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;>
            simp [Nat.beq_eq,hs]
        | n+3=>by_cases hs : szs7 (k7Pair ((r - 36) / 4)).2=1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).1 <;>
            cases k7In7 (fun j k=>(rowD j).inC k) (fun j=>(rowD j).sl) i (k7Pair ((r - 36) / 4)).2 <;>
            simp [Nat.beq_eq,hs]
      · simp only [h120,decide_false,Bool.false_eq_true,↓reduceIte]
        by_cases h123 : r < 123
        · simp only [h123,decide_true,↓reduceIte,k7BaseA3,k7In7]
          have hr : r=120∨r=121∨r=122:=by omega
          rcases hr with rfl | rfl | rfl
          · cases useU01 <;> cases (rowD i).inC 0 <;> cases (rowD i).inC 1 <;>
              by_cases hs : (rowD i).sl=1 <;> simp [Nat.beq_eq,hs]
          · cases hasStar <;> by_cases hs : (rowD i).isS=true <;> simp [hs]
          · cases hasStar <;> by_cases hs : (rowD i).isS=true <;> simp [hs]
        · simp only [h123,decide_false,Bool.false_eq_true,↓reduceIte,k7BaseA3]
          obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 123≤ r by omega)
          have h120 : 123+k≠120:=by omega
          have h121 : 123+k≠121:=by omega
          have h122 : 123+k≠122:=by omega
          simp [h120,h121,h122]
set_option maxHeartbeats 600000 in
private lemma k7Std123RowBN_spec (L3c wl cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ) (useU01 hasStar : Bool) (r : ℕ) :
    ((s123BN L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r).1 : ℤ) -
      ((s123BN L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r).2 : ℤ) =
      k7BaseB L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r:=by
  unfold s123BN k7BaseB
  by_cases h8 : r < 8
  · simp only [Nat.blt_eq,h8,decide_true,↓reduceIte,k7BaseB0]
    match r with
    | 0=>simp
    | 1=>push_cast;ring
    | 2=>push_cast;ring
    | 3=>push_cast;ring
    | 4=>simp
    | 5=>simp
    | 6=>push_cast;ring
    | n+7=>push_cast;ring
  · simp only [Nat.blt_eq,h8,decide_false,Bool.false_eq_true,↓reduceIte]
    by_cases h36 : r < 36
    · simp only [h36,decide_true,↓reduceIte,k7BaseB1]
      match (r - 8) % 4 with
      | 0=>by_cases hcb : cb1=cb2 <;> by_cases h1 : (r - 8) / 4=cb1 <;>
          by_cases h2 : (r - 8) / 4=cb2 <;> simp [Nat.beq_eq,hcb,h1,h2]
      | 1=>simp
      | 2=>by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=3 <;>
          simp [Nat.beq_eq,h1,h2]
      | n+3=>by_cases h1 : szs7 ((r - 8) / 4)=1 <;> by_cases h2 : ws7 ((r - 8) / 4)=4 <;>
          simp [Nat.beq_eq,h1,h2]
    · simp only [h36,decide_false,Bool.false_eq_true,↓reduceIte]
      by_cases h120 : r < 120
      · simp only [h120,decide_true,↓reduceIte,k7BaseB2]
        have hm0123 : (r - 36) % 4=0∨(r - 36) % 4=1∨(r - 36) % 4=2∨(r - 36) % 4=3:=by omega
        rcases hm0123 with hm | hm | hm | hm <;> rw [hm]
        · by_cases hcb : cb1=cb2 <;> by_cases h1 : (k7Pair ((r - 36) / 4)).1=cb1 <;>
            by_cases h2 : (k7Pair ((r - 36) / 4)).2=cb2 <;> simp [Nat.beq_eq,hcb,h1,h2]
        · push_cast;ring
        · by_cases hs : szs7 (k7Pair ((r - 36) / 4)).1=1 <;> simp [Nat.beq_eq,hs]
        · by_cases hs : szs7 (k7Pair ((r - 36) / 4)).2=1 <;> simp [Nat.beq_eq,hs]
      · simp only [h120,decide_false,Bool.false_eq_true,↓reduceIte]
        by_cases h123 : r < 123
        · simp only [h123,decide_true,↓reduceIte,k7BaseB3]
          have hr : r=120∨r=121∨r=122:=by omega
          rcases hr with rfl | rfl | rfl
          · cases useU01 <;> simp
          · cases hasStar <;> simp
          · cases hasStar <;> simp
        · simp only [h123,decide_false,Bool.false_eq_true,↓reduceIte,k7BaseB3]
          obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 123≤ r by omega)
          have h120 : 123+k≠120:=by omega
          have h121 : 123+k≠121:=by omega
          have h122 : 123+k≠122:=by omega
          simp [h120,h121,h122]
private def checkK7SigTableStd123 (rows : List K7TRow) (cb1 cb2 : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ) : Bool :=
  let nTF:=rows.length
  let rowD (i : ℕ) : K7TRow:=rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  (List.range 64).all fun m6 =>
  (List.range 2).all fun sl =>
  (List.range 3).all fun b4id =>
  [false,true].all fun isS =>
    if validSig m6 sl b4id isS then
      let i:=tyOf m6 sl b4id isS
      let t:=rowD i
      let d3:=pop6 m6+sl
      let d4:=if b4id=0 then 0 else 1
      let d2:=12 - 2*d3 - d4
      let rem:=if isS then (if sl=1 then 6 else 7) else (if sl=1 then 5 else 6)
      Nat.blt i nTF &&
      Nat.beq t.d3 d3 &&
      Nat.beq t.d4 d4 &&
      Nat.beq t.sl sl &&
      (t.isS==isS) &&
      Nat.ble (d2 - t.nd) rem &&
      (List.range 6).all fun c =>
        (t.inC c==Nat.testBit m6 c) &&
        (if t.cAllow c then
          (!Nat.testBit m6 c) &&
          Nat.ble (t.cAvf c) (d2+k7Bonus szs7 ws7 cb1 cb2 m6 sl b4id c - ws7 c)
        else true)
    else true
set_option maxHeartbeats 800000 in
private theorem close_k7_max3_fast_std123_mode (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter (fun b=>3≤ b.card),a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 7) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hne_all : ∀ c : Fin 7,∃ B : ↑L3,c3 B=c)
    (hwsq : ∀ c₁ c₂ : Fin 7,c₁≠c₂→ ∀ A : ↑L3,c3 A=c₁ →
      (cS c3 c₁).card≤ (cS c3 c₂).card+A.1.card - 1 →
      ∃ B : ↑L3,c3 B=c₂∧(A.1∩B.1).Nonempty)
    (c7 : Fin 7→ Fin 7) (hc7_inj : Function.Injective c7)
    (L3c wl cb1 cb2 I : ℕ) (szs7 ws7 : ℕ→ ℕ)
    (hL3c : L3.card=L3c) (hL3_ge2 : 2≤ L3c)
    (hszs7 : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c3 B=c7 c).card=szs7 c.1)
    (hws7 : ∀ c : Fin 7,(cS c3 (c7 c)).card=ws7 c.1)
    (hwl : ws7 6=wl) (hwl_lt7 : wl < 7)
    (hcb1_lt : cb1 < 7) (hcb2_lt : cb2 < 7)
    (hb₁3 : b₁∈L3) (hb₂3 : b₂∈L3)
    (hcb1 : c3 ⟨b₁,hb₁3⟩=c7 ⟨cb1,hcb1_lt⟩)
    (hcb2 : c3 ⟨b₂,hb₂3⟩=c7 ⟨cb2,hcb2_lt⟩)
    (hI : (b₁∩b₂).card=I)
    (vstar : Option (Fin 13)) (Vact : B13)
    (hVact_disj : Disjoint Vact (b₁∩b₂))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
        else (if v∈cS c3 (c7 6) then 5 else 6))
    (useU01 hasStar : Bool)
    (hU01 : useU01=true →
      ((cS c3 (c7 6))∩((Finset.univ \ cS c3 (c7 0))∩(Finset.univ \ cS c3 (c7 1)))).card≤ 1)
    (rows : List K7TRow) (D : ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ)) (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ)) (capOf : ℕ→ ℕ→ FastCap)
    (hvalid : ∀ v∈Vact,
      validSig (mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩))
        (if v∈cS c3 (c7 6) then 1 else 0)
        (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)
        (decide (vstar=some v))=true)
    (hstar_card : hasStar=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1)
    (hsig : checkK7SigTableStd123 rows cb1 cb2 szs7 ws7 validSig tyOf=true)
    (hflow : checkFlowTableForced 6 rows.length D
      (fun i=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).nd)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cAllow c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cPairG c)
      (fun _ _=>false)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cAvf c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cPrev c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cSc c)
      (fun i c=>(rows.getD i ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩).cX c)=true)
    (hcap_chk : checkAllCapFast rows 123 L3c 2 D ws7
      (s123AN szs7 ws7 useU01 hasStar)
      (s123BN L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar)
      hInfeas cHucInfeas capOf=true) :
    False:=by
  let dflt : K7TRow:=⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  let rowD (i : ℕ) : K7TRow:=rows.getD i dflt
  have hrowD_eq : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩:=fun i hi=>by
    dsimp only [rowD];simp [List.getD_eq_getElem?_getD,hi]
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hn4 : (L.filter fun b=>b.card=4).card=2:=by rw [hL4_eq,card_pair hne12]
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c3 (c7 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c7 6) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  let isS (v : Fin 13) : Bool:=decide (vstar=some v)
  let ty (v : Fin 13) : ℕ:=tyOf (m6 v) (sl v) (b4id v) (isS v)
  have hsig_v : ∀ v∈Vact,
      let i:=ty v
      let t:=rowD i
      let d3:=pop6 (m6 v)+sl v
      let d4:=if b4id v=0 then 0 else 1
      let d2:=12 - 2*d3 - d4
      let rem:=if isS v then (if sl v=1 then 6 else 7) else (if sl v=1 then 5 else 6)
      i < rows.length∧t.d3=d3∧t.d4=d4∧t.sl=sl v∧t.isS=isS v∧d2 - t.nd≤ rem∧
      ∀ c : Fin 6,t.inC c.1=Nat.testBit (m6 v) c.1∧
        (t.cAllow c.1=true→ Nat.testBit (m6 v) c.1=false∧
          t.cAvf c.1≤ d2+k7Bonus szs7 ws7 cb1 cb2 (m6 v) (sl v) (b4id v) c.1 - ws7 c.1):=by
    intro v hv
    have hm_lt : m6 v < 64:=mask6Of_lt _
    have hsl_lt : sl v < 2:=by dsimp only [sl];split_ifs <;> omega
    have hb4_lt : b4id v < 3:=by dsimp only [b4id];split_ifs <;> omega
    have hval:=hvalid v hv
    have hchk:=hsig
    unfold checkK7SigTableStd123 at hchk
    simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hchk
    have h1:=hchk (m6 v) hm_lt (sl v) hsl_lt (b4id v) hb4_lt (isS v) (by cases isS v <;> simp)
    rw [if_pos hval] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,beq_iff_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at h1
    refine ⟨h1.1.1.1.1.1.1,h1.1.1.1.1.1.2,h1.1.1.1.1.2,h1.1.1.1.2,h1.1.1.2,h1.1.2,fun c=>?_⟩
    have hc:=h1.2 c.1 c.2
    refine ⟨hc.1,fun hal=>?_⟩
    have hc2:=hc.2;rw [if_pos hal] at hc2
    simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq] at hc2
    exact hc2
  have hd3_v : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=pop6 (m6 v)+sl v:=fun v _=>by
    rw [d3_eq_color_count c3 hc3 c7 hc7_inj v,pop6_mask6Of];dsimp only [sl]
    congr 1;congr 1;ext c;simp
  have hd4_v : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=if b4id v=0 then 0 else 1:=by
    intro v hv
    have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
    rw [hL4_eq];dsimp only [b4id]
    by_cases h1 : v∈b₁
    · have h2 : v∉b₂:=fun h2=>hnot12 ⟨h1,h2⟩
      have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
        · rintro ⟨rfl | rfl,hb⟩;rfl;exact absurd hb h2
        · rintro rfl;exact ⟨Or.inl rfl,h1⟩
      rw [heq,card_singleton];simp [h1]
    · by_cases h2 : v∈b₂
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · rintro ⟨rfl | rfl,hb⟩;exact absurd hb h1;rfl
          · rintro rfl;exact ⟨Or.inr rfl,h2⟩
        rw [heq,card_singleton];simp [h1,h2]
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
          rintro (rfl | rfl);exact h1;exact h2
        rw [heq,card_empty];simp [h1,h2]
  have hd3_eq : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3:=fun v hv =>
    (hd3_v v hv).trans (hsig_v v hv).2.1.symm
  have hd4_eq : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4:=fun v hv =>
    (hd4_v v hv).trans (hsig_v v hv).2.2.1.symm
  have hd4_le1 : ∀ v∈Vact,(rowD (ty v)).d4≤ 1:=fun v hv=>by
    rw [(hsig_v v hv).2.2.1];split_ifs <;> omega
  have hsl_eq : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c3 (c7 6) then 1 else 0:=fun v hv =>
    (hsig_v v hv).2.2.2.1
  have hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (c7 ⟨c.1,by omega⟩):=fun v hv c=>by
    rw [((hsig_v v hv).2.2.2.2.2.2 c).1,tbM6]
  have hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (c7 ⟨c.1,by omega⟩):=fun v hv c hal hm=>by
    have htb:=(((hsig_v v hv).2.2.2.2.2.2 c).2 hal).1
    have ht:=(tbM6 (fun c' : Fin 6=>v∈cS c3 (c7 ⟨c'.1,by omega⟩)) c).mpr hm
    rw [ht] at htb;exact absurd htb (by decide)
  have hstar_card' : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1:=fun hs=>by
    have heq : Vact.filter (fun v=>(rowD (ty v)).isS=true)=Vact.filter (fun v=>decide (vstar=some v)=true):=by
      ext v;simp only [mem_filter]
      exact ⟨fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.1).symm.trans h⟩,
        fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.1).trans h⟩⟩
    rw [heq];exact hstar_card hs
  have havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c7 ⟨c.1,by omega⟩))).card:=by
    intro v hv c hal
    have hv_notc:=hallow_disj v hv c hal
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    let predN (f : ℕ) : Bool :=
      f != c.1 &&
      (if f < 6 then Nat.testBit (m6 v) f else Nat.beq (sl v) 1) &&
      (Nat.beq (szs7 f) 1||Nat.ble (ws7 f) (ws7 c.1+2) ||
        (Nat.ble (ws7 f) (ws7 c.1+3) &&
          ((Nat.beq (b4id v) 1&&Nat.beq f cb1)||(Nat.beq (b4id v) 2&&Nat.beq f cb2))))
    let Fcols : Finset (Fin 7):=Finset.univ.filter fun f : Fin 7=>predN f.1=true
    have hFcols_card : Fcols.card=k7Bonus szs7 ws7 cb1 cb2 (m6 v) (sl v) (b4id v) c.1:=by
      unfold k7Bonus
      have h1 : Fcols.card=∑ f : Fin 7,if predN f.1=true then 1 else 0:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have hcp : ∀ (g : ℕ→ Bool),(List.range 7).countP g=∑ f : Fin 7,if g f.1=true then 1 else 0:=fun g=>by
        rw [Fin.sum_univ_seven]
        simp only [List.range_succ,List.range_zero,List.nil_append,List.countP_append,List.countP_cons,
          List.countP_nil,Fin.val_zero,Fin.val_one,Fin.val_two]
        have h3 : (3 : Fin 7).1=3:=rfl;have h4 : (4 : Fin 7).1=4:=rfl
        have h5 : (5 : Fin 7).1=5:=rfl;have h6 : (6 : Fin 7).1=6:=rfl
        rw [h3,h4,h5,h6];simp only [Nat.zero_add]
      exact h1.trans (hcp predN).symm
    have hFcols_ok : ∀ f∈Fcols,v∈cS c3 (c7 f)∧
        (szs7 f.1=1∨ws7 f.1≤ ws7 c.1+2∨
          (ws7 f.1≤ ws7 c.1+3∧∃ A : ↑L3,c3 A=c7 f∧v∈A.1∧A.1.card=4)):=by
      intro f hf
      have hp : predN f.1=true:=(mem_filter.mp hf).2
      dsimp only [predN] at hp
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Nat.beq_eq,Nat.ble_eq] at hp
      have hv_in : v∈cS c3 (c7 f):=by
        by_cases hlt : f.1 < 6
        · rw [if_pos hlt] at hp
          exact (tbM6 (fun c' : Fin 6=>v∈cS c3 (c7 ⟨c'.1,by omega⟩)) ⟨f.1,hlt⟩).mp hp.1.2
        · rw [if_neg hlt] at hp
          have hf6 : f=6:=Fin.ext (by omega)
          subst hf6
          have hsl1 : sl v=1:=Nat.beq_eq.mp hp.1.2
          dsimp only [sl] at hsl1;by_contra hnm;rw [if_neg hnm] at hsl1;omega
      refine ⟨hv_in,?_⟩
      rcases hp.2 with (hsz1 | hw2) | ⟨hw3,hb4f⟩
      · exact Or.inl hsz1
      · exact Or.inr (Or.inl hw2)
      · refine Or.inr (Or.inr ⟨hw3,?_⟩)
        rcases hb4f with ⟨hb1,hf1⟩ | ⟨hb2,hf2⟩
        · have hvb1 : v∈b₁:=by dsimp only [b4id] at hb1;by_contra hnm;rw [if_neg hnm] at hb1;split_ifs at hb1 <;> omega
          have hfeq : f=⟨cb1,hcb1_lt⟩:=Fin.ext hf1
          exact ⟨⟨b₁,hb₁3⟩,hfeq ▸ hcb1,hvb1,hb₁4⟩
        · have hvb2 : v∈b₂:=by
            dsimp only [b4id] at hb2
            by_cases h1' : v∈b₁
            · rw [if_pos h1'] at hb2;omega
            · rw [if_neg h1'] at hb2;by_contra hnm;rw [if_neg hnm] at hb2;omega
          have hfeq : f=⟨cb2,hcb2_lt⟩:=Fin.ext hf2
          exact ⟨⟨b₂,hb₂3⟩,hfeq ▸ hcb2,hvb2,hb₂4⟩
    have hwsq_av:=wsq_avail_k7 L hL3_def hlin c3 hne_all hwsq c7 hc7_inj szs7 ws7 hszs7 hws7 v c hv_notc Fcols hFcols_ok
    have hav_le:=(((hsig_v v hv).2.2.2.2.2.2 c).2 hal).2
    rw [← hFcols_card] at hav_le
    omega
  have hnd_Vact : ∀ v∈Vact,(L.filter fun e=>e.card=2∧v∈e).card - (rowD (ty v)).nd ≤
      if vstar=some v then (if v∈cS c3 (c7 6) then 6 else 7)
      else (if v∈cS c3 (c7 6) then 5 else 6):=by
    intro v hv
    have hdeg:=deg_identity_12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hrem:=(hsig_v v hv).2.2.2.2.2.1
    dsimp only [isS,sl] at hrem hdeg
    by_cases hvs : vstar=some v <;> by_cases hslm : v∈cS c3 (c7 6) <;>
      simp [hvs,hslm] at hrem hdeg ⊢ <;> omega
  have hFlow_unp:=hflow
  unfold checkFlowTableForced at hFlow_unp
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow_unp
  have hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D:=fun i hi c hc =>
    ((hFlow_unp.2 i hi).2 c hc).1.1
  have hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true →
      (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c:=fun i hi c hc hal=>by
    have h1:=((hFlow_unp.2 i hi).2 c hc).2
    rw [if_pos hal] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h1
    exact h1.1.2
  let baseA : ℕ→ ℕ→ ℤ :=
    k7BaseA szs7 ws7 useU01 hasStar (fun j=>(rowD j).d3) (fun j=>(rowD j).d4)
      (fun j=>(rowD j).sl) (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS)
  let baseB : ℕ→ ℤ:=k7BaseB L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar
  have hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r :=
    k7BRS L hL3_def hlin b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3_le5
      c3 hne_all hwsq c7 hc7_inj L3c wl cb1 cb2 I szs7 ws7 hL3c hL3_ge2 hszs7 hws7 hwl
      hcb1_lt hcb2_lt hb₁3 hb₂3 hcb1 hcb2 hI Vact hVact_disj useU01 hasStar hU01
      ty (fun j=>(rowD j).d3) (fun j=>(rowD j).d4) (fun j=>(rowD j).sl)
      (fun j c=>(rowD j).inC c) (fun j=>(rowD j).isS)
      hd3_eq hd4_eq hd4_le1 hsl_eq hinCB hstar_card'
  subst hL3_def
  have hcap:=hCapF L hsize hlin hcov hb4 c3 (fun c : Fin 6=>c7 ⟨c.1,by omega⟩)
    (fun c : Fin 6=>ws7 c.1) ws7 (fun c=>hws7 ⟨c.1,by omega⟩) (fun _=>rfl)
    L3c 2 hL3c hn4 Vact rows 123 D ty (fun v hv=>(hsig_v v hv).1)
    rowD hrowD_eq hd3_eq hd4_eq hinCB hallow_disj hXT_le hsc_le_avf havf
    baseA baseB hbase
    (s123AN szs7 ws7 useU01 hasStar)
    (s123BN L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar)
    (fun r _ i hi=>by rw [← hrowD_eq i hi];exact k7Std123RowAN_spec szs7 ws7 useU01 hasStar rowD r i)
    (fun r _ i _=>k7Std123RowAN_spec szs7 ws7 useU01 hasStar rowD r i)
    (fun r _=>k7Std123RowBN_spec L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r)
    (fun r _=>k7Std123RowBN_spec L3c wl cb1 cb2 I szs7 ws7 useU01 hasStar r)
    hInfeas cHucInfeas capOf hcap_chk
  exact cDSF L hMcore (m:=6) (by decide)
    c3 hc3 (c7 6) (fun c : Fin 6=>c7 ⟨c.1,by omega⟩)
    (fun a b h=>Fin.ext (by have:=congrArg Fin.val (hc7_inj h);exact this))
    (fun c h=>by have h1:=congrArg Fin.val (hc7_inj h);dsimp only at h1;exact absurd h1 (by have:=c.2;omega))
    (fun c : Fin 6=>ws7 c.1) (fun c=>hws7 ⟨c.1,by omega⟩)
    (by rw [hws7 6];exact show ws7 6 < 13 - 6 by rw [hwl];omega)
    vstar Vact rows.length D ty (fun v hv=>(hsig_v v hv).1)
    (fun i=>(rowD i).nd) (fun i c=>(rowD i).cAllow c) (fun i c=>(rowD i).cPairG c) (fun _ _=>false)
    (fun i c=>(rowD i).cAvf c) (fun i c=>(rowD i).cPrev c) (fun i c=>(rowD i).cSc c) (fun i c=>(rowD i).cX c)
    hflow hnd_Vact hnd_out hallow_disj havf hcap
private def pairsOf : List ℕ→ List (ℕ × ℕ)
  | r :: v :: rest=>(r,v) :: pairsOf rest
  | _=>[]
private abbrev p:=pairsOf
private abbrev Fu:=FastCap.univ
private abbrev Fb:=FastCap.byHuc
end K7Eng

namespace K7Leaf
open Finset K7Eng
open scoped Classical
private abbrev P := List (ℕ × ℕ)
private abbrev T := true
private abbrev F := false
private abbrev rD : K7TRow := ⟨0,0,0,0,0,0,F,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
private def p_sz : ℕ → ℕ | 0=>3 | 1=>2 | 2=>2 | 3=>2 | 4=>1 | 5=>1 | 6=>1 | _=>0
private def p_ws : ℕ → ℕ | 0=>9 | 1=>7 | 2=>6 | 3=>6 | 4=>4 | 5=>3 | 6=>3 | _=>0

private def k7RankTbl (d2 : ℕ) (isSl in0 : Bool) : ℕ :=
  match d2, isSl, in0 with
  | 12, _, _ => 0
  | 10, true, _ => 1
  | 10, false, false => 2
  | 10, false, true => 3
  | 9, _, false => 4
  | 9, _, true => 5
  | 8, true, false => 6
  | 8, true, true => 7
  | 8, false, false => 8
  | 8, false, true => 9
  | _, _, _ => 10

private lemma k7Rank_eq_tbl (m6 sl b4 : ℕ) :
    k7Rank m6 sl b4 = k7RankTbl (12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1)) (decide (sl = 1)) (m6.testBit 0) := by
  have hd : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ≤ 12 := by omega
  unfold k7Rank; dsimp only
  generalize 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = d2 at hd ⊢
  generalize m6.testBit 0 = i
  by_cases hs : sl = 1
  · subst hs; interval_cases d2 <;> cases i <;> rfl
  · simp only [hs, decide_false]; interval_cases d2 <;> cases i <;> rfl

private lemma d2_of_rank_le3 {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 ≤ 3) :
    10 ≤ 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> omega

private lemma rank_le3_of_d2_ge10 {m6 sl b4 : ℕ}
    (h10 : 10 ≤ 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1))
    (hne11 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ≠ 11) :
    k7Rank m6 sl b4 ≤ 3 := by
  have hd : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ≤ 12 := by omega
  rw [k7Rank_eq_tbl]
  generalize 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = d2 at h10 hne11 hd ⊢
  interval_cases d2 <;> try exact absurd rfl hne11
  all_goals (cases decide (sl = 1) <;> cases m6.testBit 0 <;> decide)

private lemma rank_le1_of_b01 {m6 sl b4 : ℕ}
    (h : 11 ≤ 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ∨
      (12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 10 ∧ sl = 1))
    (hne11 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ≠ 11) :
    k7Rank m6 sl b4 ≤ 1 := by
  have hd : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) ≤ 12 := by omega
  rw [k7Rank_eq_tbl]
  rcases h with h11 | ⟨h10, hs1⟩
  · have h12 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 12 := by omega
    rw [h12]; cases decide (sl = 1) <;> cases m6.testBit 0 <;> decide
  · rw [h10, hs1]; cases m6.testBit 0 <;> decide

private lemma b01_of_rank_le1 {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 ≤ 1) :
    12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 12 ∨
    (12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 10 ∧ sl = 1) := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> simp_all <;> omega

private lemma rank_eq_2_spec {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 = 2) :
    12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 10 ∧ sl ≠ 1 ∧ m6.testBit 0 = false := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> simp_all

private lemma rank_eq_3_spec {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 = 3) :
    12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 10 ∧ sl ≠ 1 ∧ m6.testBit 0 = true := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> simp_all

private lemma rank_eq_45_spec {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 = 4 ∨ k7Rank m6 sl b4 = 5) :
    12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 9 := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> simp_all

private lemma rank_eq_67_spec {m6 sl b4 : ℕ} (h : k7Rank m6 sl b4 = 6 ∨ k7Rank m6 sl b4 = 7) :
    12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 8 ∧ sl = 1 := by
  rw [k7Rank_eq_tbl] at h; unfold k7RankTbl at h
  split at h <;> simp_all

private lemma rank_eq_2_of_spec {m6 sl b4 : ℕ}
    (h10 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 10) (hsl : sl ≠ 1) (hn0 : m6.testBit 0 = false) :
    k7Rank m6 sl b4 = 2 := by
  rw [k7Rank_eq_tbl, h10, hn0]; simp [hsl, k7RankTbl]

private lemma rank_le5_of_d2_9 {m6 sl b4 : ℕ} (h9 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 9) :
    k7Rank m6 sl b4 ≤ 5 := by
  rw [k7Rank_eq_tbl, h9]; cases decide (sl = 1) <;> cases m6.testBit 0 <;> decide

private lemma rank_le7_of_d2_8_sl1 {m6 sl b4 : ℕ}
    (h8 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 8) (hs1 : sl = 1) :
    k7Rank m6 sl b4 ≤ 7 := by
  rw [k7Rank_eq_tbl, h8, hs1]; cases m6.testBit 0 <;> decide

private lemma rank_le9_of_d2_8 {m6 sl b4 : ℕ} (h8 : 12 - 2 * (pop6 m6 + sl) - (if b4 = 0 then 0 else 1) = 8) :
    k7Rank m6 sl b4 ≤ 9 := by
  rw [k7Rank_eq_tbl, h8]; cases decide (sl = 1) <;> cases m6.testBit 0 <;> decide

private lemma k7RankTbl_pos_of_ne12 (d2 : ℕ) (hsl b0 : Bool) (h : d2 ≠ 12) : 0 < k7RankTbl d2 hsl b0 := by
  unfold k7RankTbl; split <;> simp_all

private lemma k7RankTbl_eq10_of_le7 (d2 : ℕ) (hsl b0 : Bool) (h : d2 ≤ 7) : k7RankTbl d2 hsl b0 = 10 := by
  unfold k7RankTbl; split <;> omega

private lemma no_star_kill (f : ℕ → ℕ → ℕ → Bool → Bool)
    (hchk : (List.range 64).all (fun m6 => (List.range 2).all (fun sl => (List.range 3).all (fun b4 => !f m6 sl b4 true))) = true)
    {m6 sl b4 : ℕ} (hm6 : m6 < 64) (hsl : sl < 2) (hb4 : b4 < 3) (h : f m6 sl b4 true = true) : False := by
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hchk
  have := hchk m6 hm6 sl hsl b4 hb4; rw [h] at this; exact Bool.noConfusion this

private lemma filter_some_card_one (Vact : B13) (v0 : Fin 13) (hv0 : v0 ∈ Vact) :
    (Vact.filter fun v => decide (some v0 = some v) = true).card = 1 := by
  have heq : Vact.filter (fun v => decide (some v0 = some v) = true) = {v0} := by
    ext v; simp only [mem_filter, decide_eq_true_eq, Option.some.injEq, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hv0, rfl⟩⟩
  rw [heq, card_singleton]

private lemma d2_ne_11_of_vact {L3 : Finset B13} {b₁ b₂ : B13} {c3 : ↑L3 → Fin 7} {c7 : Fin 7 → Fin 7}
    (hb₁3 : b₁ ∈ L3) (hb₂3 : b₂ ∈ L3)
    (v : Fin 13)
    (hd3v : (L3.filter fun b => v ∈ b).card =
      pop6 (mask6Of fun c : Fin 6 => v ∈ cS c3 (c7 ⟨c.1, by omega⟩)) + (if v ∈ cS c3 (c7 6) then 1 else 0)) :
    12 - 2 * (pop6 (mask6Of fun c : Fin 6 => v ∈ cS c3 (c7 ⟨c.1, by omega⟩)) + (if v ∈ cS c3 (c7 6) then 1 else 0)) -
      (if (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0) = 0 then 0 else 1) ≠ 11 := by
  by_cases h1 : v ∈ b₁
  · have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁3, h1⟩⟩
    rw [if_pos h1, hd3v] at *; omega
  · by_cases h2 : v ∈ b₂
    · have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb₂3, h2⟩⟩
      rw [if_neg h1, if_pos h2, hd3v] at *; omega
    · rw [if_neg h1, if_neg h2]; simp only [if_true, Nat.sub_zero]; omega

private def L0:P:=p [3,6,115,6,124,18]
private def L1:P:=p [3,9,115,21,125,6]
private def L2:P:=p [3,4,115,11,125,3]
private def L4:P:=p [115,2,122,4,123,4,125,1]
private def L7:P:=p [24,1,124,1,126,1]
private def L8:P:=p [49,1,69,1,85,1,97,1,109,1,122,2,127,3]
private def L9:P:=p [55,1,75,1,91,1,103,1,111,1,124,4,126,4]
private def L24:P:=p [27,2,37,39,61,11,115,10,122,25,123,50]
private def L29:P:=p [27,1,122,2,126,40]
private def L33:P:=p [27,1,37,20,122,22,126,20]
private def L71:P:=p [30,5,34,5,122,5,126,35]
private def L75:P:=p [30,5,34,5,37,10,122,30,126,25]
private def L110:P:=p [49,1,122,58,126,59]
private def L121:P:=p [122,60,126,60]
private def L148:P:=p [30,13,34,53,37,9,69,9,122,67,126,58]
private def L149:P:=p [30,1,34,57,37,36,61,24,65,24,69,37,122,99,127,21]
private def L157:P:=p [34,36,61,57,79,4,95,2,122,156,126,21]
private def L189:P:=p [30,14,34,36,107,20,122,156,126,64]
private def L241:P:=p [122,120,126,120]
private def L256:P:=p [3,12,115,30,122,30,125,9]
private def L257:P:=p [115,2,122,2,123,4,125,1]
private def L258:P:=p [49,1,69,1,85,1,97,1,109,1,122,1,127,3]
private def L265:P:=p [30,14,37,2,49,7,122,7,126,78]
private def L270:P:=p [30,14,49,9,122,7,126,78]
private def L279:P:=p [3,3,37,14,116,1,126,38]
private def L284:P:=p [3,3,27,23,37,195,126,602]
private def L290:P:=p [3,3,116,1,126,52]
private def L291:P:=p [3,3,27,23,37,195,65,39,126,563]
private def L333:P:=p [3,6,30,9,126,100]
private def L348:P:=p [7,39,49,636,53,276,126,1212]
private def L367:P:=p [34,15,49,37,69,11,85,1,97,1,122,125,123,90,126,38]
private def L368:P:=p [49,25,69,7,122,63,126,88]
private def L399:P:=p [122,1,123,1,127,1]
private def L400:P:=p [3,150,7,50,126,2095]
private def L401:P:=p [3,9,7,3,126,419]
private def L407:P:=p [3,3,116,459,126,1740]
private def L411:P:=p [37,51,116,19,122,20,126,22]
private def L412:P:=p [37,51,61,20,65,17,79,17,116,2,122,22,127,15]
private def L413:P:=p [37,51,61,15,65,12,79,12,116,7,122,22,127,5]
private def L424:P:=p [3,1,27,11,126,143]
private def L425:P:=p [27,6,122,64,126,73]
private def L426:P:=p [27,6,61,65,122,72,126,8]
private def L447:P:=p [3,171,7,57,126,3281]
private def L452:P:=p [122,4,126,61]
private def L457:P:=p [3,171,7,57,37,228,126,3053]
private def L478:P:=p [7,1,85,15,116,9,126,171]
private def L485:P:=p [7,84,49,1584,69,1308,126,4056]
private def L513:P:=p [3,21,116,45,126,1716]
private def L517:P:=p [27,10,37,51,116,11,126,14]
private def L519:P:=p [27,7,37,102,61,26,65,26,79,9,127,11]
private def L521:P:=p [3,21,37,1203,116,45,126,513]
private def L523:P:=p [3,4,7,9,34,66,126,435]
private def L534:P:=p [3,159,7,53,116,65,126,3394]
private def L535:P:=p [37,11,116,1,126,51]
private def L539:P:=p [37,23,61,70,75,1,81,1,115,1,122,28,126,30]
private def L543:P:=p [3,159,7,53,37,715,116,65,126,2679]
private def L545:P:=p [3,5,126,56]
private def L560:P:=p [3,153,7,51,126,3483]
private def L569:P:=p [122,12,126,63]
private def L572:P:=p [3,312,7,104,118,106,126,2091]
private def L573:P:=p [3,168,7,56,9,615,103,82,126,1296]
private def L574:P:=p [3,24,7,8,30,58,45,435,126,1296]
private def L583:P:=p [3,560,34,18200,49,51660,85,7560,126,72100]
private def L594:P:=p [49,12,119,34,122,74,126,75]
private def L618:P:=p [7,9,37,7,115,1,116,8,126,37]
private def L619:P:=p [7,96,34,240,85,312,116,240,126,1320]
private def L625:P:=p [7,9,30,7,34,8,116,1,126,37]
private def L630:P:=p [7,169,59,567,115,93,116,240,126,753]
private def L631:P:=p [7,5,59,44,116,16,126,69]
private def L632:P:=p [34,11,97,10,116,4,122,11,126,11]
private def L633:P:=p [59,351,79,18,81,96,97,327,122,387,123,90,126,45]
private def L637:P:=p [7,169,34,660,116,240,126,753]
private def L638:P:=p [7,5,107,19,115,25,116,16,126,69]
private def L642:P:=p [3,8,7,4]
private def L644:P:=p [49,13,115,9,122,7,126,38]
private def L645:P:=p [7,1,49,26,115,18,122,92,126,73]
private def L650:P:=p [7,6,49,124,69,46,115,46,126,172]
private def L657:P:=p [4,15,7,5,115,44,122,74,126,46]
private def L660:P:=p [7,72,115,1320,126,2064]
private def L684:P:=p [3,3,85,4,119,12,126,167]
private def L685:P:=p [85,1,95,3,97,1,122,34,126,43]
private def L686:P:=p [85,2,97,2,115,64,122,125,123,290,127,1]
private def L696:P:=p [4,7,119,19,122,44,126,34]
private def L711:P:=p [24,4,115,2,125,1,126,4]
private def L712:P:=p [49,2,69,2,85,2,97,2,109,2,127,6]
private def L713:P:=p [55,1,75,1,91,1,103,1,111,1,115,2,125,1,126,4]
private def L719:P:=p [3,96,126,432]
private def L720:P:=p [3,1,85,4,126,5]
private def L721:P:=p [3,560,85,5040,126,8400]
private def L736:P:=p [7,48,49,240,126,816]
private def L737:P:=p [4,5,49,4,122,12,126,11]
private def L750:P:=p [3,14,112,54,126,48]
private def L763:P:=p [3,7]
private def L768:P:=p [3,700,7,840,91,3780,126,15540]
private def L769:P:=p [69,2,91,3,122,2,126,14]
private def L779:P:=p [3,10,59,12,112,48,126,54]
private def L782:P:=p [3,16,59,12,112,48,126,36]

private def m_0_1_rows : List K7TRow := [
⟨0,0,0,5,0,0,T,63,0,3,0,3,60,5,1,4,60,6,2,4,60,6,3,3,60,8,4,4,0,9,4,5,60⟩,
⟨1,0,0,4,2,0,F,61,0,2,0,2,22,0,0,0,0,5,1,4,60,5,2,3,39,6,3,3,59,7,3,4,60⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,16,4,1,3,60,0,0,0,0,5,2,3,45,7,3,4,60,7,3,4,60⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,10,4,1,3,50,5,2,3,60,0,0,0,0,7,3,4,60,7,3,4,60⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,16,4,1,3,60,5,2,3,60,5,3,2,45,7,3,4,60,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,60,4,1,3,36,4,2,2,25,6,3,3,59,7,3,4,60⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,6,0,0,0,0,0,0,0,0,4,1,3,18,5,1,4,55,5,1,4,42⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,6,0,0,0,0,4,1,3,18,0,0,0,0,5,1,4,55,5,1,4,42⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,6,0,0,0,0,4,1,3,36,4,1,3,24,5,1,4,55,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,6,3,1,2,15,0,0,0,0,0,0,0,0,6,1,5,60,5,1,4,39⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,7,3,1,2,24,0,0,0,0,4,1,3,29,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,6,3,1,2,18,4,1,3,36,0,0,0,0,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,35,3,1,2,18,4,1,3,29,5,1,4,38⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,17,0,0,0,0,3,1,2,18,5,1,4,47,5,1,4,38⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,17,3,1,2,18,0,0,0,0,5,1,4,47,5,1,4,38⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,38,3,1,2,18,3,1,2,18,5,1,4,47,0,0,0,0⟩,
⟨1,0,1,5,0,0,F,63,0,2,0,2,16,4,1,3,60,5,2,3,60,5,3,2,45,7,4,3,60,8,4,4,60⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,7,0,0,0,0,4,1,3,43,4,2,2,25,5,2,3,45,6,2,4,60⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,6,3,1,2,20,0,0,0,0,4,2,2,34,6,2,4,60,6,2,4,60⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,6,3,1,2,18,4,2,2,36,0,0,0,0,6,2,4,60,6,2,4,60⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,10,3,1,2,36,4,2,2,40,4,2,2,34,6,2,4,60,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,45,3,1,2,20,3,2,1,12,5,2,3,45,6,2,4,58⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,9,4,0,4,27,4,0,4,24⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,4,0,4,27,4,0,4,20⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,9,4,0,4,38,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,10,0,0,0,0,0,0,0,0,5,0,5,30,4,0,4,20⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,10,0,0,0,0,3,0,3,7,5,0,5,43,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,10,3,0,3,13,0,0,0,0,5,0,5,37,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,10,2,0,2,7,3,0,3,19,4,0,4,24⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,12,0,0,0,0,2,0,2,7,4,0,4,20,4,0,4,21⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,12,2,0,2,9,0,0,0,0,4,0,4,19,4,0,4,20⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,12,2,0,2,11,2,0,2,7,4,0,4,30,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,5,0,0,0,0,4,1,3,36,4,2,2,23,6,2,4,60,6,2,4,56⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,5,0,5,32,4,0,4,21⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,5,0,5,27,4,0,4,20⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,14,3,0,3,7,5,0,5,39,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,13,3,1,2,18,5,1,4,43,5,1,4,46⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,9,2,0,2,6,4,0,4,25,4,0,4,20⟩,
⟨1,1,0,3,16,2,F,47,0,1,0,1,6,3,1,2,38,4,2,2,41,4,2,2,35,0,0,0,0,7,2,5,60⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,18,3,0,3,13,0,0,0,0,5,0,5,29⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,16,0,0,0,0,3,0,3,13,0,0,0,0,5,0,5,31⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,16,3,0,3,13,0,0,0,0,0,0,0,0,5,0,5,31⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,16,3,0,3,22,3,0,3,22,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,24,3,1,2,20,3,1,2,22,0,0,0,0,6,1,5,55⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,15,2,0,2,12,2,0,2,7,0,0,0,0,5,0,5,26⟩
]
private def m_0_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 0,0,0,true=>0| 2,0,0,false=>1| 4,0,0,false=>2| 8,0,0,false=>3| 32,0,0,false=>4| 1,0,0,false=>5| 6,0,0,false=>6| 10,0,0,false=>7| 34,0,0,false=>8| 12,0,0,false=>9| 36,0,0,false=>10| 40,0,0,false=>11| 3,0,0,false=>12| 5,0,0,false=>13| 9,0,0,false=>14| 33,0,0,false=>15| 0,1,0,false=>16| 2,1,0,false=>17| 4,1,0,false=>18| 8,1,0,false=>19| 32,1,0,false=>20| 1,1,0,false=>21| 6,1,0,false=>22| 10,1,0,false=>23| 34,1,0,false=>24| 12,1,0,false=>25| 36,1,0,false=>26| 40,1,0,false=>27| 3,1,0,false=>28| 5,1,0,false=>29| 9,1,0,false=>30| 33,1,0,false=>31| 2,0,1,false=>32| 6,0,1,false=>33| 10,0,1,false=>34| 34,0,1,false=>35| 2,1,1,false=>36| 3,0,1,false=>37| 16,0,2,false=>38| 18,0,2,false=>39| 20,0,2,false=>40| 24,0,2,false=>41| 48,0,2,false=>42| 16,1,2,false=>43| 17,0,2,false=>44| _,_,_,_=>0
private def m_0_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>p [3,8,115,20,122,40,125,6]| 4=>L4| _=>[]
private def m_0_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 2,5,3=>p [9,1,73,1,97,1,122,2,124,2,126,1]| 3,5,3=>p [9,1,69,1,89,1,122,2,124,2,126,1]| 4,5,4=>L7| 4,5,8=>L8| 5,5,5=>L9| _,_,_=>[]
private def m_0_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1260 (p [3,1878,7,1046,37,48,95,48,116,3732])
 | 0,2=>Fu 11 (p [3,16,7,44,45,2])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [27,6,37,16,61,8,65,8,115,4,122,12])
 | 1,3=>Fu 4 (p [37,73,61,13,65,53,69,101,73,13,122,232])
 | 1,4=>Fb fun| 5,5=>(60,0,p [3,384,7,300,65,480,115,360,122,192,125,288,126,960])| 5,6=>(54,105,p [3,350,7,200,37,323,61,218,65,523,69,396,73,218,115,160,122,697])| 6,5=>(1,3,p [7,3,65,10,69,4,122,4,123,30,126,16])| 6,6=>(189,552,p [3,50,7,577,37,1192,61,640,65,2452,69,1386,73,640,123,5370])| 7,5=>(1,3,p [7,3,65,10,69,4,122,10,123,30,126,16])| 7,6=>(24,77,p [7,49,37,134,61,57,65,297,69,235,73,57,77,3,123,826])| 8,5=>(1,3,p [65,10,69,16,122,10,123,36,126,10])| _,_=>(0,0,[])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,4=>(2,0,p [9,20,13,8,37,6,65,10,73,2,115,10,125,5,126,46])| 5,5=>(1,0,p [9,4,27,1,37,12,61,8,65,4,115,2,122,24,125,1,126,14])| 5,6=>(1,0,p [27,2,37,20,61,10,81,1,95,1,122,39,126,8])| 5,7=>(2,5,L24)| 6,3=>(60,12,p [9,144,27,36,65,144,126,2208])| 6,4=>(6,1,p [27,4,37,108,45,12,65,12,122,118,126,116])| 6,5=>(6,1,p [9,10,27,6,37,111,61,47,65,10,107,2,122,183,126,68])| 6,6=>(1,0,p [27,2,37,20,61,10,81,1,107,1,122,39,126,8])| 6,7=>(2,5,L24)| 7,3=>(1,0,L29)| 7,4=>(1,0,p [27,1,37,20,65,2,122,22,126,18])| 7,5=>(1,0,p [27,1,37,20,61,8,65,2,122,32,126,10])| 7,6=>(1,0,p [27,2,37,20,61,10,81,1,95,1,122,39,123,8])| 8,3=>(1,0,L29)| 8,4=>(1,0,L33)| 8,5=>(1,0,p [27,2,37,20,61,10,95,1,122,31,126,9])| 9,3=>(1,0,L29)| 9,4=>(1,0,L33)| 10,3=>(1,0,p [27,1,37,20,122,2,123,20])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(1,0,p [7,2,9,5,37,3,49,3,69,8,122,14,125,2,126,37])| 5,5=>(420,0,p [7,1520,9,3320,37,2100,69,1900,115,40,122,22800,125,830,126,13460])| 5,6=>(420,1440,p [3,5100,4,3180,7,480,9,1860,37,180,107,1680,115,1260,122,33000,126,3420])| 5,7=>(6,32,p [3,28,4,50,9,38,37,20,115,42,122,112,123,236])| 6,4=>(22,15,p [7,16,37,150,49,176,69,148,122,488,126,842])| 6,5=>(16,7,p [7,42,9,13,37,202,49,122,122,1021,126,483])| 6,6=>(420,1830,p [7,1080,9,5190,37,570,122,24090,123,19800,126,2640])| 6,7=>(26,149,p [7,49,9,175,37,128,115,182,122,258,123,1508])| 7,4=>(22,15,p [7,16,37,150,49,176,69,148,122,668,126,842])| 7,5=>(1,1,p [7,2,37,11,49,9,122,66,123,8,126,28])| 7,6=>(1,5,p [9,4,37,2,49,9,122,49,123,60,126,5])| 8,4=>(16,1,p [37,94,49,290,69,12,122,564,126,568])| 8,5=>(1260,2380,p [7,1680,37,10220,49,12460,122,86800,123,25200,126,30520])| 9,4=>(1,0,p [37,16,49,8,61,1,122,36,126,35])| _,_=>(0,0,[])
 | 2,4=>Fb fun| 5,5=>(120,0,p [3,978,7,570,9,150,115,660,119,150,122,1194,125,651,126,2160])| 5,6=>(16,0,p [3,122,4,168,7,34,9,62,115,66,122,338,125,91,126,288])| 5,7=>(420,1320,p [3,5340,4,1620,7,780,9,420,37,60,41,2280,81,1020,85,1620,107,480,115,1500,122,12360])| 6,5=>(4,8,p [7,15,9,53,122,47,123,66,126,93])| 6,6=>(2,7,p [7,6,9,23,122,32,123,72,126,29])| 6,7=>(74,351,p [3,53,7,227,37,129,41,943,81,204,123,3652])| 7,5=>(1,2,p [9,2,49,15,122,8,123,24,126,27])| 7,6=>(4,17,p [9,49,85,42,122,34,123,204,126,13])| 8,5=>(6,16,p [41,4,49,82,122,64,123,192,126,146])| _,_=>(0,0,[])
 | 2,5=>Fu 2 (p [7,12,9,38,37,11,81,11,85,1,89,11,93,11,122,17])
 | 2,6=>Fu 1260 (p [3,11569,7,5985,9,5384])
 | 3,1=>Fu 2 (p [7,5,34,9])
 | 3,2=>Fb fun| 5,4=>(1,0,p [9,3,30,2,37,3,49,5,61,7,69,1,119,4,125,2,126,26])| 5,5=>(420,0,p [9,2700,30,960,37,2100,61,1560,69,1140,85,1140,115,1920,122,9540,125,960,126,10260])| 5,6=>(54,129,p [3,448,4,145,30,133,37,486,115,374,119,133,122,2510,126,257])| 5,7=>(60,216,p [3,168,9,36,30,192,37,540,61,30,65,30,81,30,115,564,119,36,122,258,123,1626])| 6,3=>(426,315,p [3,26,7,328,9,754,49,2318,61,3072,126,12870])| 6,4=>(420,330,p [9,420,30,330,37,2760,49,2880,61,3300,119,660,122,6360,126,10200])| 6,5=>(75,39,p [7,18,30,164,34,143,37,782,41,118,49,272,61,390,115,42,122,2991,126,1569])| 6,6=>(24,102,p [9,90,30,69,37,216,115,180,122,426,123,1044])| 6,7=>(60,216,p [9,204,30,192,37,540,61,30,65,30,81,30,115,372,119,60,122,120,123,2130])| 7,3=>(1,0,L71)| 7,4=>(16,7,p [30,42,34,42,37,152,41,22,49,62,61,84,122,396,126,344])| 7,5=>(1,1,p [9,1,30,3,34,2,37,10,41,1,49,2,61,4,115,2,122,43,123,6,126,19])| 7,6=>(1,3,p [9,5,30,2,34,2,37,9,49,3,122,34,123,36])| 8,3=>(1,0,L71)| 8,4=>(1,0,L75)| 8,5=>(60,126,p [9,312,30,156,34,156,37,540,49,36,122,2892,123,2004])| 9,3=>(1,0,L71)| 9,4=>(1,0,L75)| 10,3=>(1,0,p [30,5,34,5,37,10,122,5,123,25])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,4=>(32,0,p [3,162,7,91,37,239,49,3,115,34,125,90,126,413])| 5,5=>(59,0,p [3,335,7,148,9,4,37,352,45,350,61,2,73,2,115,236,125,201,126,417])| 5,6=>(6,12,p [3,44,4,36,9,12,37,36,45,24,79,12,115,24,122,12,123,14,125,5,126,30])| 5,7=>(185,364,p [3,1415,4,211,7,268,9,51,37,1423,45,1059,65,51,79,51,81,51,97,203,115,689,119,51])| 6,4=>(58,92,p [3,189,7,132,9,411,37,118,61,181,69,49,73,181,115,51,126,935])| 6,5=>(24,63,p [3,32,7,38,37,144,45,144,53,38,61,38,115,58,123,520,126,206])| 6,6=>(41,108,p [3,32,7,69,37,328,45,436,123,1094,126,97])| 6,7=>(16,38,p [3,60,7,30,30,1,37,128,45,136,115,30,123,246])| 7,4=>(34,59,p [7,90,9,363,37,41,49,25,61,163,73,163,121,21,123,202,126,612])| 7,5=>(49,126,p [3,1,7,68,37,328,45,456,121,128,123,1374,126,309])| 7,6=>(57,160,p [3,10,7,91,37,456,45,616,123,1843])| 8,4=>(11,27,p [7,13,37,66,49,4,121,44,123,298,126,183])| 8,5=>(22,71,p [7,2,9,62,37,176,49,114,123,848,126,110])| 9,4=>(420,0,p [7,60,37,2520,49,3960,121,6240,126,12180])| _,_=>(0,0,[])
 | 3,4=>Fu 6 (p [3,26,7,15,9,70,37,36,121,49])
 | 3,5=>Fu 12 (p [3,105,7,38,121,5])
 | 3,6=>Fu 1 (p [3,9,7,3])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fb fun| 5,5=>(60,0,p [3,548,81,380,89,380,101,380,115,720,122,1804,125,506,126,1220])| 5,6=>(1260,0,p [3,8092,7,8540,81,7980,89,7980,101,7980,115,15120,122,70336,125,8064])| 5,7=>(60,256,p [3,812,7,236,81,124,89,124,101,124,115,976,122,3520])| 6,4=>(44,87,p [3,290,34,22,122,2392,126,1784])| 6,5=>(420,1275,p [7,990,34,210,97,12600,122,30870,123,12750,126,570])| 6,6=>(46,141,p [7,122,34,4,81,1380,115,38,122,3400,123,1410])| 6,7=>(6,19,p [7,60,95,33,122,490,123,190])| 7,4=>(24,87,p [34,12,122,846,123,870,126,894])| 7,5=>(24,85,p [7,8,34,12,97,720,122,1764,123,850,126,154])| 7,6=>(13,49,p [7,28,81,361,115,42,122,991,123,490])| 8,4=>(2,0,p [34,1,122,114,126,118])| 8,5=>(1,7,p [97,17,115,14,122,87,123,70])| 9,4=>(2,0,p [34,1,122,114,126,118])| _,_=>(0,0,[])
 | 4,4=>Fb fun| 5,5=>(60,0,p [3,138,9,450,49,330,61,150,65,150,73,150,122,2004,125,216,126,2970])| 5,6=>(24,0,p [3,76,7,42,49,312,69,120,122,2016,123,112,125,85,126,882])| 5,7=>(11,52,p [3,24,7,7,49,165,69,77,79,30,122,1108,123,448,126,263])| 6,5=>(1,0,L110)| 6,6=>(420,1230,p [7,120,49,5460,69,2100,122,34980,123,12300,126,14820])| 6,7=>(6,28,p [49,92,69,44,79,14,85,2,97,2,109,2,122,572,123,280,126,150])| 7,5=>(1,0,L110)| 7,6=>(2,11,p [4,2,49,26,69,10,122,208,123,170])| 8,5=>(1,0,L110)| _,_=>(0,0,[])
 | 4,5=>Fu 12 (p [3,8,7,21,49,271,69,175,85,115,97,115,109,115,113,72,122,1008])
 | 4,6=>Fu 12 (p [3,129,7,23,49,180,69,84,113,24,122,667])
 | 4,7=>Fu 6 (p [3,69,7,13,49,81,69,33,113,3])
 | 4,8=>Fu 192 (p [1,95,3,2543,7,816,49,1253])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(60,0,p [3,276,7,90,9,360,61,120,65,120,85,120,97,120,115,960,122,3168,125,357,126,2370])| 5,7=>(33,144,p [3,480,7,76,49,132,79,66,85,66,97,66,109,528,115,672,122,3572])| 5,8=>(71,664,p [3,372,7,14,49,284,79,142,95,142,107,142,115,1246,119,412,123,5524])| 6,5=>(1,0,L121)| 6,6=>(6,18,p [3,8,49,52,69,40,81,40,115,68,122,492,123,116,126,204])| 6,7=>(1,2,p [7,1,49,17,69,13,79,2,85,15,97,15,109,1,115,5,122,86,123,20])| 7,5=>(1,0,L121)| 7,6=>(6,20,p [49,56,69,40,79,4,85,44,97,44,115,64,122,496,123,200,126,112])| 8,5=>(1,0,L121)| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(312,0,p [3,988,7,358,9,2312,59,344,61,1064,65,1064,79,528,81,624,85,440,95,528,97,440,107,528,115,2262,119,890,125,1695,126,13094])| 5,7=>(68,0,p [7,78,9,312,59,77,61,40,65,40,79,307,81,40,95,307,107,307,115,493,122,1728,123,2324,125,669,126,2662])| 5,8=>(47,321,p [3,471,9,206,61,18,65,18,79,76,81,18,95,76,107,76,115,26,119,971,122,2397,123,2602])| 6,6=>(60,162,p [9,324,49,432,61,336,65,336,79,48,81,336,95,48,107,48,115,264,119,204,122,1404,123,528,126,2712])| 6,7=>(4,35,p [37,2,53,16,59,6,112,34,119,80,122,210,123,432])| 7,6=>(2,13,p [37,1,53,11,61,3,65,3,79,1,81,3,112,8,119,33,122,78,123,153,126,24])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(420,0,p [3,4068,7,456,9,984,53,840,61,144,65,144,79,696,81,144,95,696,107,696,115,1716,119,4308,125,2214,126,11100])| 5,8=>(6,0,p [3,80,7,18,53,36,61,12,65,12,89,12,101,12,119,96,122,216,123,2,125,23])| 6,7=>(1,3,p [3,6,53,6,61,2,65,2,89,2,101,2,115,3,119,13,122,16,123,21,126,19])| _,_=>(0,0,[])
 | 5,7=>Fu 2 (p [3,25,7,2,9,8,61,4,65,4,81,4,119,27,122,13])
 | 5,8=>Fu 1260 (p [3,20200,7,2100,119,8700])
 | _,_=>Fu 0 []
private def m_1_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,61,0,2,0,2,20,0,0,0,0,5,1,4,111,5,2,3,119,6,3,3,110,7,3,4,120⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,45,4,1,3,76,0,0,0,0,5,2,3,119,7,3,4,120,7,3,4,120⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,59,4,1,3,76,5,2,3,105,0,0,0,0,7,3,4,120,7,3,4,120⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,59,4,1,3,102,5,2,3,107,5,3,2,92,7,3,4,120,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,113,4,1,3,75,4,2,2,64,6,3,3,108,7,3,4,120⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,11,0,0,0,0,0,0,0,0,4,1,3,60,5,1,4,85,5,1,4,85⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,13,0,0,0,0,4,1,3,58,0,0,0,0,5,1,4,85,5,1,4,85⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,20,0,0,0,0,4,1,3,59,4,1,3,77,5,1,4,85,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,10,3,1,2,24,0,0,0,0,0,0,0,0,6,1,5,120,5,1,4,86⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,10,3,1,2,45,0,0,0,0,4,1,3,65,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,13,3,1,2,45,4,1,3,62,0,0,0,0,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,51,3,1,2,40,4,1,3,68,5,1,4,81⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,39,0,0,0,0,3,1,2,46,5,1,4,73,5,1,4,82⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,39,3,1,2,46,0,0,0,0,5,1,4,73,5,1,4,82⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,65,3,1,2,47,3,1,2,55,5,1,4,73,0,0,0,0⟩,
⟨1,0,1,4,0,0,T,63,0,2,0,2,120,4,1,3,115,5,2,3,54,5,3,2,0,7,3,4,71,8,3,5,120⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,120,0,0,0,0,4,1,3,120,4,2,2,120,5,2,3,0,6,2,4,120⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,120,3,1,2,120,0,0,0,0,4,2,2,120,6,2,4,120,6,2,4,0⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,120,3,1,2,120,4,2,2,120,0,0,0,0,6,2,4,120,6,2,4,0⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,120,3,1,2,120,4,2,2,120,4,2,2,0,6,2,4,120,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,120,3,1,2,120,3,2,1,120,5,2,3,0,6,2,4,120⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,21,4,0,4,59,4,0,4,40⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,23,0,0,0,0,4,0,4,59,4,0,4,38⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,28,3,0,3,33,4,0,4,59,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,8,0,0,0,0,0,0,0,0,5,0,5,94,4,0,4,18⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,8,0,0,0,0,3,0,3,21,5,0,5,91,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,8,3,0,3,22,0,0,0,0,5,0,5,90,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,23,2,0,2,21,3,0,3,39,4,0,4,37⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,15,0,0,0,0,2,0,2,21,4,0,4,47,4,0,4,37⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,15,2,0,2,21,0,0,0,0,4,0,4,47,4,0,4,37⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,27,2,0,2,24,2,0,2,22,4,0,4,47,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,20,0,0,0,0,4,1,3,73,4,2,2,46,6,2,4,102,6,2,4,120⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,21,5,0,5,81,4,0,4,18⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,22,0,0,0,0,5,0,5,81,4,0,4,18⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,23,3,0,3,21,5,0,5,76,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,120,3,1,2,120,5,1,4,120,5,1,4,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,21,2,0,2,21,4,0,4,34,4,0,4,44⟩,
⟨1,1,0,3,16,2,F,47,0,1,0,1,39,3,1,2,63,4,2,2,78,4,2,2,60,0,0,0,0,7,2,5,120⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,23,3,0,3,28,0,0,0,0,5,0,5,69⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,19,0,0,0,0,3,0,3,33,0,0,0,0,5,0,5,69⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,19,3,0,3,33,0,0,0,0,0,0,0,0,5,0,5,69⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,27,3,0,3,42,3,0,3,51,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,120,3,1,2,120,3,1,2,120,0,0,0,0,6,1,5,0⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,19,2,0,2,22,2,0,2,20,0,0,0,0,5,0,5,59⟩
]
private def m_1_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 8,0,0,false=>2| 32,0,0,false=>3| 1,0,0,false=>4| 6,0,0,false=>5| 10,0,0,false=>6| 34,0,0,false=>7| 12,0,0,false=>8| 36,0,0,false=>9| 40,0,0,false=>10| 3,0,0,false=>11| 5,0,0,false=>12| 9,0,0,false=>13| 33,0,0,false=>14| 0,1,0,true=>15| 2,1,0,false=>16| 4,1,0,false=>17| 8,1,0,false=>18| 32,1,0,false=>19| 1,1,0,false=>20| 6,1,0,false=>21| 10,1,0,false=>22| 34,1,0,false=>23| 12,1,0,false=>24| 36,1,0,false=>25| 40,1,0,false=>26| 3,1,0,false=>27| 5,1,0,false=>28| 9,1,0,false=>29| 33,1,0,false=>30| 2,0,1,false=>31| 6,0,1,false=>32| 10,0,1,false=>33| 34,0,1,false=>34| 2,1,1,false=>35| 3,0,1,false=>36| 16,0,2,false=>37| 18,0,2,false=>38| 20,0,2,false=>39| 24,0,2,false=>40| 48,0,2,false=>41| 16,1,2,false=>42| 17,0,2,false=>43| _,_,_,_=>0
private def m_1_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>p [3,3,115,8,122,16,125,2]| 4=>L4| _=>[]
private def m_1_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 2,5,3=>p [9,1,69,1,101,1,122,2,124,2,126,1]| 3,5,3=>p [9,1,73,1,85,1,122,2,124,2,126,1]| 4,5,4=>L7| 4,5,8=>L8| 5,5,5=>L9| _,_,_=>[]
private def m_1_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,39,34,78,59,3,122,198])
 | 0,2=>Fu 1 (p [9,2,34,98,37,37,49,20,122,135])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 6 (p [37,264,59,294,61,38,65,38,73,38,79,48,115,38,122,606])
 | 1,3=>Fb fun| 5,4=>(60,0,p [9,1152,30,204,79,2640,81,576,85,576,97,576,119,864,122,24,125,432,126,3696])| 5,5=>(60,0,p [3,96,9,960,30,300,34,1788,79,852,81,480,85,480,97,480,119,960,122,4008,125,432,126,3600])| 5,6=>(365,690,p [3,1146,9,2308,34,14547,37,7981,61,7182,65,7182,69,6601,79,2893,81,1154,85,1154,95,109,97,1154,107,109,119,2417,122,29877])| 6,4=>(2,1,p [30,21,34,92,37,2,49,10,81,10,119,2,122,118,126,144])| 6,5=>(420,1740,p [30,1740,34,21960,37,8580,59,960,61,6840,65,6840,69,6060,91,600,95,960,107,960,119,1560,122,38820,123,17400])| 6,6=>(420,1360,p [30,2180,34,16580,37,9280,61,6560,65,6560,69,6560,79,4620,95,1360,107,1360,119,1360,122,32040,123,13600])| 7,4=>(1,0,L148)| 7,5=>(1,0,L149)| 7,6=>(420,1360,p [30,2180,34,19300,37,9280,61,6560,65,6560,69,6560,79,1900,95,1360,107,1360,119,1360,122,34760,123,13600])| 8,4=>(1,0,L148)| 8,5=>(1,0,L149)| 9,4=>(1,0,L148)| _,_=>(0,0,[])
 | 1,4=>Fu 1 (p [34,26,59,15,61,34,65,34,69,34,73,11,122,65])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,4=>(11,0,p [9,129,61,275,65,70,73,59,79,556,101,59,115,129,122,1211,125,47,126,360])| 5,5=>(60,0,p [3,62,9,620,34,196,61,1560,65,310,73,310,79,2824,95,120,101,310,115,620,122,8636,125,279,126,1880])| 5,6=>(47,124,p [3,155,9,248,34,1124,37,403,61,1625,79,1283,95,94,101,527,115,403,122,7818,126,863])| 5,7=>(60,315,p [3,144,9,630,37,258,61,1758,79,2973,81,573,89,57,95,120,115,258,119,516,122,7299,123,2088])| 6,3=>(1,0,p [79,42,122,78,126,78])| 6,4=>(1,0,L157)| 6,5=>(420,340,p [9,680,34,19520,53,2380,61,17820,65,2380,95,160,101,340,115,1360,122,74000,126,11200])| 6,6=>(13,38,p [34,577,37,95,61,570,81,57,95,26,115,19,119,57,122,2308,123,380,126,102])| 6,7=>(24,126,p [9,189,37,126,61,801,79,1149,81,189,95,48,115,63,119,189,122,3114,123,1071])| 7,3=>(1,0,p [79,42,122,78,126,78])| 7,4=>(1,0,L157)| 7,5=>(1,0,p [27,17,34,57,61,40,95,2,122,177,126,21])| 7,6=>(60,228,p [34,2628,37,456,61,2508,81,228,95,348,119,228,122,10740,123,2508,126,120])| 8,3=>(1,0,p [95,42,122,78,126,78])| 8,4=>(1,0,L157)| 8,5=>(1,0,p [27,17,34,57,61,40,95,2,122,177,123,21])| 9,3=>(1,0,p [95,42,122,78,126,78])| 9,4=>(1,0,L157)| 10,3=>(1,0,p [79,42,122,78,123,78])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(60,0,p [9,1332,65,60,69,1272,95,2112,97,60,119,696,122,1404,125,348,126,4392])| 5,5=>(60,0,p [3,462,9,870,65,60,69,810,95,1650,97,60,107,750,119,870,122,5796,125,579,126,3930])| 5,6=>(128,777,p [3,1509,7,469,9,2987,34,2315,37,256,61,367,69,26,79,410,95,1815,97,256,107,2210,119,2466,122,18315,126,5000])| 5,7=>(60,612,p [9,1068,17,600,37,552,49,84,61,432,79,168,81,120,85,432,95,2004,107,1032,115,24,119,1152,122,2604,123,4968])| 6,4=>(34,13,p [9,62,34,572,49,68,65,68,69,36,119,52,122,2998,126,3456])| 6,5=>(11,27,p [9,270,30,11,34,388,61,27,69,216,95,47,107,108,122,1492,126,750])| 6,6=>(12,109,p [9,218,30,12,34,16,37,103,61,109,85,103,95,376,107,212,119,224,122,1456,123,872,126,291])| 6,7=>(60,612,p [9,492,37,444,41,660,61,540,81,120,85,372,95,2496,107,864,119,852,122,3732,123,5628])| 7,4=>(420,110,p [30,420,34,8500,37,1100,49,1100,69,880,119,440,122,38860,126,41460])| 7,5=>(60,276,p [34,2544,37,720,41,24,49,1020,61,480,65,120,69,168,107,1080,115,24,122,9372,123,1920,126,3072])| 7,6=>(13,86,p [30,13,34,804,37,86,41,233,49,32,61,179,85,147,122,2271,123,1032])| 8,4=>(120,33,p [30,120,34,2856,37,462,49,462,69,396,122,11832,126,11412])| 8,5=>(4,27,p [30,4,34,288,37,66,49,54,61,8,122,780,123,400])| 9,4=>(2,0,p [30,2,34,52,37,11,49,11,69,11,122,206,126,177])| _,_=>(0,0,[])
 | 2,4=>Fu 1 (p [9,14,34,45,49,40,61,18,81,24,85,11,89,22,122,165])
 | 2,5=>Fu 1 (p [7,8,9,36,61,11,81,17,85,11,89,15,95,23,107,19,122,62])
 | 2,6=>Fu 43 (p [3,496,7,337,9,1011,81,258,89,172,95,1478,107,753])
 | 3,1=>Fu 1 (p [79,120,122,120])
 | 3,2=>Fb fun| 5,4=>(11,0,p [9,184,61,92,69,92,85,92,107,492,119,138,122,1104,125,69,126,690])| 5,5=>(420,0,p [9,6120,30,2820,34,8520,61,1800,69,4320,85,1800,95,2520,107,15000,119,1440,122,69000,125,1980,126,22920])| 5,6=>(19,74,p [3,100,9,208,30,199,34,1064,61,10,65,74,69,50,85,10,95,188,97,74,119,208,122,3874,123,222,126,598])| 5,7=>(1,8,p [3,1,9,16,30,4,59,3,65,11,81,5,95,14,97,11,107,44,119,19,122,119,123,61])| 6,3=>(1,0,p [119,28,122,92,126,92])| 6,4=>(1,0,L189)| 6,5=>(17,26,p [9,32,30,108,34,978,49,228,61,228,69,6,95,32,119,46,122,3382,126,958])| 6,6=>(6,40,p [9,76,30,60,34,192,65,36,95,76,97,32,107,136,115,4,119,76,122,1108,123,324,126,124])| 6,7=>(60,552,p [9,288,30,684,59,264,95,552,107,3888,119,552,122,7464,123,5520])| 7,3=>(1,0,p [119,28,122,92,126,92])| 7,4=>(1,0,L189)| 7,5=>(60,264,p [9,288,30,696,34,4152,61,288,115,288,119,240,122,12960,123,2352,126,2256])| 7,6=>(17,90,p [9,112,30,227,34,1312,65,22,81,36,122,3734,123,1080,126,220])| 8,3=>(1,0,p [107,28,122,92,126,92])| 8,4=>(1,0,L189)| 8,5=>(2,11,p [30,21,34,181,37,13,41,1,65,15,81,3,122,504,123,154])| 9,3=>(1,0,p [107,28,122,92,126,92])| 9,4=>(1,0,L189)| 10,3=>(1,0,p [107,28,122,92,123,92])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,4=>(24,0,p [9,885,61,354,69,531,85,354,89,177,107,24,119,708,125,354,126,2148])| 5,5=>(60,0,p [3,384,7,330,9,1860,61,270,69,270,73,330,85,600,95,990,107,1050,119,1530,122,6012,125,903,126,3630])| 5,6=>(60,270,p [3,658,7,350,9,1860,61,270,65,270,85,270,95,1320,97,270,119,2850,122,10234,125,351,126,2490])| 5,7=>(420,4905,p [3,3225,9,9810,49,2910,65,4605,73,300,79,2910,81,5205,95,7515,97,4905,119,20355,122,36075,123,29265])| 6,4=>(1,0,p [119,1,122,118,126,119])| 6,5=>(420,1305,p [7,3480,9,4935,34,13470,53,8115,95,8700,122,85620,126,28230])| 6,6=>(24,159,p [7,219,9,744,34,759,53,96,97,24,119,960,122,5334,123,750,126,1002])| 6,7=>(1,14,p [9,19,49,2,65,5,79,2,81,5,95,16,97,5,107,5,119,50,122,92,123,130])| 7,4=>(1,0,p [119,1,122,118,126,119])| 7,5=>(4,3,p [34,224,49,214,53,6,119,12,122,936,123,24,126,244])| 7,6=>(2,15,p [7,17,34,145,45,62,53,4,122,528,123,146,126,18])| 8,4=>(1,0,p [107,1,122,118,126,119])| 8,5=>(1,1,p [34,60,45,2,49,53,122,239,123,68])| 9,4=>(1,0,p [107,1,122,118,126,119])| _,_=>(0,0,[])
 | 3,4=>Fu 6 (p [7,79,9,272,34,181,65,29,81,29,97,35,101,62,107,147,122,1252])
 | 3,5=>Fu 6 (p [7,79,9,272,65,29,81,29,97,35,101,62,107,328,122,532])
 | 3,6=>Fu 120 (p [3,697,7,1503,9,4509,101,971,107,6829])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fb fun| 5,5=>(12,0,p [3,128,9,24,81,164,89,164,101,164,122,334,125,143,126,578])| 5,6=>(1260,0,p [3,5348,7,20230,9,2520,81,17220,89,17220,101,17220,122,111944,125,8946])| 5,7=>(153,639,p [3,1544,7,2137,9,306,81,1452,89,1452,101,1452,122,14360])| 6,4=>(44,211,p [3,674,53,88,81,88,122,3004,126,2812])| 6,5=>(420,2220,p [7,6720,53,840,81,3420,89,2580,101,2580,122,46200,123,18780])| 6,6=>(24,201,p [7,225,53,48,81,534,122,1602,123,1962])| 6,7=>(420,4140,p [7,4140,53,840,81,3120,85,840,97,840,122,19320,123,40560])| 7,4=>(24,207,p [49,48,122,630,123,2070,126,1350])| 7,5=>(6,38,p [7,74,53,12,81,136,122,660,123,368])| 7,6=>(6,38,p [7,93,53,12,81,60,122,660,123,368])| 8,4=>(1,0,p [49,2,122,78,126,108])| 8,5=>(4,38,p [7,5,49,8,122,440,123,564])| 9,4=>(1,0,p [49,2,122,78,126,108])| _,_=>(0,0,[])
 | 4,4=>Fb fun| 5,5=>(2,0,p [3,28,49,24,59,52,115,18,122,66,125,21,126,146])| 5,6=>(2,0,p [3,28,34,44,49,24,115,26,122,212,125,21,126,146])| 5,7=>(1,9,p [3,5,34,44,49,15,69,3,85,3,97,3,109,3,115,6,122,146,123,75,126,37])| 6,5=>(420,1410,p [34,8460,49,5040,122,37500,123,14100,126,36900])| 6,6=>(4,31,p [34,170,49,64,85,16,97,16,122,552,123,310,126,214])| 6,7=>(1,8,p [34,40,49,23,69,11,85,11,97,11,109,11,122,140,123,80,126,16])| 7,5=>(12,47,p [34,282,49,144,122,1152,123,470,126,1014])| 7,6=>(2,17,p [34,102,49,26,69,2,85,2,97,2,122,304,123,278])| 8,5=>(24,141,p [34,846,49,288,122,2868,123,1410,126,1746])| _,_=>(0,0,[])
 | 4,5=>Fu 6 (p [7,46,34,62,49,388,69,194,85,106,97,164,122,734])
 | 4,6=>Fu 24 (p [3,48,7,57,49,1419,69,855,85,291,97,735,109,291])
 | 4,7=>Fu 1 (p [3,26,49,40,69,2,97,2])
 | 4,8=>Fu 4 (p [1,11,3,115,49,113])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(60,0,p [3,612,9,60,49,360,61,180,65,180,69,60,81,240,115,1860,122,7716,125,624,126,5340])| 5,7=>(48,72,p [3,172,34,1470,49,618,69,474,85,426,97,426,109,2820,122,9318,123,2224,125,505])| 5,8=>(4,81,p [3,59,49,16,69,4,115,217,119,16,122,83,123,633])| 6,5=>(1,0,L241)| 6,6=>(2,11,p [34,44,49,32,61,10,81,16,85,6,97,16,122,360,123,84,126,152])| 6,7=>(1260,7280,p [34,18340,49,41860,69,38080,85,36820,97,36820,109,6580,122,240520,123,72800])| 7,5=>(1,0,L241)| 7,6=>(6,44,p [34,176,49,88,85,52,97,52,122,1160,123,440,126,352])| 8,5=>(1,0,L241)| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(60,0,p [3,792,9,60,69,60,81,60,115,2040,122,1236,125,624,126,5160])| 5,7=>(2,0,p [4,20,9,8,69,2,79,6,95,8,107,8,115,54,122,98,123,172,125,45,126,150])| 5,8=>(12,179,p [3,254,4,13,9,48,34,372,69,12,95,12,107,12,115,141,119,98,122,1390,123,1450])| 6,6=>(1,11,p [9,9,79,9,81,7,95,2,115,20,122,53,123,94,126,76])| 6,7=>(420,6900,p [9,480,34,13680,53,1200,79,420,81,480,115,1380,122,42960,123,80520,126,9120])| 7,6=>(4,45,p [34,148,53,58,81,4,122,386,123,688])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(24,0,p [3,354,115,816,125,231,126,1926])| 5,8=>(6,0,p [3,188,4,96,34,186,53,24,69,6,107,6,119,36,122,516,125,59,126,62])| 6,7=>(420,2220,p [3,5400,34,11520,53,1680,81,4440,122,27480,123,36000])| _,_=>(0,0,[])
 | 5,7=>Fu 1 (p [3,30,95,30,122,30])
 | 5,8=>Fu 12 (p [3,360,7,77,95,129])
 | _,_=>Fu 0 []
private def m_2_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,61,0,2,0,2,55,0,0,0,0,5,1,4,116,5,2,3,95,6,3,3,95,7,3,4,120⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,58,4,1,3,87,0,0,0,0,5,2,3,95,7,3,4,120,7,3,4,120⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,58,4,1,3,87,5,2,3,95,0,0,0,0,7,3,4,120,7,3,4,120⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,58,4,1,3,115,5,2,3,116,5,3,2,71,7,3,4,120,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,89,4,2,2,57,6,3,3,95,7,3,4,120⟩,
⟨1,0,0,3,2,0,T,61,0,2,0,2,82,0,0,0,0,5,1,4,116,5,2,3,74,6,2,4,6,7,2,5,82⟩,
⟨1,0,0,3,4,0,T,59,0,2,0,2,49,4,1,3,35,0,0,0,0,5,2,3,74,7,2,5,120,7,2,5,82⟩,
⟨1,0,0,3,8,0,T,55,0,2,0,2,86,4,1,3,40,5,2,3,32,0,0,0,0,7,2,5,120,7,2,5,83⟩,
⟨1,0,0,3,32,0,T,31,0,2,0,2,86,4,1,3,40,5,2,3,41,5,2,3,74,7,2,5,120,0,0,0,0⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,9,0,0,0,0,0,0,0,0,4,1,3,47,5,1,4,103,5,1,4,81⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,8,0,0,0,0,4,1,3,48,0,0,0,0,5,1,4,103,5,1,4,81⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,12,0,0,0,0,4,1,3,62,4,1,3,62,5,1,4,104,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,10,3,1,2,30,0,0,0,0,0,0,0,0,6,1,5,119,5,1,4,81⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,12,3,1,2,46,0,0,0,0,4,1,3,62,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,12,3,1,2,46,4,1,3,62,0,0,0,0,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,65,3,1,2,44,4,1,3,61,5,1,4,70⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,50,0,0,0,0,3,1,2,44,5,1,4,77,5,1,4,69⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,55,3,1,2,38,0,0,0,0,5,1,4,77,5,1,4,70⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,77,3,1,2,42,3,1,2,44,5,1,4,77,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,39,0,0,0,0,4,1,3,64,4,2,2,54,5,2,3,84,6,2,4,119⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,12,3,1,2,59,0,0,0,0,4,2,2,50,6,2,4,120,6,2,4,119⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,12,3,1,2,51,4,2,2,59,0,0,0,0,6,2,4,120,6,2,4,119⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,39,3,1,2,82,4,2,2,62,4,2,2,57,6,2,4,120,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,78,3,1,2,47,3,2,1,44,5,2,3,84,6,2,4,107⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,22,4,0,4,61,4,0,4,37⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,18,0,0,0,0,4,0,4,65,4,0,4,37⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,26,3,0,3,24,4,0,4,71,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,10,0,0,0,0,0,0,0,0,5,0,5,91,4,0,4,19⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,8,0,0,0,0,3,0,3,19,5,0,5,93,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,9,3,0,3,18,0,0,0,0,5,0,5,93,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,18,2,0,2,22,3,0,3,32,4,0,4,48⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,5,0,0,0,0,2,0,2,18,4,0,4,50,4,0,4,48⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,5,2,0,2,18,0,0,0,0,4,0,4,50,4,0,4,48⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,24,2,0,2,22,2,0,2,24,4,0,4,51,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,9,0,0,0,0,4,1,3,79,4,2,2,47,6,2,4,113,6,2,4,112⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,22,5,0,5,79,4,0,4,20⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,18,0,0,0,0,5,0,5,79,4,0,4,23⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,18,3,0,3,22,5,0,5,80,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,40,3,1,2,43,5,1,4,75,5,1,4,82⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,18,2,0,2,22,4,0,4,37,4,0,4,43⟩,
⟨1,1,0,3,16,2,F,47,0,1,0,1,39,3,1,2,75,4,2,2,64,4,2,2,62,0,0,0,0,7,2,5,120⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,30,3,0,3,26,0,0,0,0,5,0,5,64⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,23,0,0,0,0,3,0,3,33,0,0,0,0,5,0,5,64⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,23,3,0,3,32,0,0,0,0,0,0,0,0,5,0,5,65⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,32,3,0,3,44,3,0,3,45,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,57,3,1,2,42,3,1,2,39,0,0,0,0,6,1,5,103⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,5,2,0,2,31,2,0,2,32,0,0,0,0,5,0,5,53⟩
]
private def m_2_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 8,0,0,false=>2| 32,0,0,false=>3| 1,0,0,false=>4| 2,0,0,true=>5| 4,0,0,true=>6| 8,0,0,true=>7| 32,0,0,true=>8| 6,0,0,false=>9| 10,0,0,false=>10| 34,0,0,false=>11| 12,0,0,false=>12| 36,0,0,false=>13| 40,0,0,false=>14| 3,0,0,false=>15| 5,0,0,false=>16| 9,0,0,false=>17| 33,0,0,false=>18| 2,1,0,false=>19| 4,1,0,false=>20| 8,1,0,false=>21| 32,1,0,false=>22| 1,1,0,false=>23| 6,1,0,false=>24| 10,1,0,false=>25| 34,1,0,false=>26| 12,1,0,false=>27| 36,1,0,false=>28| 40,1,0,false=>29| 3,1,0,false=>30| 5,1,0,false=>31| 9,1,0,false=>32| 33,1,0,false=>33| 2,0,1,false=>34| 6,0,1,false=>35| 10,0,1,false=>36| 34,0,1,false=>37| 2,1,1,false=>38| 3,0,1,false=>39| 16,0,2,false=>40| 18,0,2,false=>41| 20,0,2,false=>42| 24,0,2,false=>43| 48,0,2,false=>44| 16,1,2,false=>45| 17,0,2,false=>46| _,_,_,_=>0
private def m_2_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>L256| 4=>L257| _=>[]
private def m_2_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,5,4=>L7| 4,5,8=>L258| 5,5,5=>L9| _,_,_=>[]
private def m_2_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,39,122,36])
 | 0,2=>Fu 4 (p [7,1,9,144,37,12,49,72,121,112])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [27,11,37,58,61,3,65,3,115,2,116,16])
 | 1,3=>Fb fun| 5,4=>(6,0,p [3,6,7,18,9,28,30,70,81,14,85,14,97,14,125,15,126,414])| 5,5=>(60,0,p [3,260,7,298,9,488,30,360,37,118,61,472,65,472,81,244,85,244,97,244,119,420,122,2696,125,378,126,2422])| 5,6=>(4,19,p [3,36,4,21,7,16,9,8,30,17,37,18,61,75,65,71,85,3,95,5,107,8,119,8,122,155,123,79])| 6,4=>(1,0,L265)| 6,5=>(2,10,p [7,8,30,7,37,26,61,42,65,42,69,14,115,4,122,92,123,100])| 6,6=>(74,537,p [7,242,9,93,30,459,37,407,61,1154,65,1154,95,93,107,93,115,254,119,93,123,5427])| 7,4=>(1,0,L265)| 7,5=>(6,34,p [30,35,37,90,61,98,65,98,69,102,115,40,122,232,123,368])| 7,6=>(420,3280,p [30,3320,37,1640,49,760,61,5120,65,5120,69,2840,95,760,107,760,115,1060,119,760,123,36020])| 8,4=>(1,0,L270)| 8,5=>(1,6,p [30,1,37,17,61,26,65,23,69,26,122,50,123,74,127,29])| 9,4=>(1,0,L270)| _,_=>(0,0,[])
 | 1,4=>Fb fun| 5,5=>(24,0,p [3,238,7,239,61,285,65,765,125,159,126,240])| 5,6=>(41,132,p [3,459,7,333,13,205,61,649,65,1221,73,73])| 6,5=>(26,106,p [3,106,7,159,61,624,65,858,69,260,123,742])| 6,6=>(120,438,p [3,846,7,861,61,2760,65,3522,69,642,73,120,123,1842])| 7,5=>(24,54,p [7,81,61,792,65,792,69,648,123,540])| 7,6=>(102,430,p [3,200,7,825,61,2794,65,2936,123,3700])| 8,5=>(2,3,p [61,66,65,66,69,84,123,36])| _,_=>(0,0,[])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,3=>(1,0,L279)| 5,4=>(1260,0,p [3,1190,37,17290,45,1610,65,1610,125,665,126,56700])| 5,5=>(2,0,p [9,12,27,1,37,21,61,40,65,9,73,3,115,6,125,3,126,48])| 5,6=>(26,21,p [3,36,9,50,37,413,61,605,65,50,81,28,101,52,115,78,122,617,126,427])| 5,7=>(17,74,p [3,186,9,29,37,85,61,305,65,29,81,39,115,300,119,34,123,153])| 6,3=>(1,0,L279)| 6,4=>(13,0,L284)| 6,5=>(60,18,p [9,180,27,120,37,738,61,1506,65,180,115,36,122,738,126,1224])| 6,6=>(60,72,p [27,120,37,972,61,1524,81,180,115,144,122,1296,123,720,126,684])| 6,7=>(60,152,p [37,1108,61,1348,81,300,89,60,115,304,123,1632])| 7,3=>(1,0,L279)| 7,4=>(13,0,L284)| 7,5=>(1,0,p [27,2,37,15,61,29,122,15,126,18])| 7,6=>(2,3,p [37,37,61,49,81,10,115,2,119,4,122,45,123,47])| 8,3=>(1,0,L290)| 8,4=>(13,0,L291)| 8,5=>(1,0,p [27,2,37,15,61,26,65,3,122,15,126,18])| 9,3=>(1,0,L290)| 9,4=>(13,0,L291)| 10,3=>(1,0,L290)| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(50,0,p [3,177,7,125,9,309,30,436,49,169,69,478,97,178,125,210,126,3006])| 5,5=>(95,0,p [3,566,7,455,30,65,37,1170,49,695,69,395,97,1865,122,4443,125,717,126,4115])| 5,6=>(201,1517,p [3,2209,7,563,30,1055,37,1558,49,777,79,777,97,2111,107,224,119,1169,122,12663,123,8379,126,3361])| 5,7=>(882,7892,p [3,6434,7,2084,9,4274,30,8203,79,4274,81,526,85,3748,97,1590,107,2158,119,4274,123,65372])| 6,4=>(60,96,p [7,96,9,360,30,330,49,600,65,600,69,360,122,396,126,4380])| 6,5=>(44,252,p [7,26,30,373,49,442,69,274,97,178,122,2010,123,2520,126,1848])| 6,6=>(2,21,p [9,7,30,21,37,11,85,13,119,12,122,36,123,240,126,3])| 6,7=>(60,492,p [3,123,7,69,30,630,37,192,41,375,49,57,85,264,123,5520])| 7,4=>(24,46,p [7,37,30,252,37,63,49,81,69,81,122,586,123,397,126,1694])| 7,5=>(4,30,p [30,41,49,26,69,6,97,2,122,186,123,352,126,116])| 7,6=>(2,18,p [30,21,37,8,49,16,122,66,123,238])| 8,4=>(420,960,p [30,4410,37,300,49,2220,69,4500,122,12480,123,9300,126,27420])| 8,5=>(420,3240,p [7,60,30,4410,49,2520,85,60,122,26160,123,38760,126,11280])| 9,4=>(2,0,p [30,21,49,12,69,32,122,70,123,26,126,120])| _,_=>(0,0,[])
 | 2,4=>Fb fun| 5,5=>(176,0,p [3,2416,7,1628,9,786,45,1188,81,484,97,786,125,1479,126,3954])| 5,6=>(64,0,p [3,446,7,592,9,832,49,560,79,26,81,762,97,400,125,417,126,1552])| 5,7=>(120,686,p [3,2078,7,767,9,532,17,381,30,343,41,428,45,257,79,789,81,840,85,407,123,1753])| 6,5=>(64,158,p [3,158,7,513,9,1106,41,216,49,406,81,790,97,554,126,2300])| 6,6=>(4,20,p [3,8,7,27,9,64,49,44,81,58,97,16,123,154,126,68])| 6,7=>(92,470,p [3,626,7,616,30,141,41,1482,49,558,61,188,81,1390,85,528,123,3156])| 7,5=>(16,69,p [7,108,9,16,45,236,49,180,97,82,123,530,126,656])| 7,6=>(32,194,p [7,199,9,458,49,393,81,514,97,15,123,1915,126,397])| 8,5=>(4,23,p [7,4,49,108,81,74,123,268,126,90])| _,_=>(0,0,[])
 | 2,5=>Fu 420 (p [3,3720,7,3885,49,6300,57,5040,81,6960])
 | 2,6=>Fu 1 (p [3,20,7,9])
 | 3,1=>Fu 4 (p [7,9,34,149])
 | 3,2=>Fb fun| 5,3=>(44,47,p [3,276,7,6,30,139,126,1906])| 5,4=>(64,0,p [3,56,9,314,30,288,61,314,125,71,126,3258])| 5,5=>(420,0,p [4,4860,9,3120,61,2580,73,540,89,540,115,300,119,1020,122,14160,123,8700,125,3090,126,16740])| 5,6=>(47,277,p [3,311,4,146,9,202,61,202,115,484,119,61,122,2495,123,1809,126,842])| 5,7=>(164,1258,p [3,1115,5,1114,9,193,30,109,61,193,65,193,81,193,115,1588,119,3,123,9968])| 6,3=>(52,45,p [3,270,30,189,37,56,126,2358])| 6,4=>(420,285,p [7,120,9,3150,30,1350,49,30,61,3180,126,21420])| 6,5=>(4,26,p [9,15,27,16,61,15,115,48,119,3,122,172,123,246,126,112])| 6,6=>(26,230,p [9,162,30,2,37,3,61,73,95,92,115,236,122,452,123,2359,126,165])| 6,7=>(60,436,p [3,180,9,204,30,52,41,132,61,10,65,118,81,118,95,108,115,592,123,4162])| 7,3=>(2,0,p [3,6,30,9,37,10,126,90])| 7,4=>(2,1,p [9,12,30,8,61,12,122,14,126,106])| 7,5=>(2,21,p [9,9,37,6,95,14,107,3,115,15,122,154,123,223,126,12])| 7,6=>(4,22,p [9,45,30,7,65,5,81,5,107,3,115,14,122,207,123,250,126,53])| 8,3=>(2,0,L333)| 8,4=>(2,4,p [9,10,30,5,37,8,122,50,123,48,126,82])| 8,5=>(2,6,p [9,18,30,3,41,4,65,4,122,132,123,134])| 9,3=>(2,0,L333)| 9,4=>(2,0,p [30,9,37,10,61,6,122,24,123,8,126,100])| 10,3=>(2,0,L333)| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,4=>(1260,0,p [3,5460,7,10395,9,4760,45,17010,125,5285,126,45080])| 5,5=>(60,0,p [7,581,9,710,45,294,57,220,61,122,73,222,89,222,122,1160,125,288,126,2506])| 5,6=>(24,171,p [3,66,7,72,9,312,49,210,61,48,95,27,115,45,122,504,123,1656,126,234])| 5,7=>(59,404,p [3,547,7,224,9,731,49,5,65,82,81,82,95,86,97,4,103,36,115,309,123,2911])| 6,4=>(26,33,p [7,198,9,20,45,318,53,310,122,58,126,1162])| 6,5=>(13,42,p [7,38,45,264,49,193,122,273,123,428,126,366])| 6,6=>(1260,10640,p [7,3920,9,16520,49,4620,95,2940,115,420,122,6020,123,116480,126,8960])| 6,7=>(111,752,p [3,532,7,370,9,1529,49,36,97,408,123,7220])| 7,4=>(24,13,p [7,78,9,130,45,328,49,454,126,1108])| 7,5=>(16,49,p [7,12,45,226,49,382,122,336,123,564,126,496])| 7,6=>(12,92,p [7,41,9,176,49,27,97,21,122,246,123,1022,126,98])| 8,4=>(24,0,L348)| 8,5=>(1,5,p [9,8,49,23,122,21,123,60,126,24])| 9,4=>(24,0,L348)| _,_=>(0,0,[])
 | 3,4=>Fu 1260 (p [3,6580,7,6755,9,4270,49,19705,53,9695,57,17255,65,5145,81,5145,101,5145,105,5145])
 | 3,5=>Fu 4 (p [3,71,7,24])
 | 3,6=>Fu 1 (p [3,24])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fb fun| 5,5=>(60,0,p [3,616,81,1000,89,1000,101,1000,115,1380,122,308,125,712,126,1660])| 5,6=>(1260,0,p [3,8288,7,11620,81,21000,89,21000,101,21000,115,28980,122,50624,125,11466])| 5,7=>(1260,7644,p [3,21028,7,6524,81,13356,89,13356,101,13356,115,36624,122,55720])| 6,4=>(2,3,p [3,10,122,36,126,162])| 6,5=>(420,600,p [7,2220,122,39900,123,6000,126,27420])| 6,6=>(1260,6370,p [7,20370,107,31990,122,119700,123,63700])| 6,7=>(12,128,p [7,93,95,275,115,70,122,278,123,1280])| 7,4=>(4,11,p [122,14,123,110,126,314])| 7,5=>(6,10,p [7,26,122,570,123,100,126,406])| 7,6=>(2,13,p [7,28,107,58,122,190,123,130])| 8,4=>(1,0,p [122,20,126,95])| 8,5=>(2,5,p [7,2,122,190,123,202])| 9,4=>(1,0,p [122,20,126,95])| _,_=>(0,0,[])
 | 4,4=>Fb fun| 5,5=>(60,0,p [9,1296,49,1188,61,432,65,432,73,432,79,96,122,648,125,324,126,5052])| 5,6=>(120,0,p [3,756,7,270,34,840,49,4320,69,1080,122,13128,125,567,126,7350])| 5,7=>(1,9,L367)| 6,5=>(1,0,L368)| 6,6=>(24,69,p [34,12,49,966,69,396,85,102,97,102,122,2706,123,690,126,1266])| 6,7=>(1,9,L367)| 7,5=>(1,0,L368)| 7,6=>(6,23,p [34,26,49,230,69,76,85,14,97,14,122,688,123,558])| 8,5=>(1,0,L368)| _,_=>(0,0,[])
 | 4,5=>Fb fun| 5,6=>(52,0,p [3,244,7,26,49,1872,69,832,125,151,126,3330])| 5,7=>(4,0,p [4,46,34,24,49,172,69,68,85,4,97,4,122,82,123,164,125,41,126,190])| 6,6=>(24,45,p [3,84,49,888,69,366,85,24,97,24,122,264,123,198,126,1512])| 6,7=>(4,35,p [4,58,49,196,69,92,85,28,97,28,122,164,123,350,126,60])| 7,6=>(4,11,p [49,144,69,50,122,14,123,110,126,264])| _,_=>(0,0,[])
 | 4,6=>Fu 6 (p [3,88,7,16,49,272,69,116,85,20,95,22,97,20,109,14])
 | 4,7=>Fu 96 (p [1,107,3,1883,7,816,49,3209])
 | 4,8=>Fu 96 (p [1,347,3,2123,7,816,49,2009])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(420,0,p [3,300,7,2100,9,13380,65,6240,69,2100,85,8340,97,2100,115,7200,122,31500,125,5130,126,32280])| 5,7=>(420,3810,p [3,3840,4,780,34,7590,49,10770,69,5730,85,5730,97,5730,119,6030,122,55440,123,26580,126,5730])| 5,8=>(71,1196,p [3,1191,7,62,34,435,49,781,115,3459,123,8387])| 6,5=>(34,161,p [9,50,49,1040,61,520,65,520,81,520,115,372,119,188,122,2006,126,3164])| 6,6=>(1,9,p [4,4,49,28,69,16,85,16,97,16,115,21,122,134,123,90,126,16])| 6,7=>(1,10,p [34,19,49,32,69,20,85,20,97,20,119,8,122,110,123,100])| 7,5=>(1,11,p [49,18,69,4,79,2,85,6,97,6,115,4,119,25,122,100,123,110,126,38])| 7,6=>(2,28,p [49,27,85,3,97,1,115,73,122,277,123,358,126,3])| 8,5=>(1,0,p [7,1,122,120,123,116])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(1,0,p [3,13,7,3,9,12,61,1,65,7,79,4,81,1,95,10,107,4,115,19,119,4,125,13,126,73])| 5,7=>(2,0,p [3,13,7,7,9,28,61,6,65,4,79,17,81,6,95,15,107,17,115,38,122,92,123,67,125,35,126,147])| 5,8=>(6,60,p [3,68,9,72,34,66,37,6,89,6,107,6,115,42,119,168,122,342,123,818,125,47])| 6,6=>(6,32,p [9,136,49,52,61,122,65,50,81,50,97,72,115,80,119,26,122,216,123,10,126,544])| 6,7=>(2,35,p [34,9,37,2,53,26,61,1,73,1,81,2,89,1,107,1,112,34,119,62,122,142,123,417])| 7,6=>(6,67,p [9,46,37,2,53,72,61,26,65,20,81,22,107,6,115,10,119,160,122,314,123,720,126,214])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(64,0,p [3,1658,7,176,9,704,115,430,119,2002,125,683,126,1710])| 5,8=>(4,0,p [3,125,7,11,34,40,53,44,119,112,122,171,125,32])| 6,7=>(2,17,p [3,22,9,34,61,5,65,5,81,5,115,8,119,56,123,137,126,68])| _,_=>(0,0,[])
 | 5,7=>Fu 1 (p [3,25,7,2,9,8,34,26,61,4,65,4,81,4,122,11])
 | 5,8=>Fu 1 (p [3,31,7,5,34,11])
 | _,_=>Fu 0 []
private def m_3_1_rows : List K7TRow := [
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,85,4,2,2,61,6,3,3,94,7,3,4,120⟩,
⟨1,0,0,3,1,0,T,62,0,0,0,0,0,4,0,4,120,4,1,3,44,4,2,2,0,6,2,4,95,7,2,5,101⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,24,0,0,0,0,0,0,0,0,4,1,3,70,5,1,4,66,5,1,4,81⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,24,0,0,0,0,4,1,3,70,0,0,0,0,5,1,4,66,5,1,4,81⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,22,0,0,0,0,4,1,3,70,4,1,3,70,5,1,4,78,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,12,3,1,2,27,0,0,0,0,0,0,0,0,6,1,5,120,5,1,4,81⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,15,3,1,2,41,0,0,0,0,4,1,3,64,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,10,3,1,2,41,4,1,3,70,0,0,0,0,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,75,3,1,2,49,4,1,3,51,5,1,4,65⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,77,0,0,0,0,3,1,2,45,5,1,4,53,5,1,4,65⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,71,3,1,2,51,0,0,0,0,5,1,4,53,5,1,4,65⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,77,3,1,2,64,3,1,2,34,5,1,4,65,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,35,0,0,0,0,4,1,3,73,4,2,2,53,5,2,3,85,6,2,4,114⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,31,3,1,2,70,0,0,0,0,4,2,2,61,6,2,4,87,6,2,4,111⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,17,3,1,2,72,4,2,2,73,0,0,0,0,6,2,4,87,6,2,4,111⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,35,3,1,2,92,4,2,2,73,4,2,2,61,6,2,4,99,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,98,3,1,2,73,3,2,1,20,5,2,3,72,6,2,4,98⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,28,4,0,4,50,4,0,4,42⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,22,0,0,0,0,4,0,4,51,4,0,4,47⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,29,3,0,3,28,4,0,4,63,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,0,0,0,0,0,0,0,0,0,5,0,5,103,4,0,4,17⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,0,0,0,0,0,3,0,3,17,5,0,5,103,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,0,3,0,3,17,0,0,0,0,5,0,5,103,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,8,2,0,2,28,3,0,3,34,4,0,4,51⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,19,0,0,0,0,2,0,2,16,4,0,4,38,4,0,4,47⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,22,2,0,2,13,0,0,0,0,4,0,4,38,4,0,4,47⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,25,2,0,2,18,2,0,2,28,4,0,4,50,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,24,0,0,0,0,4,1,3,79,4,2,2,53,6,2,4,93,6,2,4,112⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,16,5,0,5,87,4,0,4,17⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,7,0,0,0,0,5,0,5,94,4,0,4,19⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,19,5,0,5,94,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,53,3,1,2,34,5,1,4,70,5,1,4,83⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,8,2,0,2,21,4,0,4,44,4,0,4,48⟩,
⟨1,1,0,3,16,2,F,47,0,1,0,1,35,3,1,2,73,4,2,2,79,4,2,2,61,0,0,0,0,7,2,5,112⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,29,3,0,3,28,0,0,0,0,5,0,5,64⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,30,0,0,0,0,3,0,3,30,0,0,0,0,5,0,5,61⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,30,3,0,3,30,0,0,0,0,0,0,0,0,5,0,5,61⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,30,3,0,3,47,3,0,3,43,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,51,3,1,2,51,3,1,2,48,0,0,0,0,6,1,5,90⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,22,2,0,2,22,2,0,2,28,0,0,0,0,5,0,5,48⟩
]
private def m_3_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 1,0,0,false=>0| 1,0,0,true=>1| 6,0,0,false=>2| 10,0,0,false=>3| 34,0,0,false=>4| 12,0,0,false=>5| 36,0,0,false=>6| 40,0,0,false=>7| 3,0,0,false=>8| 5,0,0,false=>9| 9,0,0,false=>10| 33,0,0,false=>11| 2,1,0,false=>12| 4,1,0,false=>13| 8,1,0,false=>14| 32,1,0,false=>15| 1,1,0,false=>16| 6,1,0,false=>17| 10,1,0,false=>18| 34,1,0,false=>19| 12,1,0,false=>20| 36,1,0,false=>21| 40,1,0,false=>22| 3,1,0,false=>23| 5,1,0,false=>24| 9,1,0,false=>25| 33,1,0,false=>26| 2,0,1,false=>27| 6,0,1,false=>28| 10,0,1,false=>29| 34,0,1,false=>30| 2,1,1,false=>31| 3,0,1,false=>32| 16,0,2,false=>33| 18,0,2,false=>34| 20,0,2,false=>35| 24,0,2,false=>36| 48,0,2,false=>37| 16,1,2,false=>38| 17,0,2,false=>39| _,_,_,_=>0
private def m_3_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>L256| 4=>L257| _=>[]
private def m_3_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 0,9,4=>L399| 0,10,3=>L399| 0,11,2=>L399| 4,5,4=>L7| 4,5,8=>L258| 5,5,5=>L9| _,_,_=>[]
private def m_3_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fb fun| 5,2=>(77,0,L400)| 5,3=>(13,0,L401)| 5,4=>(26,33,p [3,88,9,558,27,66,81,66,115,220,122,278])| 6,2=>(77,0,L400)| 6,3=>(13,0,L401)| 6,4=>(420,600,p [9,8880,27,1200,45,1020,81,1200,115,2400,122,3600,123,4800])| 7,2=>(77,0,L400)| 7,3=>(13,0,L401)| 7,4=>(420,870,p [9,8040,27,1440,81,1440,115,3180,122,5220,123,7260])| 8,2=>(77,0,L400)| 8,3=>(13,0,L401)| 8,4=>(1,5,p [9,3,41,1,45,1,115,10,122,30,123,50])| 9,2=>(77,0,L400)| 9,3=>(13,0,L401)| 10,2=>(77,0,L400)| _,_=>(0,0,[])
 | 0,2=>Fu 6 (p [3,46,9,6,45,20,107,46])
 | 1,1=>Fu 1 []
 | 1,2=>Fb fun| 5,3=>(24,0,L407)| 5,4=>(6,0,p [9,80,37,180,79,74,81,80,115,40,116,40,125,20,126,138])| 5,5=>(24,0,p [9,228,37,882,61,300,65,228,79,456,81,228,115,114,122,366,125,57])| 5,6=>(1,1,p [9,10,37,38,61,11,65,8,79,18,81,10,115,2,116,1,122,17])| 6,3=>(24,0,L407)| 6,4=>(1,0,L411)| 6,5=>(1,0,L412)| 6,6=>(1,0,L413)| 7,3=>(24,0,L407)| 7,4=>(1,0,L411)| 7,5=>(1,0,L412)| 7,6=>(1,0,L413)| 8,3=>(1,0,p [37,51,116,19,126,22])| 8,4=>(1,0,p [37,51,61,3,116,19,122,20,126,19])| 8,5=>(1,0,L412)| 9,3=>(1,0,p [37,51,116,19,126,22])| 9,4=>(1,0,p [37,51,61,3,116,19,122,20,123,19])| 10,3=>(24,0,L407)| _,_=>(0,0,[])
 | 1,3=>Fu 1 (p [13,17,37,1,61,21,65,27,69,26,73,7,122,76])
 | 1,4=>Fu 1 (p [61,30,65,43,69,47])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,3=>(24,0,p [3,27,27,99,125,9,126,1707])| 5,4=>(2,0,p [34,8,53,20,65,20,115,10,122,68,125,5,126,128])| 5,5=>(60,0,p [9,360,61,3288,65,216,73,144,101,144,115,180,119,72,122,3312,125,126,126,840])| 5,6=>(420,320,p [9,400,37,2780,61,25940,65,60,79,340,101,2800,115,640,122,28220,126,2800])| 5,7=>(1,2,p [3,5,27,6,37,2,61,54,115,9,122,59,123,5])| 6,3=>(2,0,L424)| 6,4=>(1,0,L425)| 6,5=>(1,0,L426)| 6,6=>(2,2,p [27,7,37,7,61,124,81,5,89,5,115,4,122,146,123,20])| 6,7=>(1,2,p [27,6,37,2,61,59,115,4,122,54,123,20])| 7,3=>(2,0,L424)| 7,4=>(1,0,L425)| 7,5=>(1,0,L426)| 7,6=>(60,84,p [27,360,37,84,61,3648,95,168,122,4380,123,1068])| 8,3=>(2,0,L424)| 8,4=>(1,0,L425)| 8,5=>(1,0,L426)| 9,3=>(2,0,L424)| 9,4=>(1,0,L425)| 10,3=>(2,0,L424)| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(59,53,p [3,316,7,62,126,3715])| 5,5=>(1,0,p [3,4,4,6,81,5,92,1,115,3,122,41,125,3,126,64])| 5,6=>(6,62,p [4,40,9,32,65,32,115,48,119,32,122,404,123,592,126,190])| 5,7=>(1260,14770,p [9,8750,17,3850,61,910,79,8750,81,280,85,4620,115,8610,119,280,122,3290,123,159600])| 6,4=>(1260,1220,p [3,6040,7,1280,126,82700])| 6,5=>(1,3,p [122,35,123,36,126,61])| 6,6=>(60,612,p [4,72,9,312,79,312,115,480,122,3696,123,6480,126,1620])| 6,7=>(60,656,p [9,260,37,300,41,96,79,288,85,416,115,248,123,7364])| 7,4=>(87,61,p [3,266,7,100,126,6175])| 7,5=>(1,3,p [122,35,123,36,126,61])| 7,6=>(2,27,p [9,3,49,14,59,4,61,5,79,12,95,12,122,148,123,312])| 8,4=>(4,0,p [3,5,7,6,126,296])| 8,5=>(1,3,p [122,41,123,97])| 9,4=>(4,0,p [3,5,7,6,123,296])| _,_=>(0,0,[])
 | 2,4=>Fu 1 (p [9,10,17,12,37,5,61,10,81,15,85,21,89,15,93,12,122,41])
 | 2,5=>Fu 60 (p [3,1107,37,24,81,144,85,891,89,144])
 | 2,6=>Fu 1 (p [3,20,7,5])
 | 3,1=>Fu 24 (p [7,137,34,69])
 | 3,2=>Fb fun| 5,3=>(65,0,L447)| 5,4=>(2,0,p [9,2,73,2,85,2,115,2,125,1,126,120])| 5,5=>(60,0,p [3,288,115,720,122,2604,125,216,126,2940])| 5,6=>(1260,5180,p [9,5040,37,4900,79,5040,89,5040,115,10360,122,72100,123,41720,126,46060])| 5,7=>(62,510,p [3,234,59,368,79,368,81,248,101,73,107,47,115,544,119,175,123,4565])| 6,3=>(65,0,L447)| 6,4=>(1,0,L452)| 6,5=>(1,0,p [65,8,122,57,126,53])| 6,6=>(60,276,p [37,444,59,24,79,24,115,504,122,3492,123,2784,126,1812])| 6,7=>(420,3267,p [7,213,37,2412,59,948,79,948,107,2445,115,1554,123,36276])| 7,3=>(65,0,L447)| 7,4=>(1,0,L452)| 7,5=>(1,0,p [65,8,122,57,126,53])| 7,6=>(420,2460,p [37,2580,59,4920,122,25500,123,35340])| 8,3=>(65,0,L457)| 8,4=>(1,0,L452)| 8,5=>(1,0,p [65,8,122,57,123,53])| 9,3=>(65,0,L457)| 9,4=>(1,0,L452)| 10,3=>(65,0,L457)| _,_=>(0,0,[])
 | 3,3=>Fu 1 (p [9,20,21,10,65,4,81,7,97,20,101,7,105,13,122,61])
 | 3,4=>Fu 1260 (p [3,12513,7,7951,9,26460,105,348])
 | 3,5=>Fu 2 (p [3,32,7,15])
 | 3,6=>Fu 2 (p [3,32,7,15])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fb fun| 5,5=>(19,0,p [3,202,7,103,9,152,81,266,89,266,101,266,115,494,125,256,126,280])| 5,6=>(6,0,p [3,52,7,62,9,48,81,84,89,84,101,84,115,156,122,112,125,72])| 5,7=>(6,48,p [3,136,7,26,9,36,81,36,89,36,101,36,115,216,122,148])| 6,4=>(24,9,p [61,90,65,90,81,90,122,132,126,2022])| 6,5=>(420,480,p [7,1860,97,29160,122,39480,123,4800])| 6,6=>(420,480,p [7,1860,81,29160,122,39480,123,4800])| 6,7=>(4,9,p [7,9,85,286,122,314,123,90])| 7,4=>(24,9,p [61,90,65,90,81,90,122,240,126,2022])| 7,5=>(6,8,p [7,22,85,428,122,564,123,80])| 7,6=>(6,8,p [7,22,81,428,122,564,123,80])| 8,4=>(1,0,p [65,9,122,16,126,85])| 8,5=>(1,2,p [7,1,122,94,123,20,126,78])| 9,4=>(1,0,p [122,16,123,94])| _,_=>(0,0,[])
 | 4,4=>Fb fun| 5,5=>(137,119,p [3,611,7,9,116,1644,126,11011])| 5,6=>(24,0,p [3,252,7,90,49,456,69,144,85,288,97,288,115,360,125,189,126,570])| 5,7=>(6,34,p [3,68,7,4,49,154,69,76,85,72,97,72,115,84,121,6,123,136,126,56])| 6,5=>(2,0,L478)| 6,6=>(16,100,p [3,49,7,3,49,420,59,12,69,224,85,192,97,192,115,100,121,16,123,853,126,235])| 6,7=>(41,259,p [3,212,7,14,49,1265,69,732,85,650,97,650,115,202,119,158,121,41,123,1954])| 7,5=>(2,0,L478)| 7,6=>(6,41,p [49,170,59,1,69,93,85,81,97,81,115,23,119,9,121,6,123,410,126,63])| 8,5=>(2,0,p [7,1,85,15,116,9,123,171])| _,_=>(0,0,[])
 | 4,5=>Fb fun| 5,6=>(34,0,p [3,156,7,188,49,1428,69,320,125,117,126,1768])| 5,7=>(1,0,p [3,3,49,43,69,26,121,1,123,19,125,7,126,51])| 6,6=>(60,0,L485)| 6,7=>(1,5,p [49,48,69,23,85,2,121,1,123,89])| 7,6=>(60,0,L485)| _,_=>(0,0,[])
 | 4,6=>Fu 12 (p [3,176,7,81,49,600,69,112,79,10])
 | 4,7=>Fu 37 (p [1,163,3,502,7,336,49,1646])
 | 4,8=>Fu 1 (p [1,7,3,16,7,9,49,32])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(120,0,p [3,1992,7,645,49,1755,69,135,81,360,85,135,97,135,115,3465,122,11811,125,1584,126,6255])| 5,7=>(2,22,p [3,43,7,1,49,32,95,6,107,6,115,73,119,3,122,240,123,91,126,61])| 5,8=>(60,952,p [3,1156,4,248,49,720,95,180,107,180,109,84,115,2572,123,6052])| 6,5=>(2,1,p [7,2,65,6,81,4,85,8,97,2,122,200,126,216])| 6,6=>(1,12,p [49,17,69,1,85,4,97,4,115,15,119,11,122,93,123,120,126,39])| 6,7=>(420,4680,p [7,180,49,13080,69,6360,85,7620,97,7620,119,9660,122,37080,123,46800])| 7,5=>(2,1,p [7,2,65,6,81,4,85,8,97,2,122,212,126,216])| 7,6=>(11,126,p [7,3,49,208,69,32,85,65,97,65,119,265,122,1320,123,1650])| 8,5=>(420,480,p [7,600,85,1260,122,46560,123,48660])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(134,0,p [3,2198,7,492,9,896,59,99,79,593,95,995,107,995,115,2333,125,1716,126,8752])| 5,7=>(420,0,p [3,3008,4,5160,7,495,9,9575,53,1540,61,2940,65,1950,69,2445,79,560,81,1950,85,2445,95,2240,97,2445,107,3230,115,4415,122,7980,125,6131,126,29315])| 5,8=>(60,768,p [3,948,9,180,34,192,53,780,95,180,107,180,115,672,119,1524,122,1236,123,6720,125,72])| 6,6=>(2,11,p [9,48,61,8,65,26,69,8,81,14,85,26,97,8,115,26,122,38,123,16,126,178])| 6,7=>(4,59,p [53,64,81,6,95,6,112,22,119,120,122,98,123,732])| 7,6=>(6,70,p [9,92,34,6,81,18,115,4,119,142,122,114,123,818,126,164])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(128,0,p [3,3394,7,688,9,1728,81,384,115,1008,119,2832,125,1127,126,902])| 5,8=>(120,0,p [3,3351,7,645,53,1620,81,360,115,945,119,2655,122,1353,125,972])| 6,7=>(148,1127,p [3,2586,7,232,9,1998,81,444,115,602,119,3838,123,6842,126,3710])| _,_=>(0,0,[])
 | 5,7=>Fu 2 (p [3,55,7,4,81,4,119,47])
 | 5,8=>Fu 2 (p [3,59,7,16,119,3])
 | _,_=>Fu 0 []
private def m_4_1_rows : List K7TRow := [
⟨2,0,0,2,6,0,F,57,0,1,0,1,12,0,0,0,0,0,0,0,0,4,1,3,61,5,1,4,81,5,1,4,87⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,13,0,0,0,0,4,1,3,60,0,0,0,0,5,1,4,81,5,1,4,87⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,24,0,0,0,0,4,1,3,65,4,1,3,65,5,1,4,87,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,11,3,1,2,29,0,0,0,0,0,0,0,0,6,1,5,114,5,1,4,87⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,15,3,1,2,41,0,0,0,0,4,1,3,65,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,15,3,1,2,41,4,1,3,65,0,0,0,0,6,1,5,120,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,71,3,1,2,48,4,1,3,46,5,1,4,75⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,63,0,0,0,0,3,1,2,46,5,1,4,56,5,1,4,75⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,61,3,1,2,48,0,0,0,0,5,1,4,56,5,1,4,75⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,79,3,1,2,51,3,1,2,48,5,1,4,62,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,11,0,0,0,0,4,1,3,64,4,2,2,63,5,2,3,102,6,2,4,120⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,15,3,1,2,48,0,0,0,0,4,2,2,63,6,2,4,114,6,2,4,120⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,15,3,1,2,50,4,2,2,62,0,0,0,0,6,2,4,114,6,2,4,120⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,38,3,1,2,76,4,2,2,63,4,2,2,63,6,2,4,120,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,90,3,1,2,51,3,2,1,31,5,2,3,79,6,2,4,109⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,17,4,0,4,60,4,0,4,43⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,4,0,4,60,4,0,4,37⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,31,3,0,3,29,4,0,4,60,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,10,0,0,0,0,0,0,0,0,5,0,5,99,4,0,4,11⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,6,0,0,0,0,3,0,3,9,5,0,5,105,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,7,3,0,3,8,0,0,0,0,5,0,5,105,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,16,2,0,2,11,3,0,3,31,4,0,4,62⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,12,0,0,0,0,2,0,2,8,4,0,4,41,4,0,4,59⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,12,2,0,2,8,0,0,0,0,4,0,4,41,4,0,4,59⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,25,2,0,2,31,2,0,2,17,4,0,4,47,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,31,0,0,0,0,4,1,3,76,4,2,2,61,6,2,4,106,6,2,4,87⟩,
⟨1,1,0,2,2,1,T,61,0,1,0,1,0,0,0,0,0,4,1,3,45,4,1,3,52,6,1,5,120,6,1,5,23⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,16,5,0,5,94,4,0,4,10⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,16,0,0,0,0,5,0,5,94,4,0,4,10⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,17,5,0,5,96,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,27,3,1,2,39,5,1,4,79,5,1,4,96⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,12,2,0,2,17,4,0,4,33,4,0,4,58⟩,
⟨1,1,0,3,16,2,F,47,0,1,0,1,40,3,1,2,75,4,2,2,62,4,2,2,63,0,0,0,0,7,2,5,120⟩,
⟨1,1,0,2,16,2,T,47,0,1,0,1,7,3,1,2,16,4,1,3,45,4,1,3,52,0,0,0,0,7,1,6,120⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,24,3,0,3,17,0,0,0,0,5,0,5,79⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,15,0,0,0,0,3,0,3,26,0,0,0,0,5,0,5,79⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,15,3,0,3,26,0,0,0,0,0,0,0,0,5,0,5,79⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,28,3,0,3,45,3,0,3,47,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,45,3,1,2,45,3,1,2,47,0,0,0,0,6,1,5,103⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,11,2,0,2,24,2,0,2,17,0,0,0,0,5,0,5,68⟩
]
private def m_4_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,0,false=>0| 10,0,0,false=>1| 34,0,0,false=>2| 12,0,0,false=>3| 36,0,0,false=>4| 40,0,0,false=>5| 3,0,0,false=>6| 5,0,0,false=>7| 9,0,0,false=>8| 33,0,0,false=>9| 2,1,0,false=>10| 4,1,0,false=>11| 8,1,0,false=>12| 32,1,0,false=>13| 1,1,0,false=>14| 6,1,0,false=>15| 10,1,0,false=>16| 34,1,0,false=>17| 12,1,0,false=>18| 36,1,0,false=>19| 40,1,0,false=>20| 3,1,0,false=>21| 5,1,0,false=>22| 9,1,0,false=>23| 33,1,0,false=>24| 2,0,1,false=>25| 2,0,1,true=>26| 6,0,1,false=>27| 10,0,1,false=>28| 34,0,1,false=>29| 2,1,1,false=>30| 3,0,1,false=>31| 16,0,2,false=>32| 16,0,2,true=>33| 18,0,2,false=>34| 20,0,2,false=>35| 24,0,2,false=>36| 48,0,2,false=>37| 16,1,2,false=>38| 17,0,2,false=>39| _,_,_,_=>0
private def m_4_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>L256| 4=>L257| _=>[]
private def m_4_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,5,8=>p [49,1,69,1,85,1,97,1,109,1,122,1,123,1,127,4]| 5,5,5=>L9| _,_,_=>[]
private def m_4_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,31,27,2,37,7,122,29])
 | 0,2=>Fu 2 (p [3,15,9,3,37,17,116,11])
 | 1,1=>Fu 1 []
 | 1,2=>Fb fun| 5,3=>(24,0,L513)| 5,4=>(1,0,p [9,4,37,45,81,4,115,2,116,1,125,1,126,24])| 5,5=>(16,0,p [9,44,27,56,37,750,61,164,65,164,79,72,81,44,115,22,122,66,125,11])| 5,6=>(420,132,p [9,1320,27,1404,37,19704,61,4140,65,4140,79,1824,81,1320,115,264,122,1848])| 6,3=>(24,0,L513)| 6,4=>(1,0,L517)| 6,5=>(420,220,p [9,2200,27,3120,37,18560,61,3260,65,3260,79,3540,81,2200,115,440,122,3080])| 6,6=>(2,0,L519)| 7,3=>(24,0,L513)| 7,4=>(1,0,L517)| 7,5=>(1,0,p [27,13,37,51,61,9,65,9,79,10,116,4,127,7])| 7,6=>(2,0,L519)| 8,3=>(24,0,L521)| 8,4=>(1,0,L517)| 8,5=>(1,0,p [27,10,37,51,61,2,65,2,116,11,122,10,123,10])| 9,3=>(24,0,L521)| 9,4=>(1,0,L517)| 10,3=>(24,0,L513)| _,_=>(0,0,[])
 | 1,3=>Fb fun| 5,4=>(6,0,L523)| 5,5=>(4,0,p [61,64,65,72,69,54,95,6,107,6,115,26,119,6,122,38,123,76,125,19,126,126])| 5,6=>(25,73,p [4,91,61,620,65,670,69,302,73,220,115,55,122,292,123,730])| 6,4=>(6,0,L523)| 6,5=>(4,19,p [61,64,65,72,69,35,95,6,107,6,115,26,119,6,122,76,123,190,126,88])| 6,6=>(60,144,p [61,1488,65,1608,69,912,73,528,115,132,122,732,123,1596])| 7,4=>(6,0,L523)| 7,5=>(2,19,p [61,32,65,36,69,27,115,22,122,92,123,206,127,10])| 7,6=>(420,1140,p [61,10185,65,11025,69,6285,73,3465,115,1155,122,5685,123,12525])| 8,4=>(6,0,p [3,4,7,9,65,108,115,66,126,327])| 8,5=>(6,0,p [61,140,65,152,69,68,73,44,119,22,122,114,123,114])| 9,4=>(6,0,p [3,4,7,9,115,66,123,435])| _,_=>(0,0,[])
 | 1,4=>Fu 41 (p [3,183,7,266,61,1107,65,1189,73,47])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,3=>(65,0,L534)| 5,4=>(1,0,L535)| 5,5=>(4,0,p [9,4,37,38,61,140,65,4,115,6,122,46,125,1,126,64])| 5,6=>(1,1,p [9,5,27,1,37,4,61,35,65,3,95,2,115,4,122,18,123,5,126,14])| 5,7=>(64,233,p [3,417,9,54,61,2080,81,73,95,19,115,928,119,9,123,1025])| 6,3=>(65,0,L534)| 6,4=>(1,0,L535)| 6,5=>(2,0,L539)| 6,6=>(24,39,p [9,78,27,24,37,123,61,897,81,72,95,18,115,156,122,405,123,312,126,177])| 6,7=>(11,26,p [37,93,61,396,81,35,89,2,95,35,115,30,119,22,123,260])| 7,3=>(65,0,L534)| 7,4=>(1,0,L535)| 7,5=>(2,0,L539)| 7,6=>(4,13,p [27,12,37,19,61,143,81,4,95,21,115,21,122,61,123,135])| 8,3=>(65,0,L543)| 8,4=>(1,0,L535)| 8,5=>(2,0,p [37,23,61,69,65,1,75,1,95,1,122,28,126,31])| 9,3=>(65,0,L543)| 9,4=>(1,0,L535)| 10,3=>(65,0,L534)| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(1,0,L545)| 5,5=>(24,0,p [9,60,49,30,81,144,97,90,122,30,125,15,126,1530])| 5,6=>(24,198,p [4,153,49,75,79,75,85,42,97,21,107,54,119,57,122,606,123,2016,126,660])| 5,7=>(60,432,p [9,72,17,468,37,216,79,72,81,216,85,828,107,24,119,180,123,4908])| 6,4=>(1,0,L545)| 6,5=>(13,5,p [9,50,49,10,81,73,97,60,122,70,126,825])| 6,6=>(4,26,p [4,6,37,1,81,1,85,22,91,2,107,1,115,16,122,103,123,289,126,122])| 6,7=>(13,86,p [17,160,37,23,41,8,79,37,81,13,85,148,123,1032])| 7,4=>(1,0,L545)| 7,5=>(1,0,p [49,5,81,11,122,10,126,60])| 7,6=>(2,17,p [9,3,85,17,91,2,95,13,122,55,123,227])| 8,4=>(1,0,L545)| 8,5=>(1,0,p [49,5,122,10,123,71])| 9,4=>(1,0,p [3,5,123,56])| _,_=>(0,0,[])
 | 2,4=>Fu 1 (p [3,4,9,1,17,32,81,4,85,14,89,3,93,6])
 | 2,5=>Fu 2 (p [3,37,7,9,81,4])
 | 2,6=>Fu 1 (p [3,19,7,5])
 | 3,1=>Fu 1 (p [7,4,34,19])
 | 3,2=>Fb fun| 5,3=>(65,0,L560)| 5,4=>(4,0,p [9,12,34,8,45,30,61,4,73,8,85,4,89,4,115,10,125,5,126,204])| 5,5=>(2,0,p [3,12,115,30,122,96,125,9,126,96])| 5,6=>(60,354,p [3,102,9,324,37,12,61,108,79,96,89,108,115,822,119,108,122,3306,123,2802,126,1788])| 5,7=>(33,302,p [3,199,5,379,7,2,59,66,79,66,81,66,115,286,119,66,123,2425])| 6,3=>(65,0,L560)| 6,4=>(1,0,p [45,15,122,12,126,48])| 6,5=>(1,0,p [9,15,122,60,126,48])| 6,6=>(2,13,p [9,13,37,4,79,1,81,4,95,1,115,24,119,5,122,109,123,125,126,45])| 6,7=>(27,220,p [9,153,37,32,59,196,81,32,115,244,119,32,123,2364])| 7,3=>(65,0,L560)| 7,4=>(1,0,L569)| 7,5=>(1,0,p [9,15,122,60,126,48])| 7,6=>(1,9,p [9,6,59,12,115,6,122,54,123,102])| 8,3=>(65,0,L560)| 8,4=>(1,0,L569)| 8,5=>(1,0,p [45,15,122,60,123,48])| 9,3=>(65,0,L560)| 9,4=>(1,0,L569)| 10,3=>(65,0,L560)| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,4=>(53,0,L572)| 5,5=>(41,0,L573)| 5,6=>(29,0,L574)| 5,7=>(17,72,p [3,90,21,68,37,34,45,289,81,34,97,230,115,4,119,34,123,646])| 6,4=>(53,0,L572)| 6,5=>(41,0,L573)| 6,6=>(29,0,L574)| 6,7=>(1,3,p [45,17,97,5,115,1,123,61])| 7,4=>(53,0,L572)| 7,5=>(41,0,L573)| 7,6=>(29,0,L574)| 8,4=>(53,0,p [3,312,7,104,9,795,30,106,126,1296])| 8,5=>(41,0,p [3,168,7,56,9,615,30,82,126,1296])| 9,4=>(53,0,p [3,312,7,104,9,795,30,106,123,1296])| _,_=>(0,0,[])
 | 3,4=>Fu 1260 (p [3,15976,7,5325,9,15477,103,2520])
 | 3,5=>Fu 1 (p [3,16,7,6])
 | 3,6=>Fu 1 (p [3,16,7,6])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 60 (p [7,216,34,3360,85,2112])
 | 4,4=>Fb fun| 5,5=>(1260,0,L583)| 5,6=>(60,0,p [3,348,9,360,34,780,49,2100,61,180,65,180,69,600,81,180,115,240,122,1164,125,396,126,3120])| 5,7=>(6,20,p [34,58,49,246,69,96,85,36,97,36,115,64,122,174,123,388,125,47,126,144])| 6,5=>(1260,0,L583)| 6,6=>(1,12,p [34,1,49,36,69,11,85,1,91,5,97,1,115,21,122,48,123,120,126,20])| 6,7=>(11,91,p [34,97,49,524,69,204,85,139,97,139,115,35,119,73,122,364,123,910])| 7,5=>(1260,0,L583)| 7,6=>(2,0,p [34,31,49,85,85,15,97,15,122,89,123,89,126,8])| 8,5=>(1260,0,p [3,560,49,51660,85,7560,115,18200,123,72100])| _,_=>(0,0,[])
 | 4,5=>Fu 6 (p [3,2,49,442,69,170,85,102,97,102,109,66,119,28])
 | 4,6=>Fu 1260 (p [3,22899,49,56974,69,24214,85,1315,97,1315,115,3999])
 | 4,7=>Fu 1 (p [1,2,3,19,7,6,49,42,115,1,116,6])
 | 4,8=>Fu 1 (p [1,7,3,19,7,4,49,38])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(1,0,L594)| 5,7=>(2,31,p [4,3,9,24,79,2,95,2,107,2,115,77,119,16,122,202,123,286,126,78])| 5,8=>(1,15,p [7,1,49,11,109,13,115,48,123,150])| 6,5=>(1,0,p [34,33,49,11,126,76])| 6,6=>(1,0,L594)| 6,7=>(1,21,p [49,8,115,26,119,28,122,100,123,226])| 7,5=>(1,0,p [34,33,49,11,126,76])| 7,6=>(1,0,p [49,11,119,33,122,75,123,76])| 8,5=>(1,0,p [49,11,115,33,123,76])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(172,0,p [3,1326,9,2832,34,1044,61,470,65,470,81,470,115,3864,125,1321,126,13736])| 5,7=>(60,0,p [3,442,9,340,53,660,61,170,65,170,81,170,115,1360,119,340,122,4736,125,459,126,4840])| 5,8=>(6,67,p [3,87,34,36,53,91,61,6,65,6,73,13,81,6,89,13,101,13,115,60,119,150,122,624,123,626])| 6,6=>(19,51,p [9,481,34,170,61,136,65,136,81,136,115,204,122,468,126,1697])| 6,7=>(2,21,p [53,35,61,11,65,2,81,2,101,9,115,5,119,50,122,181,123,307])| 7,6=>(1,0,p [9,11,27,33,34,33,122,32,126,76])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(2,0,p [3,36,9,22,34,28,115,34,119,4,125,15,126,104])| 5,8=>(6,0,p [3,16,4,102,53,132,73,60,79,6,89,60,95,6,101,60,115,66,119,66,123,508,125,82])| 6,7=>(2,0,p [9,52,27,8,34,38,61,15,65,15,81,15,126,135])| _,_=>(0,0,[])
 | 5,7=>Fu 120 (p [3,3323,9,1108,119,3323])
 | 5,8=>Fu 6 (p [3,183,7,34,119,69])
 | _,_=>Fu 0 []
private def m_6_1_rows : List K7TRow := [
⟨2,0,0,2,6,0,F,57,0,1,0,1,6,0,0,0,0,0,0,0,0,4,1,3,25,5,1,4,51,5,1,4,38⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,5,0,0,0,0,4,1,3,26,0,0,0,0,5,1,4,51,5,1,4,38⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,5,0,0,0,0,4,1,3,32,4,1,3,32,5,1,4,51,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,6,3,1,2,16,0,0,0,0,0,0,0,0,6,1,5,60,5,1,4,38⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,6,3,1,2,22,0,0,0,0,4,1,3,32,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,6,3,1,2,22,4,1,3,32,0,0,0,0,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,32,3,1,2,21,4,1,3,29,5,1,4,38⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,29,0,0,0,0,3,1,2,15,5,1,4,38,5,1,4,38⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,29,3,1,2,15,0,0,0,0,5,1,4,38,5,1,4,38⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,39,3,1,2,22,3,1,2,21,5,1,4,38,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,5,0,0,0,0,4,1,3,23,4,2,2,32,5,2,3,60,6,2,4,60⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,6,3,1,2,22,0,0,0,0,4,2,2,32,6,2,4,60,6,2,4,60⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,6,3,1,2,19,4,2,2,36,0,0,0,0,6,2,4,60,6,2,4,60⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,8,3,1,2,36,4,2,2,40,4,2,2,36,6,2,4,60,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,43,3,1,2,22,3,2,1,8,5,2,3,47,6,2,4,60⟩,
⟨2,0,1,2,2,0,T,61,0,1,0,1,5,0,0,0,0,4,1,3,20,4,1,3,33,5,1,4,14,6,1,5,48⟩,
⟨2,0,1,2,4,0,T,59,0,1,0,1,3,3,1,2,6,0,0,0,0,4,1,3,16,6,1,5,48,6,1,5,48⟩,
⟨2,0,1,2,8,0,T,55,0,1,0,1,3,3,1,2,6,4,1,3,16,0,0,0,0,6,1,5,48,6,1,5,48⟩,
⟨2,0,1,2,32,0,T,31,0,1,0,1,5,3,1,2,12,4,1,3,22,4,1,3,33,6,1,5,48,0,0,0,0⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,4,0,4,27,4,0,4,26⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,10,0,0,0,0,4,0,4,27,4,0,4,23⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,10,3,0,3,7,4,0,4,43,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,3,0,0,0,0,0,0,0,0,5,0,5,57,4,0,4,0⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,4,0,0,0,0,3,0,3,5,5,0,5,51,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,4,3,0,3,10,0,0,0,0,5,0,5,46,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,10,2,0,2,7,3,0,3,13,4,0,4,30⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,9,0,0,0,0,2,0,2,4,4,0,4,27,4,0,4,20⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,9,2,0,2,5,0,0,0,0,4,0,4,27,4,0,4,19⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,13,2,0,2,10,2,0,2,7,4,0,4,30,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,5,0,5,49,4,0,4,4⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,10,0,0,0,0,5,0,5,49,4,0,4,1⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,6,3,0,3,5,5,0,5,49,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,10,3,1,2,10,5,1,4,57,5,1,4,43⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,6,2,0,2,5,4,0,4,27,4,0,4,23⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,15,3,0,3,7,0,0,0,0,5,0,5,38⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,9,0,0,0,0,3,0,3,13,0,0,0,0,5,0,5,38⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,9,3,0,3,13,0,0,0,0,0,0,0,0,5,0,5,38⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,15,3,0,3,22,3,0,3,23,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,16,3,1,2,22,3,1,2,22,0,0,0,0,6,1,5,60⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,10,2,0,2,7,2,0,2,5,0,0,0,0,5,0,5,38⟩
]
private def m_6_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,0,false=>0| 10,0,0,false=>1| 34,0,0,false=>2| 12,0,0,false=>3| 36,0,0,false=>4| 40,0,0,false=>5| 3,0,0,false=>6| 5,0,0,false=>7| 9,0,0,false=>8| 33,0,0,false=>9| 2,1,0,false=>10| 4,1,0,false=>11| 8,1,0,false=>12| 32,1,0,false=>13| 1,1,0,false=>14| 2,1,0,true=>15| 4,1,0,true=>16| 8,1,0,true=>17| 32,1,0,true=>18| 6,1,0,false=>19| 10,1,0,false=>20| 34,1,0,false=>21| 12,1,0,false=>22| 36,1,0,false=>23| 40,1,0,false=>24| 3,1,0,false=>25| 5,1,0,false=>26| 9,1,0,false=>27| 33,1,0,false=>28| 6,0,1,false=>29| 10,0,1,false=>30| 34,0,1,false=>31| 2,1,1,false=>32| 3,0,1,false=>33| 18,0,2,false=>34| 20,0,2,false=>35| 24,0,2,false=>36| 48,0,2,false=>37| 16,1,2,false=>38| 17,0,2,false=>39| _,_,_,_=>0
private def m_6_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>L256| 4=>L257| _=>[]
private def m_6_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,5,8=>L258| 5,5,5=>L9| _,_,_=>[]
private def m_6_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 12 (p [3,11,7,21])
 | 0,2=>Fu 1 (p [3,3])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 60 (p [7,109,37,671,55,22,61,300,65,300,115,22,116,518])
 | 1,3=>Fu 1 (p [7,2,61,10,65,9,69,14,115,4])
 | 1,4=>Fu 23 (p [3,20,7,181,34,14,61,147,65,147,115,78])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 (p [61,7,69,5,75,4,85,6,95,18,122,2])
 | 2,3=>Fb fun| 5,4=>(2,0,L618)| 5,5=>(60,0,L619)| 5,6=>(2,1,p [9,2,37,8,59,4,85,20,97,8,115,4,122,16,126,42])| 5,7=>(60,144,p [9,144,17,360,37,240,79,144,81,240,85,696,115,240,123,1344])| 6,4=>(2,0,L618)| 6,5=>(60,0,L619)| 6,6=>(60,72,p [9,72,37,240,59,96,85,528,97,240,115,216,122,696,123,408,126,1176])| 6,7=>(11,25,p [9,25,37,77,59,4,79,29,81,44,85,162,95,3,123,271])| 7,4=>(2,0,L618)| 7,5=>(60,0,L619)| 7,6=>(1,0,p [59,6,75,2,81,2,85,12,122,14,123,8,126,10])| 8,4=>(2,0,L625)| 8,5=>(60,0,p [7,96,95,240,116,240,126,1632])| 9,4=>(2,0,L625)| _,_=>(0,0,[])
 | 2,4=>Fu 6 (p [3,5,7,36,17,45,37,42,41,6,81,24])
 | 2,5=>Fu 6 (p [3,38,7,36,37,18])
 | 2,6=>Fu 2 (p [3,15,7,12])
 | 3,1=>Fu 12 (p [3,11,7,21])
 | 3,2=>Fb fun| 5,3=>(60,0,L630)| 5,4=>(4,0,L631)| 5,5=>(1,0,L632)| 5,6=>(24,9,L633)| 5,7=>(25,43,p [37,37,59,63,79,63,81,40,85,60,97,247,107,255,123,393])| 6,3=>(60,0,L630)| 6,4=>(4,0,L631)| 6,5=>(1,0,L632)| 6,6=>(24,9,L633)| 6,7=>(12,23,p [59,29,79,29,81,11,85,17,97,109,107,126,116,19,123,230])| 7,3=>(60,0,L630)| 7,4=>(4,0,L631)| 7,5=>(1,0,L632)| 7,6=>(1,0,p [59,15,81,4,97,14,122,18,123,3])| 8,3=>(60,0,L637)| 8,4=>(4,0,L638)| 8,5=>(1,0,p [107,1,115,10,116,4,122,11,123,21])| 9,3=>(60,0,L637)| 9,4=>(4,0,L638)| 10,3=>(60,0,L630)| _,_=>(0,0,[])
 | 3,3=>Fu 1 (p [7,2,9,12,21,4,37,3,81,4,97,7])
 | 3,4=>Fu 1260 (p [3,6440,7,4620,9,5880,34,2520,103,3780])
 | 3,5=>Fu 1 L642
 | 3,6=>Fu 1 L642
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 (p [85,29,107,31,122,27])
 | 4,4=>Fb fun| 5,5=>(1,0,L644)| 5,6=>(2,0,L645)| 5,7=>(2,23,p [34,4,49,26,85,1,97,1,109,1,115,53,122,132,123,230,126,5])| 6,5=>(1,0,L644)| 6,6=>(2,0,L645)| 6,7=>(2,23,p [34,4,49,26,85,1,97,1,109,1,115,53,122,132,123,235])| 7,5=>(1,0,L644)| 7,6=>(1,0,p [49,13,115,9,122,45,123,38])| 8,5=>(1,0,p [34,9,49,13,122,7,126,38])| _,_=>(0,0,[])
 | 4,5=>Fb fun| 5,6=>(6,0,L650)| 5,7=>(1,0,p [4,2,34,9,49,22,69,9,122,21,126,27])| 6,6=>(6,0,L650)| 6,7=>(1,0,p [4,2,34,9,49,22,69,9,122,21,123,27])| 7,6=>(6,0,p [7,6,49,124,69,46,115,46,123,172])| _,_=>(0,0,[])
 | 4,6=>Fu 6 (p [3,34,7,4,34,14,49,152,69,74,85,20,97,20,109,20,115,20])
 | 4,7=>Fu 276 (p [1,260,3,2373,7,1012,49,5885,115,2297])
 | 4,8=>Fu 420 (p [1,1380,3,3730,7,1175,49,7725,115,2265])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(2,0,L657)| 5,7=>(1,1,p [4,14,34,16,49,7,69,7,85,7,97,7,109,7,122,60,123,10])| 5,8=>(29,195,p [7,80,109,82,115,833,123,1950])| 6,5=>(60,0,L660)| 6,6=>(2,0,L657)| 6,7=>(1,0,p [4,15,34,22,109,5,122,55,123,18])| 7,5=>(60,0,L660)| 7,6=>(1,0,p [115,22,122,32,123,38])| 8,5=>(60,0,p [7,72,34,1320,126,2064])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(1,0,p [3,3,119,22,126,29])| 5,7=>(1,0,p [34,10,119,12,122,10,126,38])| 5,8=>(1,9,p [110,9,119,31,122,21,123,108,127,7])| 6,6=>(1,0,p [3,3,119,22,126,29])| 6,7=>(1,0,p [119,22,122,10,123,38])| 7,6=>(1,0,p [3,3,119,22,123,29])| _,_=>(0,0,[])
 | 5,6=>Fu 6 (p [3,34,4,42,34,90,53,42,73,42,89,42,101,42,122,72])
 | 5,7=>Fu 4 (p [3,57,34,63,119,6])
 | 5,8=>Fu 1 (p [3,17,34,9])
 | _,_=>Fu 0 []
private def m_7_1_rows : List K7TRow := [
⟨2,0,0,2,6,0,F,57,0,1,0,1,4,0,0,0,0,0,0,0,0,4,1,3,31,5,1,4,44,5,1,4,41⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,4,0,0,0,0,4,1,3,31,0,0,0,0,5,1,4,44,5,1,4,41⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,4,0,0,0,0,4,1,3,36,4,1,3,35,5,1,4,45,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,4,3,1,2,15,0,0,0,0,0,0,0,0,6,1,5,60,5,1,4,41⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,4,3,1,2,20,0,0,0,0,4,1,3,36,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,4,3,1,2,20,4,1,3,36,0,0,0,0,6,1,5,60,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,23,3,1,2,23,4,1,3,33,5,1,4,41⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,23,0,0,0,0,3,1,2,12,5,1,4,44,5,1,4,41⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,22,3,1,2,13,0,0,0,0,5,1,4,44,5,1,4,41⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,30,3,1,2,23,3,1,2,23,5,1,4,44,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,38,3,1,2,22,3,2,1,12,5,2,3,48,6,2,4,60⟩,
⟨2,0,1,2,1,0,T,62,0,0,0,0,0,3,0,3,51,3,1,2,10,3,1,2,12,5,1,4,14,6,1,5,33⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,9,4,0,4,30,4,0,4,22⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,10,0,0,0,0,4,0,4,30,4,0,4,20⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,16,4,0,4,33,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,5,0,0,0,0,0,0,0,0,5,0,5,52,4,0,4,4⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,4,0,0,0,0,3,0,3,5,5,0,5,51,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,6,3,0,3,7,0,0,0,0,5,0,5,47,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,8,2,0,2,6,3,0,3,8,4,0,4,38⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,7,0,0,0,0,2,0,2,3,4,0,4,30,4,0,4,20⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,7,2,0,2,6,0,0,0,0,4,0,4,32,4,0,4,15⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,10,2,0,2,9,2,0,2,9,4,0,4,33,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,6,5,0,5,47,4,0,4,7⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,9,0,0,0,0,5,0,5,47,4,0,4,5⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,6,5,0,5,47,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,7,3,1,2,12,5,1,4,48,5,1,4,53⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,6,2,0,2,4,4,0,4,30,4,0,4,20⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,10,3,0,3,9,0,0,0,0,5,0,5,41⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,10,0,0,0,0,3,0,3,9,0,0,0,0,5,0,5,41⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,9,3,0,3,10,0,0,0,0,0,0,0,0,5,0,5,41⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,14,3,0,3,22,3,0,3,24,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,17,3,1,2,20,3,1,2,23,0,0,0,0,6,1,5,60⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,9,2,0,2,6,2,0,2,4,0,0,0,0,5,0,5,41⟩
]
private def m_7_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,0,false=>0| 10,0,0,false=>1| 34,0,0,false=>2| 12,0,0,false=>3| 36,0,0,false=>4| 40,0,0,false=>5| 3,0,0,false=>6| 5,0,0,false=>7| 9,0,0,false=>8| 33,0,0,false=>9| 1,1,0,false=>10| 1,1,0,true=>11| 6,1,0,false=>12| 10,1,0,false=>13| 34,1,0,false=>14| 12,1,0,false=>15| 36,1,0,false=>16| 40,1,0,false=>17| 3,1,0,false=>18| 5,1,0,false=>19| 9,1,0,false=>20| 33,1,0,false=>21| 6,0,1,false=>22| 10,0,1,false=>23| 34,0,1,false=>24| 2,1,1,false=>25| 3,0,1,false=>26| 18,0,2,false=>27| 20,0,2,false=>28| 24,0,2,false=>29| 48,0,2,false=>30| 16,1,2,false=>31| 17,0,2,false=>32| _,_,_,_=>0
private def m_7_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>L256| 4=>L257| _=>[]
private def m_7_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,5,8=>L258| 5,5,5=>L9| _,_,_=>[]
private def m_7_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 2 (p [7,3])
 | 0,2=>Fu 2 (p [7,3])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 2 (p [3,7,37,13,75,6])
 | 1,3=>Fu 24 (p [7,81,13,48,61,168,65,192,69,69,115,192,121,312])
 | 1,4=>Fu 6 (p [3,10,7,42,34,18,61,24,65,30,121,78])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 1 (p [3,1,7,1,61,7,65,6,81,4])
 | 2,3=>Fu 1 (p [9,8,17,12,55,5,85,11,122,1])
 | 2,4=>Fu 6 (p [3,25,7,28,9,45,55,12])
 | 2,5=>Fu 2 (p [3,15,7,9])
 | 2,6=>Fu 2 (p [3,15,7,9])
 | 3,1=>Fu 2 (p [7,5,34,9])
 | 3,2=>Fu 1 (p [65,4,81,15,97,4,101,4,122,15])
 | 3,3=>Fu 1 (p [9,8,21,14,37,1,55,4,97,9,122,6])
 | 3,4=>Fu 60 (p [3,268,7,240,9,516,37,60,55,60])
 | 3,5=>Fu 1 L642
 | 3,6=>Fu 1 L642
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 (p [34,15,81,33,122,15])
 | 4,4=>Fb fun| 5,5=>(4,0,L684)| 5,6=>(1,0,L685)| 5,7=>(2,29,L686)| 6,5=>(4,0,L684)| 6,6=>(1,0,L685)| 6,7=>(2,29,L686)| 7,5=>(4,0,L684)| 7,6=>(1,0,p [85,1,95,3,97,1,122,34,123,43])| 8,5=>(4,0,p [3,3,81,4,95,12,126,167])| _,_=>(0,0,[])
 | 4,5=>Fb fun| 5,6=>(1,0,p [49,12,69,12,126,36])| 5,7=>(1,0,p [49,14,69,13,79,1,115,1,122,29,126,33])| 6,6=>(1,0,p [49,12,69,12,126,36])| 6,7=>(1,0,p [49,14,69,13,79,1,115,1,122,29,123,33])| 7,6=>(1,0,p [49,12,69,12,123,36])| _,_=>(0,0,[])
 | 4,6=>Fu 6 (p [3,18,7,4,49,135,69,105,85,39,97,39,109,39,113,15])
 | 4,7=>Fu 1 (p [3,10,7,4,49,17,59,1,69,2,79,3,119,1])
 | 4,8=>Fu 276 (p [1,796,3,2469,7,1196,49,3973,79,385,119,276])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(1,0,L696)| 5,7=>(1,9,p [95,12,109,14,115,18,122,62,123,90])| 5,8=>(1,7,p [109,13,115,26,122,15,123,70])| 6,5=>(1,0,p [119,19,122,3,126,41])| 6,6=>(1,0,L696)| 6,7=>(1,9,p [95,22,115,4,119,4,122,62,123,104])| 7,5=>(1,0,p [119,19,122,3,126,41])| 7,6=>(1,0,p [4,7,119,19,122,44,123,34])| 8,5=>(1,0,p [95,19,122,3,126,41])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(4,0,p [3,7,119,76,126,143])| 5,7=>(1,0,p [119,19,122,25,126,41])| 5,8=>(6,64,p [34,22,95,52,107,52,110,64,115,22,119,52,122,248,123,694])| 6,6=>(4,0,p [3,7,119,76,126,143])| 6,7=>(1,0,p [119,19,122,25,126,41])| 7,6=>(4,0,p [3,7,119,76,123,143])| _,_=>(0,0,[])
 | 5,6=>Fu 6 (p [3,4,4,42,9,78,34,36,73,78,89,78,101,78,109,36,122,162])
 | 5,7=>Fu 4 (p [3,57,34,31,107,38])
 | 5,8=>Fu 1 (p [3,17,34,5,107,4])
 | _,_=>Fu 0 []
private def m_8_1_rows : List K7TRow := [
⟨2,0,0,2,6,0,F,57,0,1,0,1,2,0,0,0,0,0,0,0,0,4,1,3,11,5,1,4,20,5,1,4,15⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,2,0,0,0,0,4,1,3,11,0,0,0,0,5,1,4,20,5,1,4,15⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,3,0,0,0,0,4,1,3,12,4,1,3,13,5,1,4,20,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,2,3,1,2,7,0,0,0,0,0,0,0,0,6,1,5,24,5,1,4,15⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,2,3,1,2,9,0,0,0,0,4,1,3,13,6,1,5,24,0,0,0,0⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,3,3,1,2,9,4,1,3,12,0,0,0,0,6,1,5,24,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,12,3,1,2,8,4,1,3,13,5,1,4,15⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,12,0,0,0,0,3,1,2,5,5,1,4,16,5,1,4,15⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,12,3,1,2,5,0,0,0,0,5,1,4,16,5,1,4,15⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,16,3,1,2,8,3,1,2,8,5,1,4,16,0,0,0,0⟩,
⟨2,0,0,1,6,0,T,57,0,1,0,1,1,0,0,0,0,0,0,0,0,4,0,4,6,5,0,5,10,5,0,5,7⟩,
⟨2,0,0,1,10,0,T,53,0,1,0,1,1,0,0,0,0,4,0,4,6,0,0,0,0,5,0,5,10,5,0,5,7⟩,
⟨2,0,0,1,34,0,T,29,0,1,0,1,1,0,0,0,0,4,0,4,8,4,0,4,5,5,0,5,10,0,0,0,0⟩,
⟨2,0,0,1,12,0,T,51,0,1,0,1,1,3,0,3,3,0,0,0,0,0,0,0,0,6,0,6,15,5,0,5,5⟩,
⟨2,0,0,1,36,0,T,27,0,1,0,1,1,3,0,3,3,0,0,0,0,4,0,4,5,6,0,6,16,0,0,0,0⟩,
⟨2,0,0,1,40,0,T,23,0,1,0,1,1,3,0,3,3,4,0,4,5,0,0,0,0,6,0,6,16,0,0,0,0⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,5,4,0,4,9,4,0,4,10⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,5,0,0,0,0,4,0,4,9,4,0,4,10⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,6,4,0,4,11,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,2,0,0,0,0,0,0,0,0,5,0,5,15,4,0,4,7⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,3,0,0,0,0,3,0,3,5,5,0,5,16,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,3,3,0,3,5,0,0,0,0,5,0,5,16,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,4,2,0,2,5,3,0,3,5,4,0,4,10⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,3,0,0,0,0,2,0,2,4,4,0,4,8,4,0,4,10⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,3,2,0,2,4,0,0,0,0,4,0,4,8,4,0,4,10⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,5,2,0,2,6,2,0,2,5,4,0,4,8,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,5,5,0,5,15,4,0,4,5⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,5,0,0,0,0,5,0,5,15,4,0,4,5⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,5,3,0,3,5,5,0,5,14,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,12,3,1,2,7,5,1,4,15,5,1,4,14⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,4,2,0,2,4,4,0,4,7,4,0,4,9⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,6,3,0,3,5,0,0,0,0,5,0,5,13⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,5,0,0,0,0,3,0,3,6,0,0,0,0,5,0,5,13⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,4,3,0,3,6,0,0,0,0,0,0,0,0,5,0,5,14⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,7,3,0,3,8,3,0,3,10,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,7,3,1,2,8,3,1,2,9,0,0,0,0,6,1,5,24⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,4,2,0,2,4,2,0,2,4,0,0,0,0,5,0,5,13⟩
]
private def m_8_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,0,0,false=>0| 10,0,0,false=>1| 34,0,0,false=>2| 12,0,0,false=>3| 36,0,0,false=>4| 40,0,0,false=>5| 3,0,0,false=>6| 5,0,0,false=>7| 9,0,0,false=>8| 33,0,0,false=>9| 6,0,0,true=>10| 10,0,0,true=>11| 34,0,0,true=>12| 12,0,0,true=>13| 36,0,0,true=>14| 40,0,0,true=>15| 6,1,0,false=>16| 10,1,0,false=>17| 34,1,0,false=>18| 12,1,0,false=>19| 36,1,0,false=>20| 40,1,0,false=>21| 3,1,0,false=>22| 5,1,0,false=>23| 9,1,0,false=>24| 33,1,0,false=>25| 6,0,1,false=>26| 10,0,1,false=>27| 34,0,1,false=>28| 2,1,1,false=>29| 3,0,1,false=>30| 18,0,2,false=>31| 20,0,2,false=>32| 24,0,2,false=>33| 48,0,2,false=>34| 16,1,2,false=>35| 17,0,2,false=>36| _,_,_,_=>0
private def m_8_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>p [3,10,115,24,125,7]| _=>[]
private def m_8_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,4,5=>L711| 4,4,9=>L712| 5,4,6=>L713| _,_,_=>[]
private def m_8_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [7,1])
 | 0,2=>Fu 1 (p [7,1])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [3,1,13,1,37,3,75,2])
 | 1,3=>Fu 16 (p [7,15,30,8,61,56,65,56,69,67,77,24])
 | 1,4=>Fu 6 (p [3,4,7,17,30,3,61,12,65,18])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 12 (p [3,11,61,37,81,26])
 | 2,3=>Fb fun| 4,4=>(60,0,L719)| 4,5=>(1,0,L720)| 4,6=>(1260,0,L721)| 4,7=>(31,12,p [3,38,4,25,9,6,17,156,55,6,75,25,81,25,85,112,107,6,119,37,122,29])| 5,4=>(60,0,L719)| 5,5=>(1,0,L720)| 5,6=>(1260,0,L721)| 5,7=>(60,24,p [9,24,17,360,85,216,107,24,123,264])| 6,4=>(60,0,L719)| 6,5=>(1,0,L720)| 6,6=>(1260,0,L721)| 6,7=>(11,4,p [9,4,17,68,85,40,107,4,123,44])| 7,4=>(60,0,L719)| 7,5=>(1,0,L720)| 7,6=>(1260,0,p [3,560,85,5040,123,8400])| 8,4=>(60,0,L719)| 8,5=>(1,0,L720)| 9,4=>(60,0,L719)| _,_=>(0,0,[])
 | 2,4=>Fu 1 (p [3,3,85,3])
 | 2,5=>Fu 1 (p [3,4])
 | 2,6=>Fu 1 (p [3,4])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 (p [21,2,81,3,97,3,112,4])
 | 3,3=>Fu 60 (p [7,48,9,204,21,336,103,60,111,36])
 | 3,4=>Fu 2 (p [3,5,7,2,9,3,103,2])
 | 3,5=>Fu 2 (p [3,7,7,2])
 | 3,6=>Fu 2 (p [3,7,7,2])
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 60 (p [7,84,81,528])
 | 4,4=>Fb fun| 4,6=>(60,0,p [3,192,4,300,49,240,122,144,125,144,126,660])| 4,7=>(60,0,p [3,192,4,300,49,240,122,804,125,144,126,660])| 4,8=>(12,27,p [3,90,4,82,49,48,85,1,97,1,109,1,115,75,122,137])| 5,5=>(60,0,L736)| 5,6=>(1,0,L737)| 5,7=>(2,3,p [4,4,49,8,122,37,123,30,126,19])| 5,8=>(1260,3360,p [4,1960,49,5040,85,2380,97,2380,109,2380,122,140,123,33600])| 6,5=>(60,0,L736)| 6,6=>(1,0,L737)| 6,7=>(2,3,p [4,4,49,8,122,37,123,49])| 7,5=>(60,0,L736)| 7,6=>(1,0,p [49,4,122,12,123,16])| 8,5=>(60,0,L736)| _,_=>(0,0,[])
 | 4,5=>Fu 4 (p [7,8,49,39,69,19,85,7,97,7,109,7,113,7,122,41])
 | 4,6=>Fu 24 (p [3,56,7,63,49,192,69,27])
 | 4,7=>Fu 2 (p [3,7,7,6,49,9])
 | 4,8=>Fu 6 (p [3,29,7,18,49,3])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 2 (p [4,9,49,7,69,7,85,7,97,7,109,7,122,30])
 | 5,5=>Fb fun| 4,7=>(1,0,p [3,1,112,9,126,12])| 4,8=>(4,0,p [3,6,4,4,112,40,122,20,123,26,125,7,126,40])| 4,9=>(60,92,p [3,484,37,32,59,24,79,24,95,56,107,56,112,152,119,380,122,572])| 5,6=>(6,0,L750)| 5,7=>(1,0,p [3,1,112,9,126,12])| 5,8=>(1,0,p [4,1,112,10,122,8,123,14])| 6,6=>(6,0,L750)| 6,7=>(1,0,p [3,1,112,9,123,12])| 7,6=>(6,0,L750)| _,_=>(0,0,[])
 | 5,6=>Fu 1 (p [3,5,112,9])
 | 5,7=>Fu 1 (p [3,6,112,6])
 | 5,8=>Fu 1 (p [3,7,112,3])
 | _,_=>Fu 0 []
private def m_9_1_rows : List K7TRow := [
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,12,3,1,2,8,4,1,3,14,5,1,4,14⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,13,0,0,0,0,3,1,2,5,5,1,4,16,5,1,4,14⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,13,3,1,2,5,0,0,0,0,5,1,4,16,5,1,4,14⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,14,3,1,2,8,3,1,2,8,5,1,4,19,0,0,0,0⟩,
⟨2,0,0,1,3,0,T,60,0,0,0,0,0,0,0,0,0,3,0,3,6,3,0,3,5,4,0,4,6,5,0,5,7⟩,
⟨2,0,0,1,5,0,T,58,0,0,0,0,0,3,0,3,5,0,0,0,0,3,0,3,5,5,0,5,7,5,0,5,7⟩,
⟨2,0,0,1,9,0,T,54,0,0,0,0,0,3,0,3,5,3,0,3,5,0,0,0,0,5,0,5,7,5,0,5,7⟩,
⟨2,0,0,1,33,0,T,30,0,0,0,0,0,3,0,3,5,3,0,3,4,3,0,3,4,5,0,5,11,0,0,0,0⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,5,4,0,4,9,4,0,4,10⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,5,0,0,0,0,4,0,4,9,4,0,4,10⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,6,3,0,3,6,4,0,4,12,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,3,0,0,0,0,0,0,0,0,5,0,5,12,4,0,4,9⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,4,0,0,0,0,3,0,3,5,5,0,5,15,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,4,3,0,3,5,0,0,0,0,5,0,5,15,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,4,2,0,2,4,3,0,3,5,4,0,4,11⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,3,0,0,0,0,2,0,2,3,4,0,4,8,4,0,4,10⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,3,2,0,2,3,0,0,0,0,4,0,4,8,4,0,4,10⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,4,2,0,2,4,2,0,2,4,4,0,4,12,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,5,5,0,5,12,4,0,4,7⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,5,0,0,0,0,5,0,5,12,4,0,4,7⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,5,3,0,3,4,5,0,5,15,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,11,3,1,2,7,5,1,4,14,5,1,4,16⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,4,2,0,2,4,4,0,4,8,4,0,4,8⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,6,3,0,3,5,0,0,0,0,5,0,5,13⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,4,0,0,0,0,3,0,3,7,0,0,0,0,5,0,5,13⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,4,3,0,3,7,0,0,0,0,0,0,0,0,5,0,5,13⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,5,3,0,3,9,3,0,3,10,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,6,3,1,2,9,3,1,2,9,0,0,0,0,6,1,5,24⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,4,2,0,2,4,2,0,2,4,0,0,0,0,5,0,5,13⟩
]
private def m_9_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 3,0,0,false=>0| 5,0,0,false=>1| 9,0,0,false=>2| 33,0,0,false=>3| 3,0,0,true=>4| 5,0,0,true=>5| 9,0,0,true=>6| 33,0,0,true=>7| 6,1,0,false=>8| 10,1,0,false=>9| 34,1,0,false=>10| 12,1,0,false=>11| 36,1,0,false=>12| 40,1,0,false=>13| 3,1,0,false=>14| 5,1,0,false=>15| 9,1,0,false=>16| 33,1,0,false=>17| 6,0,1,false=>18| 10,0,1,false=>19| 34,0,1,false=>20| 2,1,1,false=>21| 3,0,1,false=>22| 18,0,2,false=>23| 20,0,2,false=>24| 24,0,2,false=>25| 48,0,2,false=>26| 16,1,2,false=>27| 17,0,2,false=>28| _,_,_,_=>0
private def m_9_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L1| 2=>L2| 3=>p [3,10,115,24,125,7]| _=>[]
private def m_9_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 4,4,5=>L711| 4,4,9=>L712| 5,4,6=>L713| _,_,_=>[]
private def m_9_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 11 (p [3,19,79,6,112,3])
 | 1,3=>Fu 1 (p [7,1,13,4,61,1,65,1,69,5])
 | 1,4=>Fu 6 (p [3,7,7,16,13,3,61,6,65,6])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 6 (p [3,5,61,15,65,9,81,9,107,5,112,1])
 | 2,3=>Fu 1 (p [17,4,81,4,85,1,89,2,93,1])
 | 2,4=>Fu 1260 (p [3,3605,7,420,81,525,85,2520])
 | 2,5=>Fu 1 (p [3,4])
 | 2,6=>Fu 1 (p [3,4])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 1 (p [21,2,81,3,97,3,112,4])
 | 3,3=>Fu 60 (p [3,138,9,24,81,66,87,36,108,60])
 | 3,4=>Fu 2 L763
 | 3,5=>Fu 2 L763
 | 3,6=>Fu 2 L763
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 60 (p [7,24,85,768])
 | 4,4=>Fb fun| 4,6=>(6,0,p [3,4,69,12,91,18,125,3,126,84])| 4,7=>(60,0,p [3,48,69,300,85,180,97,180,122,456,125,36,126,480])| 4,8=>(60,72,p [3,240,4,192,69,300,76,300,85,180,97,180,115,36,122,360])| 5,5=>(1260,0,L768)| 5,6=>(1,0,L769)| 5,7=>(1,1,p [69,3,85,3,97,3,122,11,123,10,126,7])| 5,8=>(11,14,p [4,2,69,65,76,30,85,43,97,43,109,10,123,140])| 6,5=>(1260,0,L768)| 6,6=>(1,0,L769)| 6,7=>(1,1,p [69,5,76,2,85,3,97,3,122,9,123,10,126,5])| 7,5=>(1260,0,L768)| 7,6=>(1,0,L769)| 8,5=>(1260,0,p [3,700,7,840,103,3780,126,15540])| _,_=>(0,0,[])
 | 4,5=>Fu 60 (p [3,75,4,51,49,147,69,336,85,216,97,216,109,36,113,96])
 | 4,6=>Fu 23 (p [3,98,7,22,69,8,111,69,115,28])
 | 4,7=>Fu 291 (p [1,250,3,1150,7,388,111,415,115,124])
 | 4,8=>Fu 1 (p [1,1,3,5,7,1])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 1 (p [69,2,76,2,85,2,97,2,109,10,122,6])
 | 5,5=>Fb fun| 4,7=>(6,0,L779)| 4,8=>(6,0,p [3,14,59,4,95,4,107,4,112,48,122,18,125,6,126,66])| 4,9=>(4,5,p [3,26,59,4,73,4,89,4,95,4,101,4,107,4,110,1,112,12,119,21,122,11])| 5,6=>(6,0,L782)| 5,7=>(6,0,L779)| 5,8=>(1,0,p [95,2,112,8,122,4,123,14])| 6,6=>(6,0,L782)| 6,7=>(6,0,L779)| 7,6=>(6,0,p [3,16,59,12,112,48,123,36])| _,_=>(0,0,[])
 | 5,6=>Fu 60 (p [3,297,95,63,112,480,119,6])
 | 5,7=>Fu 1 (p [3,6,112,6])
 | 5,8=>Fu 1 (p [3,7,112,3])
 | _,_=>Fu 0 []
private def m_10_1_rows : List K7TRow := [
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,3,4,0,4,14,4,0,4,7⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,3,0,0,0,0,4,0,4,14,4,0,4,7⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,3,3,0,3,3,4,0,4,18,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,1,0,0,0,0,0,0,0,0,5,0,5,21,4,0,4,2⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,1,0,0,0,0,3,0,3,3,5,0,5,20,0,0,0,0⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,1,3,0,3,3,0,0,0,0,5,0,5,20,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,3,2,0,2,3,3,0,3,2,4,0,4,16⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,2,0,0,0,0,2,0,2,3,4,0,4,12,4,0,4,7⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,2,2,0,2,3,0,0,0,0,4,0,4,12,4,0,4,7⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,2,2,0,2,3,2,0,2,3,4,0,4,16,0,0,0,0⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,3,5,0,5,19,4,0,4,2⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,3,0,3,3,0,0,0,0,5,0,5,19,4,0,4,2⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,3,0,3,3,3,0,3,3,5,0,5,18,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,4,3,1,2,3,5,1,4,22,5,1,4,19⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,3,2,0,2,3,4,0,4,11,4,0,4,7⟩,
⟨2,1,0,1,18,2,F,44,0,0,0,0,0,0,0,0,0,3,0,3,3,3,0,3,3,0,0,0,0,5,0,5,18⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,2,0,0,0,0,3,0,3,4,0,0,0,0,5,0,5,18⟩,
⟨2,1,0,1,24,2,F,38,0,0,0,0,0,2,0,2,2,3,0,3,4,0,0,0,0,0,0,0,0,5,0,5,18⟩,
⟨2,1,0,1,48,2,F,14,0,0,0,0,0,2,0,2,7,3,0,3,7,3,0,3,10,0,0,0,0,0,0,0,0⟩,
⟨2,1,1,2,16,2,F,46,0,0,0,0,0,2,0,2,9,3,1,2,7,3,1,2,8,0,0,0,0,6,1,5,24⟩,
⟨2,1,0,1,17,2,F,46,0,0,0,0,0,2,0,2,2,2,0,2,3,2,0,2,2,0,0,0,0,5,0,5,17⟩
]
private def m_10_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 6,1,0,false=>0| 10,1,0,false=>1| 34,1,0,false=>2| 12,1,0,false=>3| 36,1,0,false=>4| 40,1,0,false=>5| 3,1,0,false=>6| 5,1,0,false=>7| 9,1,0,false=>8| 33,1,0,false=>9| 6,0,1,false=>10| 10,0,1,false=>11| 34,0,1,false=>12| 2,1,1,false=>13| 3,0,1,false=>14| 18,0,2,false=>15| 20,0,2,false=>16| 24,0,2,false=>17| 48,0,2,false=>18| 16,1,2,false=>19| 17,0,2,false=>20| _,_,_,_=>0
private def m_10_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1260 (p [3,1750,87,3570,112,2520])
 | 1,3=>Fu 24 (p [3,63,112,27])
 | 1,4=>Fu 1 (p [3,3])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 24 (p [3,41,112,45])
 | 2,3=>Fu 2 (p [3,5])
 | 2,4=>Fu 2 (p [3,5])
 | 2,5=>Fu 2 (p [3,5])
 | 2,6=>Fu 2 (p [3,5])
 | 3,1=>Fu 1 []
 | 3,2=>Fu 6 (p [3,10,112,18])
 | 3,3=>Fu 2 (p [3,5,87,1,108,4])
 | 3,4=>Fu 2 L763
 | 3,5=>Fu 2 L763
 | 3,6=>Fu 2 L763
 | 4,1=>Fu 1 []
 | 4,2=>Fu 1 []
 | 4,3=>Fu 1 (p [1,1])
 | 4,4=>Fu 2 (p [3,3,59,4,85,13,107,13,119,5])
 | 4,5=>Fu 24 (p [3,35,49,269,79,160,85,77,97,77,109,5])
 | 4,6=>Fu 1 (p [3,4,49,7,79,3,115,3,116,2])
 | 4,7=>Fu 44 (p [1,41,3,178,49,220,79,93,115,132])
 | 4,8=>Fu 16 (p [1,37,3,53,49,71,115,39,119,9])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fu 4 (p [3,11,34,1,95,36,107,6])
 | 5,5=>Fu 24 (p [3,57,9,15,24,111,51,9,95,216,107,54,114,126])
 | 5,6=>Fu 1 (p [3,4,24,3,51,1,95,8,114,2])
 | 5,7=>Fu 4 (p [3,23,51,3,95,18,112,6])
 | 5,8=>Fu 120 (p [3,829,95,262,112,131])
 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma m_0_1_sig : checkK7SigTableStd123 m_0_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 0 p_sz p_ws) m_0_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_0_1_flow : checkFlowTableForced 6 m_0_1_rows.length 60 (fun i => (m_0_1_rows.getD i rD).nd) (fun i c => (m_0_1_rows.getD i rD).cAllow c) (fun i c => (m_0_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_0_1_rows.getD i rD).cAvf c) (fun i c => (m_0_1_rows.getD i rD).cPrev c) (fun i c => (m_0_1_rows.getD i rD).cSc c) (fun i c => (m_0_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_0_1_cap_ok : checkAllCapFast m_0_1_rows 123 12 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_0_1_hi m_0_1_ci m_0_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1_1_sig : checkK7SigTableStd123 m_1_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 1 p_sz p_ws) m_1_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1_1_flow : checkFlowTableForced 6 m_1_1_rows.length 120 (fun i => (m_1_1_rows.getD i rD).nd) (fun i c => (m_1_1_rows.getD i rD).cAllow c) (fun i c => (m_1_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1_1_rows.getD i rD).cAvf c) (fun i c => (m_1_1_rows.getD i rD).cPrev c) (fun i c => (m_1_1_rows.getD i rD).cSc c) (fun i c => (m_1_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1_1_cap_ok : checkAllCapFast m_1_1_rows 123 12 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_1_1_hi m_1_1_ci m_1_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_1_sig : checkK7SigTableStd123 m_2_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 2 p_sz p_ws) m_2_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_1_flow : checkFlowTableForced 6 m_2_1_rows.length 120 (fun i => (m_2_1_rows.getD i rD).nd) (fun i c => (m_2_1_rows.getD i rD).cAllow c) (fun i c => (m_2_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_2_1_rows.getD i rD).cAvf c) (fun i c => (m_2_1_rows.getD i rD).cPrev c) (fun i c => (m_2_1_rows.getD i rD).cSc c) (fun i c => (m_2_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_2_1_cap_ok : checkAllCapFast m_2_1_rows 123 12 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_2_1_hi m_2_1_ci m_2_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_1_sig : checkK7SigTableStd123 m_3_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 3 p_sz p_ws) m_3_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_1_flow : checkFlowTableForced 6 m_3_1_rows.length 120 (fun i => (m_3_1_rows.getD i rD).nd) (fun i c => (m_3_1_rows.getD i rD).cAllow c) (fun i c => (m_3_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_3_1_rows.getD i rD).cAvf c) (fun i c => (m_3_1_rows.getD i rD).cPrev c) (fun i c => (m_3_1_rows.getD i rD).cSc c) (fun i c => (m_3_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_3_1_cap_ok : checkAllCapFast m_3_1_rows 123 12 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_3_1_hi m_3_1_ci m_3_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_4_1_sig : checkK7SigTableStd123 m_4_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 4 p_sz p_ws) m_4_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_4_1_flow : checkFlowTableForced 6 m_4_1_rows.length 120 (fun i => (m_4_1_rows.getD i rD).nd) (fun i c => (m_4_1_rows.getD i rD).cAllow c) (fun i c => (m_4_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_4_1_rows.getD i rD).cAvf c) (fun i c => (m_4_1_rows.getD i rD).cPrev c) (fun i c => (m_4_1_rows.getD i rD).cSc c) (fun i c => (m_4_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_4_1_cap_ok : checkAllCapFast m_4_1_rows 123 12 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_4_1_hi m_4_1_ci m_4_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_6_1_sig : checkK7SigTableStd123 m_6_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 6 p_sz p_ws) m_6_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_6_1_flow : checkFlowTableForced 6 m_6_1_rows.length 60 (fun i => (m_6_1_rows.getD i rD).nd) (fun i c => (m_6_1_rows.getD i rD).cAllow c) (fun i c => (m_6_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_6_1_rows.getD i rD).cAvf c) (fun i c => (m_6_1_rows.getD i rD).cPrev c) (fun i c => (m_6_1_rows.getD i rD).cSc c) (fun i c => (m_6_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_6_1_cap_ok : checkAllCapFast m_6_1_rows 123 12 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_6_1_hi m_6_1_ci m_6_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_7_1_sig : checkK7SigTableStd123 m_7_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 7 p_sz p_ws) m_7_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_7_1_flow : checkFlowTableForced 6 m_7_1_rows.length 60 (fun i => (m_7_1_rows.getD i rD).nd) (fun i c => (m_7_1_rows.getD i rD).cAllow c) (fun i c => (m_7_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_7_1_rows.getD i rD).cAvf c) (fun i c => (m_7_1_rows.getD i rD).cPrev c) (fun i c => (m_7_1_rows.getD i rD).cSc c) (fun i c => (m_7_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_7_1_cap_ok : checkAllCapFast m_7_1_rows 123 12 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_7_1_hi m_7_1_ci m_7_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_8_1_sig : checkK7SigTableStd123 m_8_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 8 p_sz p_ws) m_8_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_8_1_flow : checkFlowTableForced 6 m_8_1_rows.length 24 (fun i => (m_8_1_rows.getD i rD).nd) (fun i c => (m_8_1_rows.getD i rD).cAllow c) (fun i c => (m_8_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_8_1_rows.getD i rD).cAvf c) (fun i c => (m_8_1_rows.getD i rD).cPrev c) (fun i c => (m_8_1_rows.getD i rD).cSc c) (fun i c => (m_8_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_8_1_cap_ok : checkAllCapFast m_8_1_rows 123 12 2 24 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_8_1_hi m_8_1_ci m_8_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_9_1_sig : checkK7SigTableStd123 m_9_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 9 p_sz p_ws) m_9_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_9_1_flow : checkFlowTableForced 6 m_9_1_rows.length 24 (fun i => (m_9_1_rows.getD i rD).nd) (fun i c => (m_9_1_rows.getD i rD).cAllow c) (fun i c => (m_9_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_9_1_rows.getD i rD).cAvf c) (fun i c => (m_9_1_rows.getD i rD).cPrev c) (fun i c => (m_9_1_rows.getD i rD).cSc c) (fun i c => (m_9_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_9_1_cap_ok : checkAllCapFast m_9_1_rows 123 12 2 24 p_ws (s123AN p_sz p_ws false true) (s123BN 12 3 1 4 1 p_sz p_ws false true) m_9_1_hi m_9_1_ci m_9_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_10_1_sig : checkK7SigTableStd123 m_10_1_rows 1 4 p_sz p_ws (k7ValidSigStd 1 4 10 p_sz p_ws) m_10_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_10_1_flow : checkFlowTableForced 6 m_10_1_rows.length 24 (fun i => (m_10_1_rows.getD i rD).nd) (fun i c => (m_10_1_rows.getD i rD).cAllow c) (fun i c => (m_10_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_10_1_rows.getD i rD).cAvf c) (fun i c => (m_10_1_rows.getD i rD).cPrev c) (fun i c => (m_10_1_rows.getD i rD).cSc c) (fun i c => (m_10_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_10_1_cap_ok : checkAllCapFast m_10_1_rows 123 12 2 24 p_ws (s123AN p_sz p_ws false false) (s123BN 12 3 1 4 1 p_sz p_ws false false) (fun _ => []) (fun _ _ _ => []) m_10_1_cap = true := by rfl
end K7Leaf

set_option maxHeartbeats 1200000 in
open Finset K7Eng K7Leaf in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq' hsz hcb1 hcb2 hI
  have hcS_eq : ∀ c : Fin 7, cS c3 c = (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id := fun c => by
    ext v; simp only [cS, mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    exact ⟨fun ⟨A, hA, hv⟩ => ⟨A.1, ⟨A.2, A.2, hA⟩, hv⟩, fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨⟨b, hb⟩, hc, hv⟩⟩
  have hwsq : ∀ (c₁ c₂ : Fin 7), c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
      (cS c3 c₁).card ≤ (cS c3 c₂).card + A.1.card - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty :=
    fun c₁ c₂ hne A hA hle => hwsq' c₁ c₂ hne A hA (by rw [← hcS_eq c₁, ← hcS_eq c₂]; exact hle)
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hszs7 : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = p_sz c.1 := fun c => by rw [hsz c]; fin_cases c <;> rfl
  have hL3c : L3.card = 12 := by
    have hc7_bij : Function.Bijective c7 := (Fintype.bijective_iff_injective_and_card c7).mpr ⟨hc7_inj, rfl⟩
    have hpart : (univ : Finset ↑L3).card = ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c).card := by
      rw [← card_biUnion]; congr 1; ext X; simp
      intro a _ b _ hab; exact disjoint_left.mpr fun X h1' h2' => hab ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
    have hsum : ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = L3.card := by
      have hbij := Fintype.sum_bijective c7 hc7_bij (fun y => (univ.filter fun B : ↑L3 => c3 B = c7 y).card) (fun y => (univ.filter fun B : ↑L3 => c3 B = y).card) (fun _ => rfl)
      rw [hbij, ← hpart, card_univ, Fintype.card_coe]
    rw [← hsum, Fin.sum_univ_seven]; simp only [hszs7]; rfl
  have hcb1' : c3 ⟨b₁, hb₁3⟩ = c7 ⟨1, by decide⟩ := hcb1 hb₁3
  have hcb2' : c3 ⟨b₂, hb₂3⟩ = c7 ⟨4, by decide⟩ := hcb2 hb₂3
  have hws7 : ∀ c : Fin 7, (cS c3 (c7 c)).card = p_ws c.1 := fun c => by
    rw [colorSupp_card_eq_sum_k7 c3 hc3 (c7 c)]
    have hpt : ∀ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), B.1.card = 3 + (if B = ⟨b₁, hb₁3⟩ then 1 else 0) + (if B = ⟨b₂, hb₂3⟩ then 1 else 0) := fun B _ => by
      by_cases e1 : B = ⟨b₁, hb₁3⟩
      · subst e1; rw [if_pos rfl, if_neg (fun h => hne12 (congrArg Subtype.val h)), hb₁4]
      · by_cases e2 : B = ⟨b₂, hb₂3⟩
        · subst e2; rw [if_neg e1, if_pos rfl, hb₂4]
        · have hBL := mem_filter.mp B.2; have := hrest3 B.1 hBL.1 (fun h => e1 (Subtype.ext h)) (fun h => e2 (Subtype.ext h)); rw [if_neg e1, if_neg e2]; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, hszs7 c]
    have ha : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), (if B = ⟨b₁, hb₁3⟩ then 1 else 0) = if c = ⟨1, by decide⟩ then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hc : c = ⟨1, by decide⟩
      · subst hc; simp [hcb1']
      · rw [if_neg hc, if_neg]; intro hm; exact hc (hc7_inj ((mem_filter.mp hm).2.symm.trans hcb1'))
    have hb : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), (if B = ⟨b₂, hb₂3⟩ then 1 else 0) = if c = ⟨4, by decide⟩ then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hc : c = ⟨4, by decide⟩
      · subst hc; simp [hcb2']
      · rw [if_neg hc, if_neg]; intro hm; exact hc (hc7_inj ((mem_filter.mp hm).2.symm.trans hcb2'))
    rw [ha, hb]; fin_cases c <;> rfl
  refine k7_max3_std_cascade L rfl hsize hlin hcov hW12 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 1 4 p_sz p_ws hszs7 hws7 rfl rfl (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' ?_
  intro m hm vstar Vact hVact_disj hnd_out hout_T6sl hVact_iff hd2_v hd3_v hvalid hstar_card
  dsimp only [B13] at hVact_iff hd2_v hd3_v
  interval_cases m
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_0_1_rows 60 (k7ValidSigStd 1 4 0 p_sz p_ws) m_0_1_ty m_0_1_hi m_0_1_ci m_0_1_cap hvalid (fun _ => hstar_card rfl) m_0_1_sig m_0_1_flow m_0_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_1_1_rows 120 (k7ValidSigStd 1 4 1 p_sz p_ws) m_1_1_ty m_1_1_hi m_1_1_ci m_1_1_cap hvalid (fun _ => hstar_card rfl) m_1_1_sig m_1_1_flow m_1_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_2_1_rows 120 (k7ValidSigStd 1 4 2 p_sz p_ws) m_2_1_ty m_2_1_hi m_2_1_ci m_2_1_cap hvalid (fun _ => hstar_card rfl) m_2_1_sig m_2_1_flow m_2_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_3_1_rows 120 (k7ValidSigStd 1 4 3 p_sz p_ws) m_3_1_ty m_3_1_hi m_3_1_ci m_3_1_cap hvalid (fun _ => hstar_card rfl) m_3_1_sig m_3_1_flow m_3_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_4_1_rows 120 (k7ValidSigStd 1 4 4 p_sz p_ws) m_4_1_ty m_4_1_hi m_4_1_ci m_4_1_cap hvalid (fun _ => hstar_card rfl) m_4_1_sig m_4_1_flow m_4_1_cap_ok
  · obtain ⟨v, hv⟩ := card_pos.mp (by rw [hstar_card rfl]; omega)
    have hvV := (mem_filter.mp hv).1; have hvs := (mem_filter.mp hv).2
    have hbad := hvalid v hvV; rw [hvs] at hbad
    exact no_star_kill (k7ValidSigStd 1 4 5 p_sz p_ws) (by rfl) (mask6Of_lt _) (by split_ifs <;> omega) (by split_ifs <;> omega) hbad
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_6_1_rows 60 (k7ValidSigStd 1 4 6 p_sz p_ws) m_6_1_ty m_6_1_hi m_6_1_ci m_6_1_cap hvalid (fun _ => hstar_card rfl) m_6_1_sig m_6_1_flow m_6_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_7_1_rows 60 (k7ValidSigStd 1 4 7 p_sz p_ws) m_7_1_ty m_7_1_hi m_7_1_ci m_7_1_cap hvalid (fun _ => hstar_card rfl) m_7_1_sig m_7_1_flow m_7_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_8_1_rows 24 (k7ValidSigStd 1 4 8 p_sz p_ws) m_8_1_ty m_8_1_hi m_8_1_ci m_8_1_cap hvalid (fun _ => hstar_card rfl) m_8_1_sig m_8_1_flow m_8_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false true (fun h => absurd h (by decide)) m_9_1_rows 24 (k7ValidSigStd 1 4 9 p_sz p_ws) m_9_1_ty m_9_1_hi m_9_1_ci m_9_1_cap hvalid (fun _ => hstar_card rfl) m_9_1_sig m_9_1_flow m_9_1_cap_ok
  · exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 12 3 1 4 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI vstar Vact hVact_disj hnd_out false false (fun h => absurd h (by decide)) m_10_1_rows 24 (k7ValidSigStd 1 4 10 p_sz p_ws) m_10_1_ty (fun _ => []) (fun _ _ _ => []) m_10_1_cap hvalid (fun h => absurd h (by decide)) m_10_1_sig m_10_1_flow m_10_1_cap_ok

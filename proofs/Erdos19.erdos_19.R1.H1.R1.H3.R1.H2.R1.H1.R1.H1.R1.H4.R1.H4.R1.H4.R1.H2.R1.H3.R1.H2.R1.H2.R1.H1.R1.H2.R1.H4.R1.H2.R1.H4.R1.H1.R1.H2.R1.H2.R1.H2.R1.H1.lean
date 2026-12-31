import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def p_sz : ℕ → ℕ | 0=>3 | 1=>2 | 2=>2 | 3=>2 | 4=>2 | 5=>1 | 6=>1 | _=>0
private def p_ws : ℕ → ℕ | 0=>9 | 1=>7 | 2=>7 | 3=>6 | 4=>6 | 5=>3 | 6=>3 | _=>0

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

private def L0:P:=p [3,6,5,14,125,4]
private def L1:P:=p [3,3,5,7,125,2]
private def L2:P:=p [3,4,5,10,125,3]
private def L3:P:=p [3,65,5,162,122,323,125,48]
private def L5:P:=p [37,1,61,1,65,1,69,1,73,1,122,2,127,3]
private def L6:P:=p [41,1,61,1,81,1,85,1,89,1,122,2,127,3]
private def L12:P:=p [34,7,41,3,122,17,126,38]
private def L27:P:=p [41,24,61,9,122,51,126,18]
private def L31:P:=p [41,24,61,9,122,33,126,18]
private def L96:P:=p [9,18,118,4,122,16,126,29]
private def L104:P:=p [122,60,126,60]
private def L112:P:=p [3,6,5,15,122,15,125,4]
private def L125:P:=p [122,1,123,1,127,1]
private def L128:P:=p [30,27,55,25,122,68,126,68]
private def L150:P:=p [30,2,34,1,122,120,126,118]
private def L157:P:=p [30,128,34,31,41,66,61,54,122,430,126,58]
private def L184:P:=p [61,24,91,31,122,89,126,65]
private def L185:P:=p [30,32,34,2,61,22,103,1,118,2,122,152,126,63]
private def L211:P:=p [122,9,126,83]
private def L243:P:=p [9,2,65,1,69,1,97,1,119,2,122,4,123,1,125,1,126,2]
private def L245:P:=p [9,2,61,1,69,1,85,1,119,2,122,4,123,1,125,1,126,2]
private def L246:P:=p [9,43,61,17,65,26,81,17,89,9,119,34,122,77,125,17,126,43]
private def L247:P:=p [9,2,61,1,65,1,81,1,119,2,122,4,123,1,125,1,126,2]
private def L248:P:=p [55,1,75,1,91,1,103,1,111,1,124,4,126,4]
private def L249:P:=p [119,2,122,2,123,6,125,1,127,2]
private def L257:P:=p [7,1560,121,420,126,23580]
private def L265:P:=p [37,23,122,97,126,97]
private def L278:P:=p [41,46,61,3,122,51,126,36]
private def L381:P:=p [122,120,126,120]
private def L395:P:=p [9,43,61,26,69,17,85,17,109,9,119,34,122,77,125,17,126,43]
private def L401:P:=p [3,33,126,1044]
private def L403:P:=p [122,27,126,49]
private def L413:P:=p [7,1380,121,11760,126,20940]
private def L444:P:=p [34,13,41,39,61,32,122,91,126,23]
private def L447:P:=p [34,13,61,32,122,68,126,62]
private def L471:P:=p [34,4,61,28,122,26,126,58]
private def L522:P:=p [3,54,7,122,121,214,126,2553]
private def L544:P:=p [9,43,61,17,65,17,73,9,81,26,119,34,122,77,125,17,126,43]
private def L550:P:=p [30,2,34,8,41,4,55,1,61,2,122,4,126,36]
private def L568:P:=p [7,18,30,54,34,942,41,36,55,66,59,18,61,1146,126,384]
private def L569:P:=p [34,16,37,4,61,16,91,2,122,4,126,7]
private def L574:P:=p [7,18,34,942,55,66,61,1146,75,54,95,18,126,420]
private def L653:P:=p [7,18,126,159]
private def L661:P:=p [3,48,7,36,116,720,126,1548]
private def L708:P:=p [34,20,122,20,126,40]
private def L715:P:=p [95,20,122,40,126,40]
private def L733:P:=p [34,20,122,80,126,40]
private def L739:P:=p [107,20,122,40,126,40]
private def L742:P:=p [34,12,97,2,103,6,107,8,122,72,126,38]
private def L762:P:=p [3,11,34,114,126,76]
private def L835:P:=p [122,39,126,93]
private def L857:P:=p [3,220,7,1540,34,4840,126,18860]
private def L869:P:=p [7,17,49,59,57,21,118,52,126,173]
private def vsig_1A (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl; let d4 := if b4 = 0 then 0 else 1; let d2 := 12 - 2 * d3 - d4
  k7BaseSigOk 1 2 p_sz p_ws m6 sl b4 && (if isS then (d2 == 10 && sl == 0 && m6 == 32) else (Nat.ble d2 10 && !(d2 == 10 && sl == 0 && m6 == 32)))
private def vsig_1B0 (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl; let d4 := if b4 = 0 then 0 else 1; let d2 := 12 - 2 * d3 - d4
  k7BaseSigOk 1 2 p_sz p_ws m6 sl b4 && (if isS then (d2 == 10 && sl == 0 && (m6 == 8 || m6 == 16)) else (Nat.ble d2 10 && !(d2 == 10 && sl == 1) && !(d2 == 10 && sl == 0 && m6 == 32)))
private def vsig_1B1 (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl; let d4 := if b4 = 0 then 0 else 1; let d2 := 12 - 2 * d3 - d4
  k7BaseSigOk 1 2 p_sz p_ws m6 sl b4 && (if isS then (d2 == 10 && sl == 0 && (m6 == 8 || m6 == 16)) else (Nat.ble d2 10 && !(d2 == 10 && sl == 0 && m6 == 32) && !(sl == 1 && d3 == 2)))
private def vsig_1C (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl; let d4 := if b4 = 0 then 0 else 1; let d2 := 12 - 2 * d3 - d4
  k7BaseSigOk 1 2 p_sz p_ws m6 sl b4 && (if isS then (d2 == 10 && sl == 0 && (m6 == 2 || m6 == 4)) else (Nat.ble d2 10 && !(d2 == 10 && sl == 0 && (m6 == 8 || m6 == 16 || m6 == 32))))
private def vsig_2 (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl; let d4 := if b4 = 0 then 0 else 1; let d2 := 12 - 2 * d3 - d4
  k7BaseSigOk 1 2 p_sz p_ws m6 sl b4 && (if isS then (d2 == 10 && sl == 1) else (Nat.ble d2 10 && !(d2 == 10 && sl == 1) && !(d2 == 10 && sl == 0 && !Nat.testBit m6 0)))
private def m_0_1_rows : List K7TRow := [
⟨0,0,0,5,0,0,T,63,0,3,0,3,60,5,1,4,60,5,2,3,59,6,3,3,60,6,4,2,1,9,4,5,60⟩,
⟨1,0,0,4,2,0,F,61,0,2,0,2,41,0,0,0,0,4,1,3,51,5,2,3,45,5,3,2,43,7,3,4,60⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,38,4,1,3,60,0,0,0,0,5,2,3,45,5,3,2,37,7,3,4,60⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,22,4,1,3,60,4,2,2,51,0,0,0,0,5,3,2,47,7,3,4,60⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,25,4,1,3,60,4,2,2,51,5,3,2,45,0,0,0,0,7,3,4,60⟩,
⟨1,0,0,4,32,0,F,31,0,2,0,2,38,4,1,3,60,4,2,2,51,5,3,2,45,5,3,2,47,0,0,0,0⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,60,4,1,3,46,4,2,2,45,4,3,1,29,7,3,4,60⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,7,0,0,0,0,0,0,0,0,4,1,3,20,4,1,3,38,5,1,4,55⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,7,0,0,0,0,3,1,2,20,0,0,0,0,4,1,3,38,5,1,4,55⟩,
⟨2,0,0,2,18,0,F,45,0,1,0,1,7,0,0,0,0,3,1,2,32,4,1,3,26,0,0,0,0,5,1,4,55⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,7,0,0,0,0,3,1,2,32,4,1,3,30,4,1,3,51,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,5,3,1,2,15,0,0,0,0,0,0,0,0,4,1,3,45,5,1,4,55⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,7,3,1,2,36,0,0,0,0,4,1,3,22,0,0,0,0,5,1,4,55⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,7,3,1,2,30,0,0,0,0,4,1,3,32,4,1,3,51,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,7,3,1,2,26,3,1,2,32,0,0,0,0,0,0,0,0,5,1,4,55⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,7,3,1,2,37,3,1,2,25,0,0,0,0,4,1,3,51,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,15,3,1,2,39,3,1,2,32,4,1,3,34,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,18,3,1,2,20,3,1,2,28,5,1,4,55⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,26,0,0,0,0,3,1,2,20,3,1,2,20,5,1,4,55⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,26,3,1,2,20,0,0,0,0,3,1,2,20,5,1,4,55⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,26,3,1,2,20,3,1,2,20,0,0,0,0,5,1,4,55⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,46,3,1,2,27,3,1,2,20,3,1,2,28,0,0,0,0⟩,
⟨1,0,1,5,0,0,F,63,0,2,0,2,55,4,1,3,60,4,2,2,51,5,3,2,45,5,4,1,29,8,4,4,60⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,16,0,0,0,0,3,1,2,32,4,2,2,35,4,2,2,37,6,2,4,60⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,8,3,1,2,47,0,0,0,0,4,2,2,34,4,2,2,31,6,2,4,60⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,7,3,1,2,48,3,2,1,29,0,0,0,0,4,2,2,36,6,2,4,60⟩,
⟨2,0,1,3,16,0,F,47,0,1,0,1,7,3,1,2,49,3,2,1,29,4,2,2,35,0,0,0,0,6,2,4,60⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,16,3,1,2,59,3,2,1,29,4,2,2,35,4,2,2,41,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,59,3,1,2,27,3,2,1,14,3,2,1,20,6,2,4,60⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,16,4,0,4,37⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,8,0,0,0,0,3,0,3,18,4,0,4,34⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,9,3,0,3,14,0,0,0,0,4,0,4,37⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,13,3,0,3,23,3,0,3,24,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,5,0,0,0,0,0,0,0,0,3,0,3,18,4,0,4,37⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,11,0,0,0,0,3,0,3,12,0,0,0,0,4,0,4,37⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,22,0,0,0,0,3,0,3,20,3,0,3,18,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,14,2,0,2,9,0,0,0,0,0,0,0,0,4,0,4,37⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,23,2,0,2,13,0,0,0,0,3,0,3,24,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,23,2,0,2,13,3,0,3,24,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,9,2,0,2,7,2,0,2,7,4,0,4,37⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,12,0,0,0,0,2,0,2,4,2,0,2,7,4,0,4,37⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,11,2,0,2,8,0,0,0,0,2,0,2,4,4,0,4,37⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,11,2,0,2,9,2,0,2,4,0,0,0,0,4,0,4,37⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,22,2,0,2,9,2,0,2,12,2,0,2,17,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,7,0,0,0,0,3,1,2,42,4,2,2,31,4,2,2,40,6,2,4,60⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,12,4,0,4,37⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,9,0,0,0,0,3,0,3,14,4,0,4,37⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,9,3,0,3,14,0,0,0,0,4,0,4,37⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,22,3,0,3,20,3,0,3,18,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,13,3,1,2,22,3,1,2,30,5,1,4,55⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,12,2,0,2,4,2,0,2,7,4,0,4,37⟩,
⟨1,1,0,3,4,2,F,59,0,1,0,1,7,3,1,2,41,0,0,0,0,4,2,2,38,4,2,2,34,6,2,4,60⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,16,4,0,4,37⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,5,0,0,0,0,0,0,0,0,3,0,3,18,4,0,4,37⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,11,0,0,0,0,3,0,3,12,0,0,0,0,4,0,4,37⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,22,0,0,0,0,3,0,3,20,3,0,3,18,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,17,0,0,0,0,3,1,2,20,3,1,2,28,5,1,4,55⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,7,0,0,0,0,2,0,2,4,2,0,2,13,4,0,4,37⟩
]
private def m_0_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 0,0,0,true=>0| 2,0,0,false=>1| 4,0,0,false=>2| 8,0,0,false=>3| 16,0,0,false=>4| 32,0,0,false=>5| 1,0,0,false=>6| 6,0,0,false=>7| 10,0,0,false=>8| 18,0,0,false=>9| 34,0,0,false=>10| 12,0,0,false=>11| 20,0,0,false=>12| 36,0,0,false=>13| 24,0,0,false=>14| 40,0,0,false=>15| 48,0,0,false=>16| 3,0,0,false=>17| 5,0,0,false=>18| 9,0,0,false=>19| 17,0,0,false=>20| 33,0,0,false=>21| 0,1,0,false=>22| 2,1,0,false=>23| 4,1,0,false=>24| 8,1,0,false=>25| 16,1,0,false=>26| 32,1,0,false=>27| 1,1,0,false=>28| 6,1,0,false=>29| 10,1,0,false=>30| 18,1,0,false=>31| 34,1,0,false=>32| 12,1,0,false=>33| 20,1,0,false=>34| 36,1,0,false=>35| 24,1,0,false=>36| 40,1,0,false=>37| 48,1,0,false=>38| 3,1,0,false=>39| 5,1,0,false=>40| 9,1,0,false=>41| 17,1,0,false=>42| 33,1,0,false=>43| 2,0,1,false=>44| 6,0,1,false=>45| 10,0,1,false=>46| 18,0,1,false=>47| 34,0,1,false=>48| 2,1,1,false=>49| 3,0,1,false=>50| 4,0,2,false=>51| 6,0,2,false=>52| 12,0,2,false=>53| 20,0,2,false=>54| 36,0,2,false=>55| 4,1,2,false=>56| 5,0,2,false=>57| _,_,_,_=>0
private def m_0_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L3| 5=>p [5,2,122,4,123,4,125,1]| _=>[]
private def m_0_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,6,6=>L5| 1,7,6=>L5| 2,6,6=>L6| 2,7,6=>L6| _,_,_=>[]
private def m_0_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 60 (p [7,36,9,420,41,372,115,60])
 | 0,2=>Fb fun| 6,3=>(360,1011,p [3,2870,7,406,79,2040,81,540,85,540,95,960,97,1500,119,2040,122,3994,126,3120])| 6,4=>(186,528,p [3,1474,7,392,9,858,41,15,79,873,81,15,95,843,97,858,115,15,119,873,122,1859])| 7,3=>(1,0,p [34,7,122,17,126,41])| 7,4=>(163,703,p [7,388,34,721,41,210,79,210,107,210,115,210,119,210,123,7030])| 8,3=>(1,0,L12)| 8,4=>(11,38,p [7,38,34,77,41,33,122,263,123,380])| 9,3=>(1,0,L12)| 9,4=>(1260,5320,p [34,8820,41,3780,122,37380,123,63840])| 10,3=>(1,0,p [34,7,122,17,126,41])| _,_=>(0,0,[])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 2 (p [37,68,59,6,65,9,69,5,79,8,91,1,95,7,115,2,116,12,122,80])
 | 1,3=>Fb fun| 6,4=>(60,6,p [3,20,7,16,122,3544,126,3480])| 6,5=>(120,306,p [3,1020,7,417,37,306,61,981,65,981,69,219,79,303,95,459,107,339,115,459,122,10074,126,1170])| 7,4=>(60,12,p [7,12,122,3492,123,120,126,3480])| 7,5=>(420,1110,p [7,1440,37,1110,61,4200,65,4200,69,4200,79,1260,122,33480,123,11100,126,3270])| 8,4=>(1,0,p [37,1,122,59,126,59])| 8,5=>(12,37,p [7,20,37,37,61,132,65,132,69,120,79,12,95,12,122,1020,123,499])| 9,4=>(1,0,p [37,1,122,59,126,59])| _,_=>(0,0,[])
 | 1,4=>Fb fun| 6,5=>(60,153,p [3,510,7,158,61,440,65,440,69,160,95,280,107,220,115,280,122,1642,126,940])| 7,5=>(420,1110,p [7,1440,61,4620,65,4620,69,4200,79,420,95,420,122,10500,123,11100,126,3960])| 8,5=>(1,3,p [37,5,61,16,65,16,69,12,73,3,122,28,123,36])| _,_=>(0,0,[])
 | 2,1=>Fu 1 (p [34,29])
 | 2,2=>Fb fun| 6,3=>(38,27,p [3,90,7,72,122,1542,126,1398])| 6,4=>(1,0,L27)| 6,5=>(2,9,p [3,6,7,2,41,13,61,1,122,88,123,92])| 7,3=>(1,0,p [122,33,126,51])| 7,4=>(1,0,L27)| 7,5=>(2,9,p [41,21,61,9,122,66,123,108])| 8,3=>(1,0,L31)| 8,4=>(1,0,L27)| 8,5=>(2,9,p [41,21,61,9,122,84,123,108])| 9,3=>(1,0,L31)| 9,4=>(1,0,L27)| 10,3=>(1,0,p [37,9,122,33,126,42])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 6,4=>(134,285,p [3,1180,7,159,41,670,92,742,122,1407,126,1948])| 6,5=>(6,19,p [3,34,7,4,41,30,122,66,123,152,126,48])| 7,4=>(60,134,p [7,68,41,300,123,1472,126,1552])| 7,5=>(86,367,p [3,156,7,10,41,430,123,4072,126,688])| 8,4=>(60,162,p [7,54,41,300,122,222,123,1836,126,1356])| 8,5=>(6,28,p [41,32,81,2,85,2,123,384])| 9,4=>(2,9,p [41,10,122,20,123,108,126,20])| _,_=>(0,0,[])
 | 2,4=>Fu 32 (p [3,31,7,72,41,372,61,212,81,212,85,212,89,212,93,212])
 | 3,1=>Fu 24 (p [7,59,34,159])
 | 3,2=>Fb fun| 6,3=>(38,21,p [3,70,7,56,122,794,126,1290])| 6,4=>(41,111,p [3,306,9,210,59,65,61,170,69,105,85,105,115,65,119,275,122,1504,126,685])| 6,5=>(103,337,p [3,1081,9,127,37,91,59,396,61,265,69,218,79,40,95,349,115,396,119,614,122,5282,126,1176])| 6,6=>(2,10,p [3,9,9,10,59,1,61,4,65,7,95,7,115,11,119,11,122,23,123,69,126,4])| 6,7=>(420,1840,p [3,1680,7,140,9,1840,61,270,65,1570,81,270,95,1300,115,1840,119,1840,123,13190])| 7,3=>(1,0,p [122,15,126,45])| 7,4=>(420,990,p [7,240,122,17040,123,11400,126,10500])| 7,5=>(60,186,p [59,72,61,48,95,24,115,48,119,48,122,3444,123,2064,126,1332])| 7,6=>(12,70,p [9,45,45,25,61,14,65,31,95,31,107,14,115,45,119,45,122,146,123,705])| 8,3=>(1,0,p [61,7,122,15,126,38])| 8,4=>(1,1,p [61,5,122,49,123,12,126,32])| 8,5=>(24,99,p [9,30,107,126,122,1506,123,1476])| 9,3=>(1,0,p [61,7,122,15,126,38])| 9,4=>(2,5,p [122,110,123,110])| 10,3=>(1,0,p [122,15,126,45])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 6,4=>(184,253,p [3,1016,7,262,9,470,61,194,69,10,85,10,95,266,126,3966])| 6,5=>(442,893,p [3,2077,7,548,9,3199,61,1825,69,1374,85,490,95,884,115,893,122,2766,126,9273])| 6,6=>(24,99,p [3,60,7,30,9,150,65,96,69,27,95,147,115,72,123,762,126,231])| 6,7=>(358,1166,p [3,2643,7,748,9,1657,45,1294,65,1432,81,133,95,1657,107,225,115,1074,116,1427,123,4479])| 7,4=>(172,284,p [3,511,7,159,9,774,61,387,69,387,85,387,119,86,123,821,126,4214])| 7,5=>(50,159,p [7,14,9,100,61,38,81,38,95,12,115,38,119,38,123,1754,126,1000])| 7,6=>(420,1980,p [3,120,9,1440,59,2400,81,420,123,25920])| 8,4=>(22,45,p [3,24,7,16,121,110,123,460,126,550])| 8,5=>(6,32,p [37,6,45,32,55,24,59,10,81,12,107,26,122,76,123,384,126,2])| 9,4=>(2,5,p [121,10,123,60,126,50])| _,_=>(0,0,[])
 | 3,4=>Fb fun| 6,5=>(107,63,p [3,796,7,236,9,214,37,107,126,939])| 6,6=>(129,104,p [3,1056,7,180,9,283,65,129,81,258,107,208,126,890])| 6,7=>(454,379,p [3,4160,7,605,45,1416,65,962,81,1416,97,508,107,1287,116,75])| 7,5=>(83,63,p [3,568,7,176,9,166,37,83,126,1011])| 7,6=>(67,74,p [3,433,7,82,9,194,65,120,81,187,97,120,107,67,126,824])| 8,5=>(55,63,p [3,302,7,106,9,165,65,55,126,1040])| _,_=>(0,0,[])
 | 3,5=>Fu 1 (p [3,10,7,2])
 | 3,6=>Fu 1 (p [3,10,7,2])
 | 4,1=>Fu 1 (p [61,29,122,27])
 | 4,2=>Fb fun| 6,3=>(186,183,p [7,48,9,1830,61,1106,81,362,89,362,107,270,126,5984])| 6,4=>(66,63,p [7,18,9,720,61,416,81,152,85,92,89,152,122,2114,126,1902])| 6,5=>(420,780,p [3,1800,9,2460,61,1740,79,300,81,360,85,1800,89,360,107,2100,122,24600,123,900,126,8400])| 6,6=>(16,89,p [9,49,37,23,41,27,49,27,79,60,85,92,95,12,107,99,119,19,122,160,123,878,126,12])| 6,7=>(246,1150,p [3,284,7,100,9,542,41,638,49,638,61,1,69,171,79,1008,85,1009,95,170,107,1180,119,196,123,10477])| 7,3=>(60,24,p [7,24,9,240,61,240,122,804,126,2340])| 7,4=>(420,510,p [7,60,9,1680,41,2520,61,1680,122,16860,123,4320,126,11340])| 7,5=>(11,27,p [37,44,41,89,49,16,81,21,107,21,122,635,123,282,126,194])| 7,6=>(6,28,p [9,16,37,14,41,2,49,26,79,12,85,48,95,2,107,32,115,2,119,2,122,172,123,288])| 8,3=>(6,1,p [37,12,41,48,61,12,122,104,126,214])| 8,4=>(60,48,p [7,21,9,240,41,360,61,240,122,2973,123,294,126,1794])| 8,5=>(2,9,p [34,7,49,15,79,3,85,12,107,5,116,5,122,132,123,107])| 9,3=>(6,1,p [37,12,41,48,61,12,122,120,126,214])| 9,4=>(2,3,p [37,6,41,18,61,2,122,104,123,80])| 10,3=>(1,0,p [37,4,122,21,126,43])| _,_=>(0,0,[])
 | 4,3=>Fb fun| 6,4=>(60,12,p [7,72,57,240,118,360,122,888,126,2340])| 6,5=>(60,12,p [7,72,9,540,57,480,111,360,122,2448,126,1560])| 6,6=>(420,570,p [7,890,9,640,49,6500,118,2520,122,24250,123,5060,126,8020])| 6,7=>(6,28,p [4,34,49,102,111,36,122,38,123,302])| 7,4=>(1,0,p [57,6,118,4,122,16,126,41])| 7,5=>(60,12,p [7,72,9,540,57,480,111,360,122,2592,126,1560])| 7,6=>(120,201,p [7,267,49,2040,118,720,122,7221,123,3966])| 8,4=>(1,0,L96)| 8,5=>(1,0,p [7,1,9,18,55,5,122,46,126,25])| 9,4=>(1,0,L96)| _,_=>(0,0,[])
 | 4,4=>Fu 24 (p [7,95,9,573,69,15,75,23,85,90,97,90,113,207,118,31,122,557])
 | 4,5=>Fu 43 (p [3,289,7,168,9,564,118,258])
 | 4,6=>Fu 1 (p [3,10,7,6,118,3])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 6,5=>(1260,875,p [3,2100,9,1750,79,1750,95,1750,97,700,107,1050,115,1050,122,67200,126,70000])| 6,6=>(16,105,p [59,70,107,70,115,70,122,1720,123,1120,126,600])| 6,7=>(420,2700,p [119,5400,122,42000,123,42000])| 7,5=>(1,0,L104)| 7,6=>(4,35,p [119,70,122,500,123,420,126,80])| 8,5=>(1,0,L104)| _,_=>(0,0,[])
 | 5,5=>Fb fun| 6,6=>(60,417,p [59,216,79,186,95,186,107,216,115,216,122,3036,123,4200,126,2436])| 6,7=>(4,45,p [119,90,122,340,123,540,126,40])| 7,6=>(4,35,p [59,1,107,1,115,1,119,67,122,260,123,418,126,82])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 6,7=>(4,15,p [59,10,107,10,115,10,122,100,123,160,126,180])| _,_=>(0,0,[])
 | 5,7=>Fu 6 (p [3,100,7,10,119,30,122,130])
 | 5,8=>Fu 2 (p [3,37,7,3])
 | _,_=>Fu 0 []
private def m_1A_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,61,0,2,0,2,68,0,0,0,0,4,1,3,120,5,2,3,89,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,68,4,1,3,120,0,0,0,0,5,2,3,89,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,68,4,1,3,120,4,2,2,89,0,0,0,0,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,66,4,1,3,120,4,2,2,89,5,3,2,85,0,0,0,0,7,3,4,120⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,120,4,2,2,85,4,3,1,35,7,3,4,120⟩,
⟨1,0,0,3,32,0,T,31,0,2,0,2,79,4,1,3,57,4,2,2,2,5,2,3,102,5,2,3,120,0,0,0,0⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,22,0,0,0,0,0,0,0,0,4,1,3,57,4,1,3,56,5,1,4,105⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,32,0,0,0,0,3,1,2,48,0,0,0,0,4,1,3,56,5,1,4,105⟩,
⟨2,0,0,2,18,0,F,45,0,1,0,1,28,0,0,0,0,3,1,2,50,4,1,3,57,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,120,0,0,0,0,3,1,2,120,4,1,3,0,4,1,3,120,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,24,3,1,2,56,0,0,0,0,0,0,0,0,4,1,3,56,5,1,4,105⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,22,3,1,2,56,0,0,0,0,4,1,3,57,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,120,3,1,2,120,0,0,0,0,4,1,3,0,4,1,3,120,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,29,3,1,2,56,3,1,2,50,0,0,0,0,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,120,3,1,2,120,3,1,2,120,0,0,0,0,4,1,3,0,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,120,3,1,2,120,3,1,2,120,4,1,3,0,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,71,3,1,2,48,3,1,2,36,5,1,4,86⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,61,0,0,0,0,3,1,2,48,3,1,2,46,5,1,4,86⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,61,3,1,2,48,0,0,0,0,3,1,2,46,5,1,4,86⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,61,3,1,2,46,3,1,2,48,0,0,0,0,5,1,4,86⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,120,3,1,2,120,3,1,2,120,3,1,2,0,0,0,0,0⟩,
⟨1,0,1,5,0,0,F,63,0,2,0,2,68,4,1,3,120,4,2,2,120,5,3,2,89,5,4,1,83,8,4,4,120⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,38,0,0,0,0,3,1,2,76,4,2,2,65,4,2,2,61,6,2,4,120⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,26,3,1,2,88,0,0,0,0,4,2,2,65,4,2,2,61,6,2,4,120⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,32,3,1,2,88,3,2,1,59,0,0,0,0,4,2,2,61,6,2,4,120⟩,
⟨2,0,1,3,16,0,F,47,0,1,0,1,28,3,1,2,88,3,2,1,59,4,2,2,65,0,0,0,0,6,2,4,120⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,120,3,1,2,120,3,2,1,120,4,2,2,120,4,2,2,0,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,61,3,1,2,69,3,2,1,59,3,2,1,52,6,2,4,120⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,29,3,0,3,29,4,0,4,62⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,29,0,0,0,0,3,0,3,29,4,0,4,62⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,29,3,0,3,29,0,0,0,0,4,0,4,62⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,39,3,0,3,41,3,0,3,41,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,29,0,0,0,0,0,0,0,0,3,0,3,29,4,0,4,62⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,29,0,0,0,0,3,0,3,29,0,0,0,0,4,0,4,62⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,39,0,0,0,0,3,0,3,41,3,0,3,41,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,29,2,0,2,29,0,0,0,0,0,0,0,0,4,0,4,62⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,41,2,0,2,39,0,0,0,0,3,0,3,41,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,41,2,0,2,39,3,0,3,41,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,26,2,0,2,29,2,0,2,23,4,0,4,42⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,22,0,0,0,0,2,0,2,27,2,0,2,29,4,0,4,42⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,22,2,0,2,27,0,0,0,0,2,0,2,29,4,0,4,42⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,22,2,0,2,27,2,0,2,29,0,0,0,0,4,0,4,42⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,29,2,0,2,33,2,0,2,29,2,0,2,29,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,46,0,0,0,0,3,1,2,62,4,2,2,63,4,2,2,69,6,2,4,120⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,29,3,0,3,29,4,0,4,62⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,29,0,0,0,0,3,0,3,29,4,0,4,62⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,29,3,0,3,29,0,0,0,0,4,0,4,62⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,120,3,0,3,0,3,0,3,120,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,43,3,1,2,49,3,1,2,48,5,1,4,101⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,26,2,0,2,25,2,0,2,27,4,0,4,42⟩,
⟨1,1,0,3,4,2,F,59,0,1,0,1,22,3,1,2,86,0,0,0,0,4,2,2,63,4,2,2,69,6,2,4,120⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,29,3,0,3,29,4,0,4,62⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,29,0,0,0,0,0,0,0,0,3,0,3,29,4,0,4,62⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,29,0,0,0,0,3,0,3,29,0,0,0,0,4,0,4,62⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,120,0,0,0,0,3,0,3,0,3,0,3,120,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,43,0,0,0,0,3,1,2,49,3,1,2,48,5,1,4,101⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,27,0,0,0,0,2,0,2,25,2,0,2,26,4,0,4,42⟩
]
private def m_1A_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 8,0,0,false=>2| 16,0,0,false=>3| 1,0,0,false=>4| 32,0,0,true=>5| 6,0,0,false=>6| 10,0,0,false=>7| 18,0,0,false=>8| 34,0,0,false=>9| 12,0,0,false=>10| 20,0,0,false=>11| 36,0,0,false=>12| 24,0,0,false=>13| 40,0,0,false=>14| 48,0,0,false=>15| 3,0,0,false=>16| 5,0,0,false=>17| 9,0,0,false=>18| 17,0,0,false=>19| 33,0,0,false=>20| 0,1,0,false=>21| 2,1,0,false=>22| 4,1,0,false=>23| 8,1,0,false=>24| 16,1,0,false=>25| 32,1,0,false=>26| 1,1,0,false=>27| 6,1,0,false=>28| 10,1,0,false=>29| 18,1,0,false=>30| 34,1,0,false=>31| 12,1,0,false=>32| 20,1,0,false=>33| 36,1,0,false=>34| 24,1,0,false=>35| 40,1,0,false=>36| 48,1,0,false=>37| 3,1,0,false=>38| 5,1,0,false=>39| 9,1,0,false=>40| 17,1,0,false=>41| 33,1,0,false=>42| 2,0,1,false=>43| 6,0,1,false=>44| 10,0,1,false=>45| 18,0,1,false=>46| 34,0,1,false=>47| 2,1,1,false=>48| 3,0,1,false=>49| 4,0,2,false=>50| 6,0,2,false=>51| 12,0,2,false=>52| 20,0,2,false=>53| 36,0,2,false=>54| 4,1,2,false=>55| 5,0,2,false=>56| _,_,_,_=>0
private def m_1A_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L112| _=>[]
private def m_1A_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 0,5,3=>p [61,1,65,1,69,1,81,1,85,1,97,1,119,2,122,7,123,1,125,1,126,2]| 1,5,4=>p [9,2,81,1,85,1,97,1,119,2,122,6,123,1,125,1,126,2]| 2,5,3=>p [9,4,65,2,69,2,97,2,119,4,122,12,123,2,125,2,126,4]| 2,5,4=>p [9,2,65,1,69,1,97,1,119,2,122,6,123,1,125,1,126,2]| 3,5,3=>p [9,5,61,3,69,3,85,3,119,4,122,15,125,2,126,5]| 3,5,4=>p [9,4,61,2,69,2,85,2,119,4,122,12,123,2,125,2,126,4]| 3,5,5=>p [9,2,61,1,69,1,85,1,119,2,122,6,123,1,125,1,126,2]| 4,5,3=>p [9,5,61,3,65,3,81,3,119,4,122,15,125,2,126,5]| 4,5,4=>p [9,4,61,2,65,2,81,2,119,4,122,12,123,2,125,2,126,4]| 4,5,5=>p [9,2,61,1,65,1,81,1,119,2,122,6,123,1,125,1,126,2]| 5,5,5=>p [55,2,75,2,91,2,103,2,111,2,122,2,124,8,126,8]| 5,5,7=>p [119,2,122,4,123,6,125,1,127,2]| 5,5,8=>L125| 5,6,7=>L125| 5,7,6=>L125| 5,8,5=>L125| _,_,_=>[]
private def m_1A_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,22,30,92,41,18,49,6,122,230])
 | 0,2=>Fb fun| 5,4=>(1,3,p [3,10,4,16,9,21,30,55,55,19,122,118])| 6,3=>(1,0,L128)| 6,4=>(60,172,p [7,172,9,2188,30,3980,122,7300,123,1720])| 7,3=>(1,0,L128)| 7,4=>(13,43,p [7,43,9,411,30,891,122,1639,123,430])| 8,3=>(1,0,L128)| 8,4=>(60,258,p [9,1758,30,4152,122,7644,123,3096])| 9,3=>(1,0,L128)| 9,4=>(6,43,p [30,484,122,902,123,537])| 10,3=>(1,0,p [30,27,55,25,122,68,123,68])| _,_=>(0,0,[])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 2 (p [13,20,30,64,37,122,41,10,61,7,65,17,69,17,122,321])
 | 1,3=>Fb fun| 5,5=>(60,0,p [3,678,7,510,30,2796,37,1530,75,654,103,90,119,90,122,10116,125,411,126,1740])| 5,6=>(112,559,p [3,2654,4,94,30,3390,37,2277,61,1065,65,1065,69,1065,75,847,103,653,111,653,119,1306,122,17054])| 6,4=>(68,171,p [7,171,9,1140,30,1710,37,855,81,570,85,570,97,570,122,8844,126,5595])| 6,5=>(29,135,p [3,88,7,179,30,1479,37,1039,61,232,65,232,69,232,122,5017,123,1086,126,363])| 6,6=>(24,267,p [37,615,61,81,65,81,69,81,75,1035,103,33,111,267,119,300,122,1674,123,2904])| 7,4=>(420,1710,p [7,1710,30,17100,37,8550,122,60660,123,17100,126,24750])| 7,5=>(6,48,p [30,182,37,176,61,80,65,80,69,80,75,58,122,880,123,576])| 7,6=>(6,48,p [37,160,61,64,65,64,69,64,75,240,122,656,123,576])| 8,4=>(24,171,p [30,1026,37,342,122,3564,123,2052,126,1170])| 8,5=>(4,32,p [30,179,37,130,61,47,65,47,69,47,122,657,123,384])| 9,4=>(1,0,p [30,57,37,57,122,177,123,63])| _,_=>(0,0,[])
 | 1,4=>Fu 1 (p [37,30,61,30,65,30,69,30,77,30,122,90])
 | 2,1=>Fu 1 (p [30,59,34,59,116,2,122,118])
 | 2,2=>Fb fun| 5,5=>(32,178,p [3,572,9,145,30,1065,41,125,61,28,69,64,79,81,91,763,103,270,107,145,111,206,115,81,119,621,122,6217,126,974])| 5,6=>(6,54,p [3,99,4,4,9,3,41,21,55,34,79,3,85,12,91,328,103,58,107,3,111,46,119,141,122,921,123,299])| 6,3=>(1,0,L150)| 6,4=>(420,957,p [9,6380,30,17805,34,2363,41,957,65,3190,69,3190,97,3190,119,1914,122,78529,126,30681])| 6,5=>(29,48,p [9,152,30,1497,34,77,41,951,61,903,65,76,69,76,81,439,85,497,97,76,119,96,122,6166,123,252])| 6,6=>(6,69,p [9,4,34,9,41,65,79,4,85,12,91,306,103,69,107,4,111,57,119,130,122,667,123,690])| 7,3=>(1,0,L150)| 7,4=>(420,360,p [9,360,30,25440,34,6060,41,10800,61,10440,65,180,69,180,107,180,115,180,119,360,122,87600,123,3240,126,13800])| 7,5=>(53,114,p [30,3100,34,350,41,1754,59,76,61,1640,81,639,85,639,107,76,115,76,119,76,122,11450,123,1140])| 7,6=>(4,43,p [34,21,41,43,85,8,91,214,103,39,111,35,119,74,122,555,123,442])| 8,3=>(1,0,L150)| 8,4=>(2,0,L157)| 8,5=>(11,45,p [30,719,34,79,41,336,61,270,81,73,85,93,107,30,115,30,119,30,122,2488,123,480])| 9,3=>(1,0,L150)| 9,4=>(2,0,L157)| 10,3=>(1,0,p [30,2,34,1,122,120,123,118])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,5=>(60,0,p [3,1588,7,20,9,8,30,2160,55,60,61,8,79,8,81,60,85,60,91,548,97,8,119,68,122,12016,125,550,126,1732])| 5,6=>(22,124,p [3,469,4,87,9,84,41,153,55,211,61,237,79,84,81,364,85,364,91,965,97,84,119,295,122,3126])| 6,4=>(25,3,p [9,20,30,18,65,10,69,10,81,6,92,6,97,10,122,3006,126,2976])| 6,5=>(37,93,p [3,270,7,228,30,1647,41,166,61,166,81,943,85,943,122,7826,123,120,126,648])| 6,6=>(6,62,p [41,25,55,37,61,25,81,87,85,87,91,273,119,37,122,609,123,707])| 7,4=>(4,1,p [30,6,81,2,122,484,123,12,126,470])| 7,5=>(60,168,p [7,168,30,1512,41,1392,61,1392,81,2064,85,2064,122,11496,123,1680])| 7,6=>(420,3600,p [41,3600,61,3600,81,7200,85,7200,91,18000,122,50400,123,43200])| 8,4=>(6,2,p [30,12,122,732,123,24,126,704])| 8,5=>(2,9,p [30,45,41,50,61,50,81,59,85,59,122,376,123,108])| 9,4=>(1,1,p [30,6,122,130,123,124])| _,_=>(0,0,[])
 | 2,4=>Fu 1 (p [41,30,61,30,81,30,85,30,93,30,122,90])
 | 3,1=>Fu 1 (p [34,59])
 | 3,2=>Fb fun| 5,6=>(38,243,p [3,715,4,365,9,53,59,114,61,308,65,308,69,232,75,1782,81,308,85,232,97,232,103,106,115,76,119,646,122,5284])| 5,7=>(4,29,p [3,71,4,35,59,15,61,13,65,10,69,2,81,10,85,2,91,210,97,2,103,53,107,3,115,11,119,68,122,389,123,75])| 6,3=>(11,2,p [61,236,69,20,85,20,111,353,119,4,122,943,126,707])| 6,4=>(11,2,p [30,322,61,236,69,20,85,20,91,31,119,4,122,1650,126,707])| 6,5=>(38,93,p [7,76,9,620,30,1685,61,310,65,346,69,310,81,346,85,310,119,34,122,7220,126,1676])| 6,6=>(31,370,p [59,165,61,165,65,125,75,1580,81,125,103,245,107,40,115,165,119,410,122,2965,123,3700])| 6,7=>(1,10,p [59,5,61,5,65,5,81,5,91,50,103,5,115,5,119,10,122,65,123,100])| 7,3=>(1,0,p [61,24,111,31,122,89,126,65])| 7,4=>(1,0,p [30,32,34,2,61,22,91,1,118,2,122,152,126,63])| 7,5=>(13,80,p [7,20,30,715,59,40,61,40,115,40,119,40,122,2535,123,800,126,505])| 7,6=>(31,364,p [7,13,59,182,61,133,65,133,75,1621,81,133,103,205,115,182,119,387,122,3792,123,3640])| 8,3=>(1,0,L184)| 8,4=>(1,0,L185)| 8,5=>(1,10,p [30,65,59,6,107,14,122,215,123,125])| 9,3=>(1,0,L184)| 9,4=>(1,0,L185)| 10,3=>(1,0,p [75,31,122,89,123,89])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,6=>(420,1872,p [3,2460,4,840,7,1584,9,7560,30,7800,61,3780,69,3780,85,3780,103,14880,119,2196,122,32580,126,16512])| 5,7=>(60,522,p [3,1662,4,1158,9,174,21,174,61,174,75,1860,103,1920,107,174,115,174,119,1374,122,2616,123,60])| 6,4=>(73,27,p [7,27,9,180,30,2398,61,90,69,90,85,90,122,4027,126,6227])| 6,5=>(257,729,p [3,682,7,1306,9,3496,30,13343,61,1276,69,1748,85,1748,97,556,122,26369,126,12037])| 6,6=>(120,786,p [7,378,9,786,30,5745,61,393,65,711,69,393,81,711,85,393,97,711,119,642,122,11427,123,6855,126,2856])| 6,7=>(60,684,p [7,92,59,268,61,268,65,120,75,2892,81,120,97,120,103,380,107,148,115,268,119,360,123,7128])| 7,4=>(1,1,p [7,1,30,36,122,59,123,10,126,79])| 7,5=>(420,2460,p [7,600,9,360,30,23820,119,360,122,42180,123,27960,126,16500])| 7,6=>(29,239,p [7,69,30,1543,65,142,81,142,97,142,107,329,122,2851,123,2730,126,247])| 8,4=>(2,3,p [30,74,122,122,123,36,126,154])| 8,5=>(6,46,p [9,24,30,394,107,40,122,710,123,694])| 9,4=>(2,9,p [30,98,122,170,123,214])| _,_=>(0,0,[])
 | 3,4=>Fu 4 (p [7,26,9,10,30,125,57,51,65,86,81,86,97,102,105,3,122,284])
 | 3,5=>Fu 37 (p [3,524,7,239,65,58,81,58,97,183,103,1852])
 | 3,6=>Fu 39 (p [3,637,7,558,103,1095])
 | 4,1=>Fu 1 (p [34,24,61,35,122,33])
 | 4,2=>Fb fun| 5,6=>(4,27,p [3,94,4,29,5,2,79,35,95,35,107,35,119,35,122,76,126,35])| 5,7=>(120,761,p [3,2831,4,571,5,2725,7,87,79,436])| 6,3=>(13,7,p [7,42,9,70,122,145,126,869])| 6,4=>(82,336,p [3,1245,7,119,9,326,79,326,95,326,107,326,119,326,122,5685,126,2368])| 6,5=>(57,293,p [3,886,7,53,9,291,79,283,95,283,107,283,119,291,122,4731,123,498,126,1358])| 6,6=>(12,116,p [3,80,7,13,9,59,79,59,95,59,107,59,119,59,122,179,123,970,126,59])| 6,7=>(407,3306,p [3,3202,7,598,9,1191,79,1191,95,1191,107,1191,115,1191,119,1191,123,27308])| 7,3=>(1,0,L211)| 7,4=>(24,126,p [7,21,49,219,122,1179,123,1470,126,723])| 7,5=>(1,7,p [9,6,49,3,119,6,122,60,123,78,126,24])| 7,6=>(87,850,p [7,92,9,965,79,182,95,182,107,182,115,182,119,182,122,1476,123,9288])| 8,3=>(1,0,L211)| 8,4=>(19,39,p [7,47,53,16,122,1561,123,374,126,1155])| 8,5=>(13,85,p [7,3,9,117,119,57,122,1079,123,957,126,333])| 9,3=>(1,0,L211)| 9,4=>(2,9,p [122,166,123,108,126,94])| 10,3=>(1,0,p [122,9,123,83])| _,_=>(0,0,[])
 | 4,3=>Fb fun| 5,6=>(46,187,p [3,681,4,270,9,152,30,3153,49,308,55,244,79,152,95,152,107,152,111,4,119,156,122,4852,126,1112])| 5,7=>(6,58,p [3,46,9,30,55,65,57,30,103,23,111,95,118,259,119,118,122,132,123,486])| 6,4=>(24,9,p [9,72,30,942,49,708,61,36,65,36,81,36,122,1068,126,1212])| 6,5=>(12,49,p [9,72,30,689,49,176,61,36,65,36,81,36,122,1006,123,480,126,428])| 6,6=>(420,2370,p [9,4650,30,25020,49,3780,61,2325,65,2325,81,2325,119,240,122,39150,123,21225,126,12360])| 6,7=>(60,624,p [9,540,55,246,57,432,103,198,111,786,118,2862,119,984,122,528,123,6504])| 7,4=>(24,27,p [30,1050,49,636,122,1212,123,324,126,1140])| 7,5=>(12,61,p [30,749,49,128,122,1054,123,732,126,380])| 7,6=>(60,354,p [9,66,30,3636,49,1032,69,558,85,558,97,558,119,96,122,5610,123,4182])| 8,4=>(2,3,p [30,92,122,110,123,36,126,142])| 8,5=>(2,13,p [9,18,30,139,115,7,119,1,122,204,123,155,126,45])| 9,4=>(2,9,p [30,128,122,182,123,202])| _,_=>(0,0,[])
 | 4,4=>Fu 6 (p [9,222,30,108,69,104,85,104,97,104,113,68,118,114,122,212])
 | 4,5=>Fu 60 (p [3,1164,9,324,118,3384])
 | 4,6=>Fu 6 (p [3,160,118,240])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(60,0,p [3,964,4,2080,9,1140,79,200,95,200,107,500,115,1140,122,4488,125,1008,126,4220])| 6,5=>(6,56,p [4,22,9,112,57,2,79,92,115,112,122,358,123,446,126,496])| 6,6=>(4,85,p [9,76,115,71,119,83,122,685,123,949,126,75])| 7,5=>(4,75,p [9,76,79,2,95,2,107,2,115,6,119,124,122,664,123,888,126,56])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(61,0,p [3,1011,7,606,9,1017,79,358,95,358,107,358,115,858,125,861,126,3981])| 6,6=>(420,2700,p [3,900,9,5400,79,5400,95,900,115,5400,122,17100,123,18900,126,38700])| _,_=>(0,0,[])
 | 5,6=>Fu 1 (p [3,30,7,5,119,15,122,125])
 | 5,7=>Fu 1 (p [3,30,7,5,119,15,122,5])
 | 5,8=>Fu 1 (p [3,34,7,6])
 | _,_=>Fu 0 []
private def m_1B0_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,61,0,2,0,2,71,0,0,0,0,4,1,3,120,5,2,3,85,5,3,2,84,7,3,4,120⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,71,4,1,3,120,0,0,0,0,5,2,3,85,5,3,2,84,7,3,4,120⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,71,4,1,3,120,4,2,2,85,0,0,0,0,5,3,2,84,7,3,4,120⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,71,4,1,3,120,4,2,2,85,5,3,2,84,0,0,0,0,7,3,4,120⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,104,4,2,2,77,4,3,1,59,7,3,4,120⟩,
⟨1,0,0,3,8,0,T,55,0,2,0,2,72,4,1,3,20,4,2,2,32,0,0,0,0,5,2,3,116,7,2,5,120⟩,
⟨1,0,0,3,16,0,T,47,0,2,0,2,72,4,1,3,21,4,2,2,32,5,2,3,115,0,0,0,0,7,2,5,120⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,28,0,0,0,0,0,0,0,0,4,1,3,60,4,1,3,59,5,1,4,93⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,39,0,0,0,0,3,1,2,49,0,0,0,0,4,1,3,59,5,1,4,93⟩,
⟨2,0,0,2,18,0,F,45,0,1,0,1,38,0,0,0,0,3,1,2,49,4,1,3,60,0,0,0,0,5,1,4,93⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,39,0,0,0,0,3,1,2,82,4,1,3,60,4,1,3,59,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,27,3,1,2,61,0,0,0,0,0,0,0,0,4,1,3,59,5,1,4,93⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,25,3,1,2,62,0,0,0,0,4,1,3,60,0,0,0,0,5,1,4,93⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,39,3,1,2,82,0,0,0,0,4,1,3,60,4,1,3,59,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,18,3,1,2,67,3,1,2,49,0,0,0,0,0,0,0,0,5,1,4,106⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,21,3,1,2,82,3,1,2,78,0,0,0,0,4,1,3,59,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,20,3,1,2,78,3,1,2,82,4,1,3,60,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,68,3,1,2,45,3,1,2,36,5,1,4,91⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,52,0,0,0,0,3,1,2,50,3,1,2,48,5,1,4,91⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,76,3,1,2,5,0,0,0,0,3,1,2,53,5,1,4,106⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,77,3,1,2,5,3,1,2,51,0,0,0,0,5,1,4,107⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,97,3,1,2,39,3,1,2,51,3,1,2,53,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,39,0,0,0,0,3,1,2,82,4,2,2,60,4,2,2,59,6,2,4,120⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,39,3,1,2,82,0,0,0,0,4,2,2,60,4,2,2,59,6,2,4,120⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,39,3,1,2,106,3,2,1,36,0,0,0,0,4,2,2,59,6,2,4,120⟩,
⟨2,0,1,3,16,0,F,47,0,1,0,1,38,3,1,2,106,3,2,1,36,4,2,2,60,0,0,0,0,6,2,4,120⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,39,3,1,2,120,3,2,1,82,4,2,2,60,4,2,2,59,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,97,3,1,2,39,3,2,1,51,3,2,1,53,6,2,4,120⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,34,3,0,3,35,4,0,4,51⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,32,0,0,0,0,3,0,3,36,4,0,4,52⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,34,3,0,3,34,0,0,0,0,4,0,4,52⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,46,3,0,3,34,3,0,3,40,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,32,0,0,0,0,0,0,0,0,3,0,3,36,4,0,4,52⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,34,0,0,0,0,3,0,3,34,0,0,0,0,4,0,4,52⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,46,0,0,0,0,3,0,3,34,3,0,3,40,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,30,2,0,2,28,0,0,0,0,0,0,0,0,4,0,4,62⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,43,2,0,2,37,0,0,0,0,3,0,3,40,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,44,2,0,2,42,3,0,3,34,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,2,2,0,2,32,2,0,2,34,4,0,4,52⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,14,0,0,0,0,2,0,2,21,2,0,2,33,4,0,4,52⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,23,2,0,2,2,0,0,0,0,2,0,2,34,4,0,4,62⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,24,2,0,2,2,2,0,2,32,0,0,0,0,4,0,4,62⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,32,2,0,2,22,2,0,2,32,2,0,2,34,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,22,0,0,0,0,3,1,2,82,4,2,2,68,4,2,2,68,6,2,4,120⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,34,3,0,3,35,4,0,4,51⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,28,0,0,0,0,3,0,3,36,4,0,4,56⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,28,3,0,3,36,0,0,0,0,4,0,4,56⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,38,3,0,3,42,3,0,3,40,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,67,3,1,2,44,3,1,2,43,5,1,4,86⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,4,2,0,2,32,2,0,2,32,4,0,4,52⟩,
⟨1,1,0,3,4,2,F,59,0,1,0,1,16,3,1,2,88,0,0,0,0,4,2,2,68,4,2,2,68,6,2,4,120⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,34,3,0,3,35,4,0,4,51⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,28,0,0,0,0,0,0,0,0,3,0,3,36,4,0,4,56⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,30,0,0,0,0,3,0,3,34,0,0,0,0,4,0,4,56⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,46,0,0,0,0,3,0,3,34,3,0,3,40,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,67,0,0,0,0,3,1,2,44,3,1,2,43,5,1,4,86⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,6,0,0,0,0,2,0,2,30,2,0,2,32,4,0,4,52⟩
]
private def m_1B0_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 8,0,0,false=>2| 16,0,0,false=>3| 1,0,0,false=>4| 8,0,0,true=>5| 16,0,0,true=>6| 6,0,0,false=>7| 10,0,0,false=>8| 18,0,0,false=>9| 34,0,0,false=>10| 12,0,0,false=>11| 20,0,0,false=>12| 36,0,0,false=>13| 24,0,0,false=>14| 40,0,0,false=>15| 48,0,0,false=>16| 3,0,0,false=>17| 5,0,0,false=>18| 9,0,0,false=>19| 17,0,0,false=>20| 33,0,0,false=>21| 2,1,0,false=>22| 4,1,0,false=>23| 8,1,0,false=>24| 16,1,0,false=>25| 32,1,0,false=>26| 1,1,0,false=>27| 6,1,0,false=>28| 10,1,0,false=>29| 18,1,0,false=>30| 34,1,0,false=>31| 12,1,0,false=>32| 20,1,0,false=>33| 36,1,0,false=>34| 24,1,0,false=>35| 40,1,0,false=>36| 48,1,0,false=>37| 3,1,0,false=>38| 5,1,0,false=>39| 9,1,0,false=>40| 17,1,0,false=>41| 33,1,0,false=>42| 2,0,1,false=>43| 6,0,1,false=>44| 10,0,1,false=>45| 18,0,1,false=>46| 34,0,1,false=>47| 2,1,1,false=>48| 3,0,1,false=>49| 4,0,2,false=>50| 6,0,2,false=>51| 12,0,2,false=>52| 20,0,2,false=>53| 36,0,2,false=>54| 4,1,2,false=>55| 5,0,2,false=>56| _,_,_,_=>0
private def m_1B0_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L112| _=>[]
private def m_1B0_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 2,5,3=>L243| 3,5,3=>p [9,43,61,17,69,26,85,17,89,9,119,34,122,77,125,17,126,43]| 3,5,4=>L245| 4,5,3=>L246| 4,5,4=>L247| 5,5,5=>L248| 5,5,8=>L249| _,_,_=>[]
private def m_1B0_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,38,49,1,122,36])
 | 0,2=>Fb fun| 5,3=>(1,3,p [3,10,7,11])| 5,4=>(396,1036,p [3,3473,7,4432])| 6,3=>(16,39,p [3,130,7,104,121,16,126,356])| 6,4=>(50,167,p [3,510,7,422,9,183,121,50,123,140])| 7,3=>(34,39,p [3,130,7,104,121,34,126,1634])| 7,4=>(74,359,p [3,382,7,550,9,159,121,74,123,2444])| 8,3=>(420,0,L257)| 8,4=>(23,131,p [7,179,121,23,123,1310])| 9,3=>(420,0,L257)| 9,4=>(4,31,p [7,2,121,4,123,369])| 10,3=>(420,0,p [7,1560,121,420,123,23580])| _,_=>(0,0,[])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [37,82,65,3,69,3,79,8,95,13,116,11,122,83])
 | 1,3=>Fb fun| 5,4=>(12,0,p [3,16,7,56,9,240,59,9,81,120,85,120,95,9,97,120,107,9,115,9,119,81,122,194,125,102,126,996])| 5,5=>(100,0,p [3,1058,7,800,9,600,37,900,59,130,61,2780,65,1500,69,1400,81,110,85,110,95,510,97,490,107,30,115,130,119,730,122,9166,125,971,126,1620])| 5,6=>(420,2844,p [3,9480,4,6864,37,6720,59,1551,61,10176,65,3924,69,3504,75,2376,95,1551,107,1131,111,2520,115,1551,119,4071,122,28326])| 6,4=>(1,0,L265)| 6,5=>(22,142,p [7,105,9,37,37,621,61,683,65,355,69,355,95,37,97,37,119,37,122,2469,123,1383])| 6,6=>(420,3600,p [7,1560,9,2100,37,7200,59,930,61,12000,65,4830,69,4830,95,3030,97,2100,119,1050,122,24900,123,33900])| 7,4=>(1,0,L265)| 7,5=>(260,2218,p [7,792,9,239,37,7242,61,8230,65,2684,69,2424,75,717,95,239,107,239,115,239,122,31546,123,24315])| 7,6=>(1260,7420,p [7,6370,37,36400,61,36050,65,17640,69,17640,122,127540,123,76300])| 8,4=>(1,0,L265)| 8,5=>(2,19,p [37,75,61,86,65,38,69,36,122,248,123,228,127,61])| 9,4=>(1,0,p [37,23,122,97,123,97])| _,_=>(0,0,[])
 | 1,4=>Fu 1 (p [7,8,37,24,61,24,65,24,69,24,73,10,77,6,122,88])
 | 2,1=>Fu 1 (p [34,36,116,46])
 | 2,2=>Fb fun| 5,4=>(60,0,p [3,72,4,180,41,2580,122,2844,125,54,126,2160])| 5,5=>(420,1540,p [3,4160,9,2920,41,18060,65,1600,69,1320,81,1600,85,1600,91,5840,103,1400,107,1320,115,1600,119,4320,122,17140,126,1320])| 5,6=>(39,132,p [3,435,9,191,41,1589,61,88,65,15,81,103,85,103,91,558,103,141,107,176,115,191,119,332,122,1315])| 6,3=>(44,9,p [7,6,9,90,73,90,92,6,122,552,126,3572])| 6,4=>(1,0,L278)| 6,5=>(60,212,p [9,72,41,2924,61,416,81,448,85,416,91,216,103,208,107,72,115,72,119,280,122,3180,123,2120])| 6,6=>(1260,7140,p [9,5320,41,49840,61,980,81,4340,85,980,91,12600,103,1680,107,1960,115,5320,119,7000,122,21140,123,71400])| 7,3=>(1,0,p [37,3,122,15,126,82])| 7,4=>(1,0,L278)| 7,5=>(33,177,p [9,74,41,1479,61,134,81,134,85,134,91,117,103,132,107,74,115,74,118,105,119,206,122,1827,123,1770])| 7,6=>(24,133,p [41,1032,81,61,91,231,103,35,107,77,115,77,119,112,122,702,123,1407])| 8,3=>(1,0,p [61,3,122,15,126,82])| 8,4=>(1,0,L278)| 8,5=>(1,1,p [41,75,61,32,81,32,85,32,122,53,123,12,127,62])| 9,3=>(1,0,p [61,3,122,15,126,82])| 9,4=>(1,0,L278)| 10,3=>(1,0,p [122,15,123,85])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(60,0,p [3,538,7,530,9,390,41,660,65,90,81,150,97,300,115,90,119,390,122,26,125,501,126,2430])| 5,5=>(60,0,p [3,652,7,530,9,190,41,770,81,360,85,120,107,190,115,190,119,190,122,2694,125,489,126,2010])| 5,6=>(57,324,p [3,1080,4,1138,41,1139,75,590,81,835,85,607,119,590,122,1093])| 6,4=>(120,387,p [3,830,7,802,9,1380,41,540,81,480,97,1380,122,7258,126,5640])| 6,5=>(6,26,p [3,28,7,40,41,144,61,48,81,128,85,104,122,448,123,176])| 6,6=>(60,516,p [7,216,9,88,41,1268,61,396,81,636,85,396,107,88,115,88,119,88,122,16,123,5496])| 7,4=>(60,318,p [7,318,9,690,41,270,81,240,97,690,122,3378,123,2490,126,2820])| 7,5=>(1260,7420,p [7,7420,41,20160,81,15820,85,10780,122,94500,123,74200,126,30240])| 7,6=>(49,393,p [7,158,41,1045,61,261,81,589,85,393,122,744,123,4400])| 8,4=>(60,318,p [7,318,41,960,122,4650,123,3180,126,3060])| 8,5=>(60,444,p [7,240,41,1440,61,480,81,984,85,744,122,4776,123,4848])| 9,4=>(1,8,p [41,16,122,88,123,136])| _,_=>(0,0,[])
 | 2,4=>Fu 2 (p [7,19,41,32,81,65,85,57,93,10,122,35])
 | 3,1=>Fu 60 (p [7,83,34,2811])
 | 3,2=>Fb fun| 5,5=>(60,264,p [3,948,4,372,9,240,61,60,79,180,95,180,115,240,119,240,122,3084,126,1632])| 5,6=>(48,285,p [3,1014,4,435,65,48,79,287,81,48,95,335,115,335,119,335,122,1954,126,585])| 5,7=>(11,75,p [3,246,4,123,5,240,65,21,81,21,95,11,97,10,101,10,115,11,119,11,123,23])| 6,3=>(106,137,p [3,281,7,170,9,742,61,742,126,6164])| 6,4=>(54,199,p [3,262,7,22,9,378,61,378,119,162,122,2376,123,1280,126,2160])| 6,5=>(44,296,p [3,301,9,195,41,34,61,78,73,34,79,117,95,117,115,229,119,195,122,2541,123,2180,126,1155])| 6,6=>(92,959,p [3,300,5,341,7,7,9,351,37,67,61,351,65,67,81,134,107,284,115,418,119,418,123,9366])| 6,7=>(19,152,p [3,148,5,60,7,24,9,56,61,56,107,56,115,56,119,56,123,1252])| 7,3=>(136,103,p [3,26,7,116,9,952,61,1506,126,8810])| 7,4=>(22,93,p [7,3,9,154,61,154,119,1,122,903,123,955,126,945])| 7,5=>(60,452,p [9,420,61,56,79,104,95,104,115,160,119,160,122,3508,123,4840,126,1532])| 7,6=>(6,64,p [9,40,61,24,65,8,81,8,107,16,115,32,119,32,122,24,123,680])| 8,3=>(24,7,p [37,84,41,84,61,286,122,134,126,1590])| 8,4=>(2,15,p [9,2,37,2,41,2,107,10,115,2,119,2,122,122,123,176,126,46])| 8,5=>(13,90,p [7,7,9,91,59,26,107,29,122,1092,123,1333])| 9,3=>(24,7,p [37,84,41,84,61,286,122,246,126,1590])| 9,4=>(2,0,p [37,7,41,7,61,25,122,153,123,114,126,15])| 10,3=>(1,0,p [122,12,123,84])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,5=>(420,0,p [3,4560,7,1890,9,840,61,510,121,11670,125,2235,126,13950])| 5,6=>(93,492,p [3,1434,5,205,7,394,9,681,45,186,61,681,115,681,119,681,121,1130,126,2673])| 5,7=>(67,453,p [3,1727,4,296,5,1158,7,264,9,469,81,335,107,450])| 6,4=>(163,432,p [3,1871,7,477,9,488,61,488,121,4401,126,5704])| 6,5=>(1260,5950,p [3,5320,7,2380,9,10080,57,2520,61,2520,95,350,115,2520,121,35280,123,50610,126,36890])| 6,6=>(128,822,p [3,601,7,133,9,411,45,795,61,411,115,411,119,411,121,3429,123,7163,126,2863])| 6,7=>(199,1371,p [3,2495,7,758,9,461,81,63,107,2192,121,3516,123,9946])| 7,4=>(60,46,p [7,232,9,568,61,88,121,1712,126,3788])| 7,5=>(157,851,p [3,304,7,250,9,1289,121,4677,123,9104,126,4173])| 7,6=>(13,87,p [7,15,45,175,65,58,81,58,115,25,121,319,123,1173])| 8,4=>(26,57,p [7,82,57,208,121,780,123,520,126,1382])| 8,5=>(60,372,p [7,12,45,480,121,1800,123,4440,126,1620])| 9,4=>(1,5,p [121,30,123,105])| _,_=>(0,0,[])
 | 3,4=>Fb fun| 5,5=>(204,0,p [3,3738,7,2074,9,408,125,1225,126,2254])| 5,6=>(199,294,p [3,3766,7,1035,9,398,121,4459])| 5,7=>(222,842,p [3,5198,7,1910,45,455,81,11,107,1297])| 6,5=>(107,117,p [3,1891,7,423,9,214,121,3103,126,200])| 6,6=>(17,22,p [3,305,7,71,9,34,121,471,126,34])| 6,7=>(101,147,p [3,1887,7,445,45,202,107,38,121,2673])| 7,5=>(166,203,p [3,2734,7,604,9,498,121,4980,126,1072])| 7,6=>(94,131,p [3,1492,7,334,9,413,121,2820,123,797])| 8,5=>(60,78,p [3,822,7,216,45,330,57,150,121,1800,123,780])| _,_=>(0,0,[])
 | 3,5=>Fu 6 (p [3,102,7,58,121,50])
 | 3,6=>Fu 1 (p [3,17,7,12])
 | 4,1=>Fu 1 (p [61,59,122,57])
 | 4,2=>Fb fun| 5,5=>(60,108,p [3,780,4,744,9,180,79,180,95,180,107,180,119,180,122,3036,125,288,126,2004])| 5,6=>(48,315,p [3,1050,4,453,61,144,69,48,79,281,85,48,95,329,107,473,119,473,122,1822,126,591])| 5,7=>(19,131,p [3,422,4,173,5,340,61,34,69,61,85,61,95,19,107,95,119,95,123,67])| 6,3=>(13,8,p [7,48,9,80,122,188,126,852])| 6,4=>(53,292,p [3,323,7,66,9,86,79,86,95,86,107,86,119,86,122,2856,123,2382,126,1596])| 6,5=>(62,440,p [3,405,7,28,9,237,61,68,79,169,95,169,107,237,119,237,122,3811,123,3534,126,1465])| 6,6=>(24,272,p [3,3,5,172,7,28,9,25,79,25,95,25,107,25,119,25,123,2930,126,25])| 6,7=>(32,272,p [3,191,5,247,7,60,9,5,79,5,95,5,107,5,115,5,119,5,123,2495])| 7,3=>(60,64,p [7,208,9,288,122,1216,123,352,126,3824])| 7,4=>(1,6,p [7,1,49,6,122,47,123,70,126,28])| 7,5=>(87,636,p [7,30,9,655,79,133,95,133,107,133,119,133,122,5271,123,7040,126,2037])| 7,6=>(51,556,p [7,65,9,98,79,98,95,98,107,98,115,164,119,98,122,711,123,6150])| 8,3=>(1,2,p [122,16,123,24,126,68])| 8,4=>(2,15,p [9,2,34,3,115,7,122,122,123,180,126,46])| 8,5=>(13,88,p [7,8,9,78,115,35,122,1092,123,1334])| 9,3=>(1,6,p [122,48,123,72,126,36])| 9,4=>(1,6,p [57,1,122,84,123,107])| 10,3=>(1,0,p [122,12,123,84])| _,_=>(0,0,[])
 | 4,3=>Fb fun| 5,5=>(420,0,p [3,3820,7,1680,9,440,49,2080,61,440,107,440,121,13000,125,1980,126,14720])| 5,6=>(12,69,p [3,198,4,81,5,131,7,26,9,96,61,72,107,72,119,24,121,181,126,342])| 5,7=>(384,3020,p [3,11398,5,10591,7,1426,37,1,49,2304,69,1,85,2,107,1,115,3994])| 6,4=>(67,152,p [3,674,7,192,9,92,49,310,61,92,121,2052,126,2370])| 6,5=>(27,122,p [3,140,7,47,9,135,49,162,61,135,107,40,119,135,121,729,123,780,126,931])| 6,6=>(93,600,p [3,281,7,72,9,214,49,558,61,214,107,214,119,214,121,2762,123,5852,126,2176])| 6,7=>(131,844,p [3,1493,7,386,49,786,115,1922,121,3056,123,6370])| 7,4=>(37,24,p [3,8,7,136,9,216,49,691,121,1184,126,1721])| 7,5=>(37,196,p [3,65,7,50,49,248,121,1184,123,2122,126,1062])| 7,6=>(420,2880,p [7,330,49,4410,69,1890,85,1890,115,990,121,11190,123,39540])| 8,4=>(13,24,p [7,40,57,189,121,416,123,208,126,631])| 8,5=>(60,366,p [7,36,9,360,121,1920,123,4320,126,1680])| 9,4=>(1,4,p [121,32,123,100])| _,_=>(0,0,[])
 | 4,4=>Fu 1 (p [3,11,7,4,49,10,53,10,69,4,85,4,121,28])
 | 4,5=>Fu 60 (p [3,1020,7,576,121,576])
 | 4,6=>Fu 1 (p [3,17,7,12])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(6,0,p [3,127,4,160,59,55,61,78,65,3,81,3,107,49,115,55,122,654,125,96,126,401])| 5,7=>(34,342,p [3,1373,4,814,59,187,61,442,65,17,81,17,107,153,115,187,119,716,122,5885,126,623])| 6,5=>(6,11,p [3,24,9,25,65,3,79,22,81,3,95,22,97,10,107,9,115,15,122,606,126,652])| 6,6=>(4,47,p [59,14,61,40,65,2,81,2,107,38,115,42,122,612,123,468,126,292])| 6,7=>(6,146,p [7,6,59,50,61,47,65,3,81,3,107,44,115,50,119,130,122,338,123,1593])| 7,5=>(1,0,L381)| 7,6=>(12,201,p [7,2,34,211,61,168,119,113,122,2090,123,2718])| 8,5=>(1,0,p [122,120,123,120])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(92,0,p [3,1860,4,2700,7,38,59,644,61,598,65,46,81,46,107,552,115,644,125,1397,126,6348])| 5,7=>(60,0,p [3,1548,4,2040,9,120,59,276,61,960,79,12,95,12,107,396,115,396,119,540,122,3000,125,1056,126,3000])| 6,6=>(4,47,p [59,42,61,40,65,2,81,2,107,10,115,42,122,132,123,468,126,292])| 6,7=>(2,45,p [34,19,53,4,61,32,115,4,119,53,122,158,123,542])| 7,6=>(12,201,p [7,2,61,168,119,324,122,650,123,2718])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(56,0,p [3,1716,7,630,61,560,119,1288,125,731,126,1318])| 6,7=>(420,3840,p [3,4800,7,2200,61,210,65,210,81,210,119,5880,122,16480,123,54030])| _,_=>(0,0,[])
 | 5,7=>Fu 24 (p [3,717,7,127,34,336,61,12,65,12,81,12,122,265])
 | 5,8=>Fu 1 (p [3,30,7,10])
 | _,_=>Fu 0 []
private def m_1B1_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,61,0,2,0,2,63,0,0,0,0,4,1,3,120,5,2,3,94,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,4,0,F,59,0,2,0,2,63,4,1,3,120,0,0,0,0,5,2,3,94,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,8,0,F,55,0,2,0,2,63,4,1,3,120,4,2,2,94,0,0,0,0,5,3,2,83,7,3,4,120⟩,
⟨1,0,0,4,16,0,F,47,0,2,0,2,61,4,1,3,120,4,2,2,94,5,3,2,86,0,0,0,0,7,3,4,120⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,120,4,2,2,86,4,3,1,34,7,3,4,120⟩,
⟨1,0,0,3,8,0,T,55,0,2,0,2,91,4,1,3,60,4,2,2,1,0,0,0,0,5,2,3,89,7,2,5,120⟩,
⟨1,0,0,3,16,0,T,47,0,2,0,2,91,4,1,3,60,4,2,2,1,5,2,3,89,0,0,0,0,7,2,5,120⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,14,0,0,0,0,0,0,0,0,4,1,3,57,4,1,3,59,5,1,4,110⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,13,0,0,0,0,3,1,2,58,0,0,0,0,4,1,3,59,5,1,4,110⟩,
⟨2,0,0,2,18,0,F,45,0,1,0,1,14,0,0,0,0,3,1,2,59,4,1,3,57,0,0,0,0,5,1,4,110⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,31,0,0,0,0,3,1,2,62,4,1,3,68,4,1,3,79,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,16,3,1,2,55,0,0,0,0,0,0,0,0,4,1,3,59,5,1,4,110⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,16,3,1,2,56,0,0,0,0,4,1,3,58,0,0,0,0,5,1,4,110⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,20,3,1,2,73,0,0,0,0,4,1,3,68,4,1,3,79,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,16,3,1,2,49,3,1,2,65,0,0,0,0,0,0,0,0,5,1,4,110⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,20,3,1,2,74,3,1,2,67,0,0,0,0,4,1,3,79,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,32,3,1,2,73,3,1,2,67,4,1,3,68,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,71,3,1,2,39,3,1,2,32,5,1,4,98⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,58,0,0,0,0,3,1,2,45,3,1,2,39,5,1,4,98⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,58,3,1,2,48,0,0,0,0,3,1,2,36,5,1,4,98⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,56,3,1,2,48,3,1,2,39,0,0,0,0,5,1,4,98⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,58,3,1,2,55,3,1,2,68,3,1,2,59,0,0,0,0⟩,
⟨1,0,1,5,0,0,F,63,0,2,0,2,63,4,1,3,120,4,2,2,120,5,3,2,94,5,4,1,83,8,4,4,120⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,30,3,0,3,38,4,0,4,52⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,31,0,0,0,0,3,0,3,38,4,0,4,51⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,34,3,0,3,30,0,0,0,0,4,0,4,56⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,38,3,0,3,37,3,0,3,45,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,31,0,0,0,0,0,0,0,0,3,0,3,38,4,0,4,51⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,34,0,0,0,0,3,0,3,31,0,0,0,0,4,0,4,56⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,37,0,0,0,0,3,0,3,38,3,0,3,45,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,33,2,0,2,32,0,0,0,0,0,0,0,0,4,0,4,55⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,37,2,0,2,38,0,0,0,0,3,0,3,45,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,39,2,0,2,41,3,0,3,41,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,23,2,0,2,25,2,0,2,22,4,0,4,51⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,23,0,0,0,0,2,0,2,25,2,0,2,22,4,0,4,51⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,23,2,0,2,26,0,0,0,0,2,0,2,22,4,0,4,50⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,20,2,0,2,28,2,0,2,21,0,0,0,0,4,0,4,51⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,23,2,0,2,32,2,0,2,34,2,0,2,31,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,49,0,0,0,0,3,1,2,62,4,2,2,58,4,2,2,71,6,2,4,120⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,31,3,0,3,38,4,0,4,52⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,28,0,0,0,0,3,0,3,38,4,0,4,54⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,31,3,0,3,33,0,0,0,0,4,0,4,56⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,32,3,0,3,48,3,0,3,40,0,0,0,0⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,23,2,0,2,27,2,0,2,26,4,0,4,44⟩,
⟨1,1,0,3,4,2,F,59,0,1,0,1,26,3,1,2,90,0,0,0,0,4,2,2,58,4,2,2,66,6,2,4,120⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,34,3,0,3,38,4,0,4,48⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,27,0,0,0,0,0,0,0,0,3,0,3,38,4,0,4,56⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,27,0,0,0,0,3,0,3,37,0,0,0,0,4,0,4,56⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,37,0,0,0,0,3,0,3,45,3,0,3,38,0,0,0,0⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,23,0,0,0,0,2,0,2,27,2,0,2,26,4,0,4,44⟩
]
private def m_1B1_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 8,0,0,false=>2| 16,0,0,false=>3| 1,0,0,false=>4| 8,0,0,true=>5| 16,0,0,true=>6| 6,0,0,false=>7| 10,0,0,false=>8| 18,0,0,false=>9| 34,0,0,false=>10| 12,0,0,false=>11| 20,0,0,false=>12| 36,0,0,false=>13| 24,0,0,false=>14| 40,0,0,false=>15| 48,0,0,false=>16| 3,0,0,false=>17| 5,0,0,false=>18| 9,0,0,false=>19| 17,0,0,false=>20| 33,0,0,false=>21| 0,1,0,false=>22| 6,1,0,false=>23| 10,1,0,false=>24| 18,1,0,false=>25| 34,1,0,false=>26| 12,1,0,false=>27| 20,1,0,false=>28| 36,1,0,false=>29| 24,1,0,false=>30| 40,1,0,false=>31| 48,1,0,false=>32| 3,1,0,false=>33| 5,1,0,false=>34| 9,1,0,false=>35| 17,1,0,false=>36| 33,1,0,false=>37| 2,0,1,false=>38| 6,0,1,false=>39| 10,0,1,false=>40| 18,0,1,false=>41| 34,0,1,false=>42| 3,0,1,false=>43| 4,0,2,false=>44| 6,0,2,false=>45| 12,0,2,false=>46| 20,0,2,false=>47| 36,0,2,false=>48| 5,0,2,false=>49| _,_,_,_=>0
private def m_1B1_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>p [3,3,5,7,122,8,125,2]| _=>[]
private def m_1B1_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 0,5,2=>p [79,1,95,1,107,1,115,1,119,1,122,5,123,8,125,2,126,1]| 2,5,3=>L243| 3,5,3=>L395| 3,5,4=>L245| 4,5,3=>L246| 4,5,4=>L247| 5,5,5=>L248| 5,5,8=>L249| _,_,_=>[]
private def m_1B1_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fb fun| 5,3=>(92,0,p [3,654,41,630,79,474,81,474,115,474,119,474,125,455,126,1698])| 5,4=>(420,1410,p [3,4700,9,2380,41,2660,75,380,79,2380,81,2380,115,2380,119,2760,122,6520])| 6,2=>(13,0,p [3,33,125,11,126,527])| 6,3=>(1,0,p [41,23,122,27,126,26])| 6,4=>(1,4,p [9,2,41,17,49,2,79,4,81,2,85,2,97,2,119,4,122,15,123,38])| 7,2=>(24,0,L401)| 7,3=>(1,0,p [41,23,122,27,126,26])| 7,4=>(6,20,p [41,134,122,162,123,240])| 8,2=>(24,0,L401)| 8,3=>(1,0,L403)| 8,4=>(1,3,p [9,2,41,23,122,35,123,36])| 9,2=>(24,0,L401)| 9,3=>(1,0,L403)| 9,4=>(1,2,p [9,10,41,23,122,49,123,24])| 10,2=>(24,0,L401)| 10,3=>(1,0,L403)| 11,2=>(24,0,p [3,33,123,1044])| _,_=>(0,0,[])
 | 0,2=>Fb fun| 5,3=>(2,0,p [3,31,7,8,121,52,125,13])| 5,4=>(1,3,p [3,16,7,2,121,28])| 6,3=>(53,81,p [3,341,7,145,121,1484,126,1719])| 6,4=>(37,171,p [3,352,7,44,121,1036,123,1260])| 7,3=>(68,69,p [3,230,7,184,121,1904,126,2904])| 7,4=>(60,324,p [3,384,7,48,121,1680,123,3024])| 8,3=>(420,0,L413)| 8,4=>(420,1740,p [7,600,9,9600,121,11760,123,19680])| 9,3=>(420,0,L413)| 9,4=>(60,404,p [7,8,9,128,121,1680,123,4832])| 10,3=>(420,0,p [7,1380,121,11760,123,20940])| _,_=>(0,0,[])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [37,66,65,7,69,10,73,7,95,6,122,73])
 | 1,3=>Fb fun| 5,4=>(1260,0,p [3,20860,7,9450,9,5390,37,16310,95,5390,107,5390,115,2870,119,4060,125,13055,126,34370])| 5,5=>(92,0,p [3,1620,4,2500,7,65,9,253,37,1472,95,253,107,253,115,253,119,253,125,1147,126,2369])| 5,6=>(17,108,p [3,367,4,311,5,19,9,69,13,161,37,311,61,22,65,22,69,39,95,47,107,47,115,69,119,69])| 6,4=>(19,45,p [3,150,7,120,37,728,122,1132,126,652])| 6,5=>(31,177,p [3,233,7,144,37,1014,122,1860,123,1370,126,536])| 6,6=>(214,1954,p [3,1031,7,628,37,3762,61,338,65,338,69,338,73,338,123,20130])| 7,4=>(1,5,p [7,5,37,37,122,38,123,50,126,33])| 7,5=>(420,3300,p [7,1500,37,14640,122,14220,123,36600,126,6360])| 7,6=>(175,1357,p [3,63,7,634,37,6082,61,437,65,437,69,437,73,437,123,14890])| 8,4=>(1,0,p [37,62,122,58,126,58])| 8,5=>(420,3300,p [7,1500,37,14640,122,23820,123,42960])| 9,4=>(1,0,p [37,62,122,58,126,58])| _,_=>(0,0,[])
 | 1,4=>Fb fun| 5,5=>(68,0,p [3,1266,7,510,125,489,126,2034])| 5,6=>(93,373,p [3,2043,7,511,13,854,37,838,61,465,65,465,69,279])| 6,5=>(120,498,p [3,2337,7,651,37,240,61,240,65,240,122,3177,126,3960])| 6,6=>(356,1742,p [3,6183,7,1888,37,5446,61,3348,65,3704,69,2636,73,1212,123,4762])| 7,5=>(86,654,p [3,549,7,318,123,6114,126,3354])| 7,6=>(262,1811,p [3,2969,7,1125,37,4097,61,2024,65,2286,69,1929,73,714,123,13544])| 8,5=>(110,978,p [3,207,7,336,123,10650,126,4290])| _,_=>(0,0,[])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,4=>(420,0,p [3,2400,7,840,9,4980,41,4380,61,1980,65,2220,69,2220,73,540,97,1260,107,1500,115,1500,119,4440,122,9000,125,3360,126,19140])| 5,5=>(216,1005,p [3,2648,7,979,9,1890,41,2592,61,1512,65,594,69,864,79,216,81,216,97,648,107,864,115,594,119,1242,122,16603,126,4200])| 5,6=>(420,2380,p [3,7500,4,7280,9,1800,41,4920,61,3780,79,420,81,1680,85,840,95,960,107,1800,115,1800,119,960,122,21940,123,1300])| 6,3=>(6,20,p [3,2,9,194,34,15,65,84,69,84,73,26,119,42,122,96,126,332])| 6,4=>(73,194,p [3,379,7,225,9,584,34,535,41,1394,61,883,65,292,69,292,97,219,115,73,119,244,122,6789,126,2069])| 6,5=>(33,225,p [7,150,9,55,34,288,41,539,61,330,69,33,79,18,81,132,85,99,107,55,115,22,119,55,122,2353,123,2217,126,129])| 6,6=>(24,216,p [7,90,9,57,34,153,41,240,61,129,79,24,91,48,103,9,107,81,115,81,119,90,122,417,123,2160])| 7,3=>(1,0,p [34,13,41,39,122,68,126,55])| 7,4=>(1,0,L444)| 7,5=>(60,384,p [7,294,9,36,34,543,41,1152,61,654,81,294,85,294,107,60,115,60,119,60,122,5298,123,3864])| 7,6=>(114,910,p [7,542,9,268,34,1097,41,1180,61,650,79,114,81,80,85,34,91,194,107,268,115,268,119,40,122,5114,123,9146])| 8,3=>(1,0,L447)| 8,4=>(1,0,L444)| 8,5=>(1,9,p [34,8,41,17,61,10,81,3,85,3,107,2,115,2,119,1,122,95,123,105,127,3])| 9,3=>(1,0,L447)| 9,4=>(1,0,L444)| 10,3=>(1,0,p [34,13,41,39,61,32,122,68,123,23])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(6,0,p [3,62,7,82,9,18,65,18,122,106,125,51,126,228])| 5,5=>(60,0,p [3,688,7,860,41,60,61,60,81,180,116,360,122,3116,125,516,126,1800])| 5,6=>(19,126,p [3,420,4,565,5,107,17,71,41,133,61,133,81,133,85,76,95,57,122,305])| 6,4=>(60,237,p [3,790,7,632,81,180,122,4988,126,2280])| 6,5=>(57,258,p [3,860,7,688,41,57,61,57,81,171,116,342,122,6340,126,1452])| 6,6=>(626,5829,p [3,452,7,6033,41,3885,59,22,61,3885,81,3863,85,1985,95,1878,107,22,115,22,116,497,123,56934])| 7,4=>(60,474,p [7,474,81,180,122,2934,123,4740,126,2280])| 7,5=>(17,125,p [7,184,81,151,85,100,122,1395,123,1250,126,303])| 7,6=>(38,369,p [7,359,41,225,59,10,61,225,81,215,85,101,95,114,107,10,115,10,116,41,122,512,123,3690])| 8,4=>(60,474,p [7,474,122,4830,123,4740,126,2460])| 8,5=>(1260,9380,p [7,13580,41,840,61,840,81,11340,85,7560,122,139440,123,93800,126,20860])| 9,4=>(2,1,p [122,238,123,12,126,232])| _,_=>(0,0,[])
 | 2,4=>Fu 420 (p [7,6090,41,390,61,390,81,8700,85,8700,89,7860,93,390,122,27300])
 | 3,1=>Fu 1 []
 | 3,2=>Fb fun| 5,5=>(13,81,p [3,235,4,166,9,6,61,161,69,125,85,125,115,36,119,169,122,608,126,169])| 5,6=>(17,97,p [3,333,4,209,61,51,65,129,69,5,81,129,85,5,97,5,111,206,115,46,119,238,122,606])| 5,7=>(27,172,p [3,468,4,452,9,25,59,41,61,66,65,66,81,66,91,121,111,230,115,66,119,253,123,291])| 6,3=>(60,144,p [3,240,7,264,53,480,61,576,69,240,85,240,122,1296,126,2664])| 6,4=>(61,171,p [3,162,7,252,9,816,61,766,69,408,85,408,122,3370,126,2692])| 6,5=>(62,307,p [3,147,7,48,53,496,61,1178,69,248,85,248,122,4272,123,2550,126,1556])| 6,6=>(59,504,p [9,210,61,1094,65,158,69,52,81,158,85,52,97,52,115,106,119,210,122,584,123,5470])| 6,7=>(224,1805,p [3,361,7,829,59,512,61,1407,65,256,69,256,81,256,85,256,97,256,119,512,123,18000])| 7,3=>(1,0,L471)| 7,4=>(6,27,p [9,8,61,118,69,4,85,4,119,40,122,298,123,272,126,226])| 7,5=>(24,198,p [34,15,61,357,69,81,85,81,122,1275,123,2295,126,204])| 7,6=>(4,36,p [34,1,59,10,61,66,65,10,81,10,115,10,119,10,122,64,123,402])| 8,3=>(1,0,L471)| 8,4=>(6,38,p [34,2,61,114,69,22,85,22,122,440,123,434,126,120])| 8,5=>(1,6,p [34,4,61,16,122,82,123,94])| 9,3=>(1,0,L471)| 9,4=>(1,0,p [34,4,61,28,122,84,123,58])| 10,3=>(1,0,p [34,4,61,28,122,26,123,58])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,5=>(11,0,p [3,111,7,81,45,23,103,57,125,64,126,371])| 5,6=>(43,192,p [3,683,4,661,7,74,9,301,65,43,69,43,85,86,91,129,103,301,126,734])| 5,7=>(195,792,p [3,3099,4,850,7,1033,9,1036,21,2231,65,195,81,61,103,2279,107,207,119,390])| 6,4=>(1260,3185,p [3,12530,7,6580,45,910,126,53830])| 6,5=>(31,112,p [3,63,7,221,9,520,61,105,69,260,85,260,103,81,123,151,126,1295])| 6,6=>(62,428,p [3,325,7,344,9,279,91,186,103,434,123,3798,126,787])| 6,7=>(162,812,p [3,1398,7,1025,9,1459,65,812,81,650,97,650,103,970,111,324,123,5213])| 7,4=>(31,67,p [3,66,7,224,9,186,53,62,123,224,126,1550])| 7,5=>(23,139,p [7,107,103,65,122,115,123,1454,126,836])| 7,6=>(1260,9800,p [3,2100,7,6440,9,3920,91,3780,103,5320,123,100520,126,19040])| 8,4=>(60,177,p [7,402,9,450,122,300,123,1320,126,2970])| 8,5=>(1260,11200,p [7,420,103,12460,122,6300,123,133560,126,28000])| 9,4=>(2,11,p [122,10,123,132,126,100])| _,_=>(0,0,[])
 | 3,4=>Fu 1 (p [7,9,9,16,53,10,65,18,81,18,97,14,122,9])
 | 3,5=>Fu 1 (p [3,16,7,8])
 | 3,6=>Fu 1 (p [3,16,7,8])
 | 4,1=>Fu 2 (p [34,49,61,68,122,62])
 | 4,2=>Fb fun| 5,5=>(4,21,p [3,49,4,6,9,28,53,36,61,40,65,40,81,40,119,44,122,116,126,110])| 5,6=>(66,456,p [3,1207,4,402,5,694,9,642,53,143,61,418,65,418,69,418,79,33,81,451,85,451,97,451,119,726,122,821])| 5,7=>(80,531,p [3,1751,4,829,5,904,9,200,75,356,79,200,81,200,85,200,91,156,97,200,103,156,111,25,119,737])| 6,3=>(13,6,p [7,36,53,60,122,141,126,899])| 6,4=>(241,846,p [3,2100,7,300,9,3568,61,1784,65,1784,81,1784,122,15136,126,8435])| 6,5=>(62,344,p [3,442,7,14,53,806,61,403,65,403,81,403,122,4470,123,2007,126,1482])| 6,6=>(420,4320,p [7,180,53,60,79,60,95,60,107,60,122,3480,123,51300,126,60])| 6,7=>(2737,22400,p [3,15567,7,2611,9,5365,61,885,65,885,69,885,79,3595,81,885,85,885,95,3595,97,885,107,3595,115,3595,119,5365,123,213639])| 7,3=>(60,48,p [7,156,53,216,122,912,123,264,126,4068])| 7,4=>(1,6,p [122,44,123,72,126,35])| 7,5=>(1,8,p [53,4,81,4,122,55,123,92,126,19])| 7,6=>(60,616,p [7,26,116,12,122,578,123,7340])| 8,3=>(2,3,p [122,24,123,36,126,142])| 8,4=>(1,8,p [30,4,81,4,122,68,123,96,126,19])| 8,5=>(420,2640,p [41,240,53,1920,57,240,122,35100,123,43260])| 9,3=>(2,9,p [122,72,123,108,126,94])| 9,4=>(2,9,p [122,166,123,202])| 10,3=>(1,0,p [122,9,123,83])| _,_=>(0,0,[])
 | 4,3=>Fb fun| 5,5=>(46,0,p [3,449,4,148,7,170,30,207,49,736,57,184,111,414,125,231,126,1012])| 5,6=>(32,127,p [3,486,4,322,9,640,111,547,119,230,126,450])| 5,7=>(100,366,p [3,1557,4,1068,25,1102,49,1600,55,400,111,1255,119,210])| 6,4=>(147,107,p [3,434,7,608,57,882,126,8461])| 6,5=>(420,720,p [7,900,9,5400,49,3000,57,5400,61,3960,65,1440,81,1440,103,2100,126,18900])| 6,6=>(62,366,p [3,263,7,96,9,1240,111,837,123,3674,126,632])| 6,7=>(98,454,p [3,727,7,214,25,794,49,1826,57,134,111,1323,123,3566])| 7,4=>(123,107,p [3,302,7,500,57,738,126,7429])| 7,5=>(1,4,p [7,1,30,13,49,20,121,6,123,46,126,29])| 7,6=>(86,440,p [3,147,7,38,9,2236,69,516,85,516,111,1161,123,4910,126,496])| 8,4=>(39,0,L522)| 8,5=>(13,72,p [7,3,9,260,30,145,111,94,121,78,123,858,126,237])| 9,4=>(39,0,L522)| _,_=>(0,0,[])
 | 4,4=>Fu 68 (p [3,819,7,282,49,1456,69,96,85,96,111,517])
 | 4,5=>Fu 2 (p [3,36,7,17])
 | 4,6=>Fu 1 (p [3,18,7,9])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(60,0,p [3,1248,4,2220,53,720,122,7416,125,786,126,3060])| 5,7=>(48,389,p [3,1437,4,1346,9,576,79,100,95,100,107,148,115,100,122,7884,126,1770])| 6,5=>(4,5,p [3,30,53,10,122,440,126,380])| 6,6=>(6,56,p [4,52,53,72,122,884,123,620,126,364])| 6,7=>(6,94,p [4,34,9,72,122,456,123,1094,126,118])| 7,5=>(1260,1400,p [3,7000,9,2800,97,2800,122,151200,126,126000])| 7,6=>(6,69,p [7,26,53,72,122,962,123,1062])| 8,5=>(1,0,L381)| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(60,0,p [3,1248,4,2220,53,720,122,216,125,786,126,3060])| 5,7=>(24,0,p [3,524,4,1062,9,74,53,214,79,50,95,50,107,74,115,50,122,1062,125,389,126,1274])| 6,6=>(6,56,p [4,52,53,72,122,164,123,620,126,364])| 6,7=>(60,924,p [4,1104,7,48,53,720,122,3144,123,12024])| 7,6=>(2,23,p [4,20,7,2,53,24,122,74,123,252,126,102])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(56,0,p [3,1244,7,518,53,672,125,435,126,1942])| 6,7=>(54,287,p [3,1034,7,356,53,648,122,1998,123,664,126,2754])| _,_=>(0,0,[])
 | 5,7=>Fu 2 (p [3,59,7,13,9,4])
 | 5,8=>Fu 1 (p [3,30,7,7])
 | _,_=>Fu 0 []
private def m_1C_1_rows : List K7TRow := [
⟨1,0,0,4,2,0,F,60,0,0,0,0,0,0,0,0,0,4,0,4,60,5,1,4,60,5,2,3,60,7,3,4,60⟩,
⟨1,0,0,4,4,0,F,58,0,0,0,0,0,4,0,4,60,0,0,0,0,5,1,4,60,5,2,3,60,7,3,4,60⟩,
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,60,4,1,3,60,4,2,2,39,4,3,1,21,7,3,4,60⟩,
⟨1,0,0,3,2,0,T,60,0,0,0,0,0,0,0,0,0,4,0,4,55,5,1,4,60,5,2,3,6,7,2,5,60⟩,
⟨1,0,0,3,4,0,T,58,0,0,0,0,0,4,0,4,54,0,0,0,0,5,1,4,60,5,2,3,6,7,2,5,60⟩,
⟨2,0,0,2,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,39,4,1,3,29,5,1,4,52⟩,
⟨2,0,0,2,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,23,0,0,0,0,4,1,3,45,5,1,4,52⟩,
⟨2,0,0,2,18,0,F,44,0,0,0,0,0,0,0,0,0,3,0,3,28,4,1,3,40,0,0,0,0,5,1,4,52⟩,
⟨2,0,0,2,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,28,4,1,3,46,4,1,3,46,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,50,0,0,0,0,0,3,0,3,23,0,0,0,0,0,0,0,0,4,1,3,45,5,1,4,52⟩,
⟨2,0,0,2,20,0,F,42,0,0,0,0,0,3,0,3,27,0,0,0,0,4,1,3,41,0,0,0,0,5,1,4,52⟩,
⟨2,0,0,2,36,0,F,26,0,0,0,0,0,3,0,3,28,0,0,0,0,4,1,3,46,4,1,3,46,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,38,0,0,0,0,0,3,0,3,41,3,1,2,27,0,0,0,0,0,0,0,0,5,1,4,52⟩,
⟨2,0,0,2,40,0,F,22,0,0,0,0,0,3,0,3,45,3,1,2,29,0,0,0,0,4,1,3,46,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,14,0,0,0,0,0,3,0,3,45,3,1,2,29,4,1,3,46,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,36,3,1,2,20,3,1,2,23,5,1,4,41⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,36,0,0,0,0,3,1,2,20,3,1,2,23,5,1,4,41⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,37,3,1,2,23,0,0,0,0,3,1,2,19,5,1,4,41⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,36,3,1,2,23,3,1,2,20,0,0,0,0,5,1,4,41⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,40,3,1,2,25,3,1,2,31,3,1,2,24,0,0,0,0⟩,
⟨1,0,1,5,0,0,F,63,0,2,0,2,60,4,1,3,58,4,2,2,59,5,3,2,42,5,4,1,21,8,4,4,60⟩,
⟨2,0,1,3,2,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,44,4,1,3,46,4,2,2,30,6,2,4,60⟩,
⟨2,0,1,3,4,0,F,58,0,0,0,0,0,3,0,3,44,0,0,0,0,4,1,3,46,4,2,2,30,6,2,4,60⟩,
⟨2,0,1,3,8,0,F,54,0,0,0,0,0,3,0,3,49,3,1,2,41,0,0,0,0,4,2,2,30,6,2,4,60⟩,
⟨2,0,1,3,16,0,F,46,0,0,0,0,0,3,0,3,50,3,1,2,43,4,2,2,28,0,0,0,0,6,2,4,60⟩,
⟨2,0,1,3,32,0,F,30,0,0,0,0,0,3,0,3,53,3,1,2,45,4,2,2,40,4,2,2,42,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,45,3,1,2,39,3,2,1,26,3,2,1,11,6,2,4,60⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,17,3,0,3,21,4,0,4,23⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,7,0,0,0,0,3,0,3,25,4,0,4,29⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,7,3,0,3,22,0,0,0,0,4,0,4,32⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,9,3,0,3,24,3,0,3,28,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,13,0,0,0,0,0,0,0,0,3,0,3,21,4,0,4,26⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,18,0,0,0,0,4,0,4,29⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,23,3,0,3,24,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,13,2,0,2,15,0,0,0,0,0,0,0,0,4,0,4,32⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,13,2,0,2,19,0,0,0,0,3,0,3,28,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,13,2,0,2,19,3,0,3,28,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,7,2,0,2,14,2,0,2,17,4,0,4,23⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,11,0,0,0,0,2,0,2,11,2,0,2,15,4,0,4,23⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,11,2,0,2,12,0,0,0,0,2,0,2,14,4,0,4,23⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,11,2,0,2,12,2,0,2,14,0,0,0,0,4,0,4,23⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,13,2,0,2,16,2,0,2,14,2,0,2,17,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,36,4,1,3,55,4,2,2,29,6,2,4,60⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,17,3,0,3,21,4,0,4,23⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,6,0,0,0,0,3,0,3,23,4,0,4,31⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,6,3,0,3,23,0,0,0,0,4,0,4,31⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,8,3,0,3,28,3,0,3,24,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,23,3,1,2,21,3,1,2,24,5,1,4,52⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,6,2,0,2,14,2,0,2,17,4,0,4,23⟩,
⟨1,1,0,3,4,2,F,58,0,0,0,0,0,3,0,3,36,0,0,0,0,4,1,3,55,4,2,2,29,6,2,4,60⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,17,3,0,3,21,4,0,4,23⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,11,0,0,0,0,0,0,0,0,3,0,3,21,4,0,4,28⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,17,0,0,0,0,4,0,4,30⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,22,3,0,3,25,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,23,0,0,0,0,3,1,2,21,3,1,2,24,5,1,4,52⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,11,0,0,0,0,2,0,2,14,2,0,2,12,4,0,4,23⟩
]
private def m_1C_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 2,0,0,false=>0| 4,0,0,false=>1| 1,0,0,false=>2| 2,0,0,true=>3| 4,0,0,true=>4| 6,0,0,false=>5| 10,0,0,false=>6| 18,0,0,false=>7| 34,0,0,false=>8| 12,0,0,false=>9| 20,0,0,false=>10| 36,0,0,false=>11| 24,0,0,false=>12| 40,0,0,false=>13| 48,0,0,false=>14| 3,0,0,false=>15| 5,0,0,false=>16| 9,0,0,false=>17| 17,0,0,false=>18| 33,0,0,false=>19| 0,1,0,false=>20| 2,1,0,false=>21| 4,1,0,false=>22| 8,1,0,false=>23| 16,1,0,false=>24| 32,1,0,false=>25| 1,1,0,false=>26| 6,1,0,false=>27| 10,1,0,false=>28| 18,1,0,false=>29| 34,1,0,false=>30| 12,1,0,false=>31| 20,1,0,false=>32| 36,1,0,false=>33| 24,1,0,false=>34| 40,1,0,false=>35| 48,1,0,false=>36| 3,1,0,false=>37| 5,1,0,false=>38| 9,1,0,false=>39| 17,1,0,false=>40| 33,1,0,false=>41| 2,0,1,false=>42| 6,0,1,false=>43| 10,0,1,false=>44| 18,0,1,false=>45| 34,0,1,false=>46| 2,1,1,false=>47| 3,0,1,false=>48| 4,0,2,false=>49| 6,0,2,false=>50| 12,0,2,false=>51| 20,0,2,false=>52| 36,0,2,false=>53| 4,1,2,false=>54| 5,0,2,false=>55| _,_,_,_=>0
private def m_1C_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L112| _=>[]
private def m_1C_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 2,5,3=>L243| 3,5,3=>L395| 3,5,4=>L245| 4,5,2=>p [9,5,61,2,65,2,73,1,81,3,119,4,122,9,125,2,126,5]| 4,5,3=>L544| 4,5,4=>L247| 5,5,5=>L248| 5,5,8=>L249| _,_,_=>[]
private def m_1C_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 (p [7,4,34,22])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [3,4,37,1,79,4,107,6])
 | 1,3=>Fb fun| 5,4=>(2,0,p [9,4,34,12,55,4,61,8,81,2,85,2,107,2,125,1,126,76])| 5,5=>(129,331,p [3,1003,4,1149,37,516,41,301,59,215,61,645,95,215,97,301,107,215,115,86,122,4439,126,2502])| 5,6=>(52,219,p [3,730,4,862,37,249,41,78,59,69,61,208,65,67,69,67,79,6,95,6,107,147,115,121,119,32,122,905])| 6,4=>(1,0,L550)| 6,5=>(4,14,p [4,3,37,7,41,13,59,7,61,11,75,5,95,7,107,11,115,7,122,100,123,140,126,99])| 6,6=>(232,1261,p [7,820,37,1084,59,550,61,1206,65,424,69,424,75,222,95,550,107,282,115,50,123,12610])| 7,4=>(1,0,L550)| 7,5=>(1260,5390,p [37,2205,41,4095,59,2205,61,3465,75,1575,95,2205,107,3465,115,2205,122,39340,123,56805,126,26285])| 7,6=>(31,163,p [7,110,37,147,59,75,61,173,65,67,69,67,75,26,95,75,107,31,122,376,123,1630])| 8,4=>(1,0,p [34,8,41,4,61,2,75,3,122,4,126,36])| 8,5=>(1,0,p [30,3,34,8,37,4,41,1,61,1,122,40,123,39,127,3])| 9,4=>(1,0,p [34,8,61,6,75,3,122,4,123,36])| _,_=>(0,0,[])
 | 1,4=>Fb fun| 5,5=>(136,0,p [3,728,7,918,37,1088,61,680,65,544,69,408,95,544,125,469,126,882])| 5,6=>(24,57,p [3,203,7,162,37,192,61,120,65,96,69,72,79,96])| 6,5=>(76,191,p [3,288,7,278,37,494,59,114,61,494,65,304,69,228,95,190,122,456,123,1046,126,988])| 6,6=>(102,245,p [3,217,7,566,37,991,61,685,65,583,69,481,73,175,95,233,123,1799])| 7,5=>(420,1230,p [7,1800,37,3360,61,3360,65,1680,69,1260,95,420,122,2520,123,12300,126,4320])| 7,6=>(300,692,p [3,51,7,1454,37,2927,61,2927,65,1954,69,1654,73,754,123,6767])| 8,5=>(2,9,p [37,14,59,2,61,12,65,8,69,6,95,6,122,14,123,130])| _,_=>(0,0,[])
 | 2,1=>Fu 1 []
 | 2,2=>Fb fun| 5,4=>(60,0,p [3,72,9,12,30,54,34,708,37,120,41,114,61,1074,65,6,69,6,95,60,107,126,115,60,125,57,126,372])| 5,5=>(26,0,p [3,28,34,284,37,62,41,62,59,3,61,494,79,3,95,29,97,20,107,45,115,32,122,142,125,26,126,156])| 5,6=>(6,12,p [3,40,5,17,7,1,9,3,34,7,37,9,41,12,59,12,61,99,79,9,95,15,107,24,115,12])| 6,3=>(60,0,L568)| 6,4=>(1,0,L569)| 6,5=>(420,300,p [34,5700,37,1200,41,480,61,6960,75,360,91,360,95,420,107,480,115,120,122,3000,123,3000,126,1920])| 6,6=>(37,42,p [34,415,37,73,41,122,55,1,59,4,61,639,75,22,79,4,81,48,85,48,95,41,107,77,115,3,123,420])| 7,3=>(60,0,L568)| 7,4=>(1,0,L569)| 7,5=>(24,21,p [34,318,37,72,41,24,61,390,75,21,91,24,95,39,107,24,115,3,122,213,123,225,126,87])| 7,6=>(2,2,p [34,23,37,4,41,7,61,35,75,1,81,3,85,3,95,2,107,4,122,6,123,20])| 8,3=>(60,0,L574)| 8,4=>(1,0,L569)| 8,5=>(1,0,p [34,15,41,4,61,18,75,1,115,1,122,10,123,10,127,4])| 9,3=>(60,0,L574)| 9,4=>(1,0,p [34,16,37,4,61,16,91,2,122,4,123,7])| 10,3=>(60,0,p [7,18,30,120,34,942,41,240,79,18,126,1326])| _,_=>(0,0,[])
 | 2,3=>Fb fun| 5,4=>(6,0,p [3,44,7,34,59,16,79,10,107,16,115,16,122,6,125,33,126,114])| 5,5=>(60,0,p [3,432,7,360,59,180,79,180,81,240,85,60,95,120,115,180,122,1164,125,324,126,780])| 5,6=>(57,216,p [3,720,4,891,59,346,79,208,81,175,85,122,95,183,115,53,122,14])| 6,4=>(19,50,p [3,150,7,68,59,76,65,19,69,19,97,19,107,38,115,19,119,19,122,760,123,31,126,380])| 6,5=>(420,1320,p [3,2400,7,1680,59,2370,61,2040,79,690,81,2670,85,1830,119,990,122,17040,123,6000,126,1620])| 6,6=>(188,936,p [3,587,7,692,59,748,61,425,79,748,81,801,85,147,95,429,115,278,119,49,123,7599])| 7,4=>(37,117,p [7,107,59,20,61,17,65,10,69,10,81,128,85,54,97,10,122,1150,123,1160,126,871])| 7,5=>(420,1710,p [7,1140,59,1140,61,3810,81,3360,85,2520,89,540,95,1080,119,1140,122,11700,123,17100,126,150])| 7,6=>(120,642,p [7,412,59,729,61,542,79,229,81,489,85,27,115,222,119,9,123,6420])| 8,4=>(1260,6090,p [59,1820,61,1260,81,3220,85,700,107,1820,115,1820,122,45080,123,69440,126,25340])| 8,5=>(11,52,p [7,20,59,88,61,88,81,69,85,47,122,456,123,584])| 9,4=>(1,0,p [61,16,122,44,123,44])| _,_=>(0,0,[])
 | 2,4=>Fb fun| 5,5=>(34,0,p [3,282,7,238,41,170,59,34,61,34,81,102,85,68,95,68,125,131,126,18])| 5,6=>(24,57,p [3,264,7,141,41,45,81,48,95,180,116,48])| 6,5=>(79,168,p [3,560,7,390,41,195,59,242,61,195,81,432,85,274,119,116,122,75,126,711])| 6,6=>(4,9,p [3,30,7,23,41,21,59,2,61,16,79,2,81,24,85,16,89,8,95,12])| 7,5=>(420,1180,p [3,70,7,1930,41,420,61,420,81,1680,85,840,123,11590,126,7390])| 7,6=>(181,434,p [3,291,7,869,41,878,61,1312,81,1421,85,1059,89,697,123,3467])| 8,5=>(60,168,p [7,276,41,408,61,408,81,600,85,480,122,300,123,1680])| _,_=>(0,0,[])
 | 3,1=>Fu 13 (p [7,8,34,314])
 | 3,2=>Fb fun| 5,5=>(60,0,p [3,126,59,360,61,330,69,330,79,60,85,330,95,60,115,60,122,162,125,177,126,1200])| 5,6=>(189,372,p [3,1009,4,482,59,893,61,269,65,1117,69,693,79,189,81,1117,85,693,95,613,97,693,107,189,115,189,122,1286])| 5,7=>(57,136,p [3,411,4,32,5,364,7,58,59,57,61,127,65,127,69,127,79,57,81,127,85,127,95,57,97,127,103,246,107,57,115,57])| 6,3=>(316,19,p [3,42,7,40,34,474,61,5782,69,64,85,64,126,6162])| 6,4=>(24,21,p [9,66,59,42,61,228,69,144,85,144,122,60,126,504])| 6,5=>(91,60,p [9,97,34,28,59,120,61,1046,69,503,85,503,116,86,122,2097,126,1737])| 6,6=>(1260,3360,p [59,6440,61,2100,65,8540,69,3220,79,280,81,8540,85,3220,95,1120,97,3220,107,1400,116,5460,122,280,123,30380])| 6,7=>(181,444,p [3,441,7,124,59,1081,61,514,65,514,69,514,81,514,85,514,95,451,97,514,103,449,107,360,116,181,123,2603])| 7,3=>(244,19,p [3,18,7,28,34,366,61,4378,69,136,85,136,126,4758])| 7,4=>(11,6,p [34,10,59,13,61,125,69,60,85,60,116,12,122,137,126,208])| 7,5=>(24,39,p [59,78,61,234,69,105,85,105,107,24,116,78,122,597,123,285,126,363])| 7,6=>(6,16,p [59,26,61,15,65,41,69,10,79,1,81,41,85,10,95,1,97,15,107,6,115,5,116,31,122,49,123,150])| 8,3=>(2,0,p [34,3,61,38,126,40])| 8,4=>(2,0,p [34,3,61,38,122,40,126,40])| 8,5=>(2,11,p [59,3,61,5,91,17,107,19,115,2,116,5,122,73,123,127,127,10])| 9,3=>(2,0,p [34,3,61,38,126,40])| 9,4=>(2,0,p [34,3,61,38,122,40,123,40])| 10,3=>(2,0,p [34,3,126,78])| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,5=>(2,0,p [3,4,9,46,57,4,61,10,69,10,85,10,119,4,122,42,125,7,126,48])| 5,6=>(19,42,p [3,197,4,15,9,285,103,95,119,95,122,1070,126,182])| 5,7=>(6,28,p [3,36,4,8,9,36,21,6,45,54,79,6,95,6,103,30,115,6,119,36,122,58,123,202])| 6,4=>(24,0,p [9,360,109,162,122,798,125,27,126,852])| 6,5=>(37,51,p [3,92,9,794,57,139,61,50,69,189,85,189,122,2137,126,851])| 6,6=>(1,6,p [9,15,95,1,103,3,119,3,122,22,123,68,126,2])| 6,7=>(420,2180,p [3,20,9,600,45,5620,103,600,119,600,123,25520])| 7,4=>(1,0,p [9,16,122,40,126,39])| 7,5=>(6,16,p [9,90,57,22,122,362,123,192,126,122])| 7,6=>(1,5,p [9,17,65,2,81,2,97,2,118,1,119,1,122,32,123,59])| 8,4=>(1,0,p [45,16,122,40,126,39])| 8,5=>(1,4,p [9,14,49,1,57,1,122,63,123,48,126,15])| 9,4=>(1,0,p [45,16,122,40,123,39])| _,_=>(0,0,[])
 | 3,4=>Fb fun| 5,5=>(136,0,p [3,976,7,170,9,2040,125,379,126,2294])| 5,6=>(6,0,p [3,52,4,30,9,90,95,2,103,20,119,20,125,26,126,84])| 5,7=>(60,168,p [3,684,4,180,9,300,21,504,45,600,95,168,103,300,119,300])| 6,5=>(2,5,p [3,6,9,38,61,2,69,4,85,4,123,38,126,36])| 6,6=>(6,26,p [3,2,9,112,65,22,85,22,122,22,123,286,126,58])| 6,7=>(22,60,p [3,91,9,7,45,420,65,97,81,97,97,97,115,6,118,13,119,7,123,525])| 7,5=>(6,16,p [9,112,122,2,123,192,126,122])| 7,6=>(420,1800,p [9,8040,65,1560,81,1560,97,1740,122,1500,123,21600,126,960])| 8,5=>(1,4,p [45,15,53,1,122,3,123,63])| _,_=>(0,0,[])
 | 3,5=>Fu 24 (p [3,97,7,30,9,368,57,209,65,73,81,73,97,282])
 | 3,6=>Fu 43 (p [3,591,7,68,9,1])
 | 4,1=>Fb fun| 5,5=>(451,168,p [3,1384,7,1455,61,23,107,23,115,23,119,23,125,618])| 5,6=>(214,114,p [3,660,7,654,34,57,125,210])| 5,7=>(119,117,p [3,390,7,312,34,21])| 6,2=>(46,27,p [3,90,7,72,126,426])| 6,3=>(508,363,p [3,642,7,684,61,1704,65,1704,81,1704,126,1704])| 6,4=>(388,237,p [3,222,7,348,61,1704,65,1704,81,1704,126,1704])| 6,5=>(60,63,p [3,210,7,168,122,852])| 6,6=>(158,168,p [3,560,7,385,59,42,61,42,107,42,115,42,119,42,122,1657])| 6,7=>(44,60,p [3,93,7,84,59,15,61,15,107,15,115,15,119,15,123,321])| 7,2=>(64,27,p [3,90,7,72,126,804])| 7,3=>(652,363,p [3,138,7,432,61,3216,65,3216,81,3216,126,3216])| 7,4=>(19,3,p [7,3,61,309,65,30,81,30,122,60,126,30])| 7,5=>(6,2,p [7,2,61,106,122,20,123,20])| 7,6=>(89,24,p [7,15,59,6,61,1641,107,6,115,6,119,6,122,204,123,240])| 8,2=>(11,0,L653)| 8,3=>(1,0,p [61,18,122,3,126,3])| 8,4=>(2,1,p [61,34,122,8,123,12])| 8,5=>(2,1,p [61,34,122,8,123,12])| 9,2=>(11,0,L653)| 9,3=>(1,0,p [61,18,122,3,126,3])| 9,4=>(2,3,p [61,18,122,24,123,36])| 10,2=>(11,0,L653)| 10,3=>(1,0,p [122,3,126,21])| 11,2=>(11,0,L653)| _,_=>(0,0,[])
 | 4,2=>Fb fun| 5,5=>(1260,0,p [3,196,7,980,9,5880,65,2940,79,2940,81,2940,95,2940,116,9240,122,15092,125,2352,126,31920])| 5,6=>(95,293,p [3,945,4,277,59,149,65,95,79,600,81,95,95,600,97,285,107,505,115,149,122,1329,126,451])| 5,7=>(420,1365,p [3,4480,4,225,5,2630,7,310,59,1175,65,210,69,210,79,1385,81,210,85,210,95,1385,97,1470,107,1175,115,1175])| 6,3=>(60,0,L661)| 6,4=>(26,15,p [9,100,59,26,61,20,65,50,79,30,81,50,95,30,116,212,126,694])| 6,5=>(23,18,p [9,120,59,23,61,24,65,60,79,36,81,60,95,36,116,156,122,513,126,595])| 6,6=>(4,17,p [3,7,59,21,69,4,79,13,85,4,95,21,97,20,107,7,115,6,116,21,123,149])| 6,7=>(148,510,p [3,681,7,101,59,525,65,74,69,74,79,524,81,74,85,74,95,524,97,477,107,450,115,450,116,701,123,2983])| 7,3=>(60,0,L661)| 7,4=>(1,0,p [59,1,116,12,122,10,126,29])| 7,5=>(17,13,p [9,89,59,14,65,17,79,23,81,17,95,23,107,6,116,164,122,519,123,70,126,395])| 7,6=>(24,117,p [9,27,30,20,59,104,69,4,79,83,85,4,95,131,97,100,107,40,115,36,116,128,123,1150])| 8,3=>(60,0,L661)| 8,4=>(1,0,p [9,5,59,1,116,12,122,10,126,24])| 8,5=>(1,5,p [59,3,115,8,116,12,122,39,123,60,127,1])| 9,3=>(60,0,L661)| 9,4=>(1,0,p [9,5,59,1,116,12,122,10,123,24])| 10,3=>(60,0,L661)| _,_=>(0,0,[])
 | 4,3=>Fb fun| 5,5=>(60,0,p [3,84,7,420,9,420,57,60,122,2268,125,168,126,1440])| 5,6=>(19,45,p [3,150,4,240,30,19,49,247,122,894,126,233])| 5,7=>(24,126,p [3,57,4,279,9,267,25,30,95,3,107,27,111,24,123,1089])| 6,4=>(150,193,p [7,938,9,1540,65,50,81,50,101,340,122,4202,126,4090])| 6,5=>(1260,1988,p [3,1288,7,8036,9,10808,101,364,122,68040,123,4844,126,30240])| 6,6=>(4,15,p [7,15,30,4,49,52,122,159,123,150,126,38])| 6,7=>(11,53,p [4,106,9,155,25,13,30,2,37,9,85,9,97,6,103,3,123,530])| 7,4=>(60,114,p [7,354,9,480,122,2334,123,660,126,1500])| 7,5=>(60,148,p [7,248,9,848,122,3240,123,1280,126,1072])| 7,6=>(2,7,p [7,7,49,30,122,97,123,70,126,20])| 8,4=>(60,118,p [7,348,9,380,45,20,49,20,57,60,122,3240,123,720,126,1480])| 8,5=>(11,37,p [7,6,49,202,122,594,123,432,126,150])| 9,4=>(1,3,p [45,2,122,54,123,70])| _,_=>(0,0,[])
 | 4,4=>Fu 6 (p [3,20,7,22,9,84,57,66,97,42,122,268])
 | 4,5=>Fu 11 (p [3,52,7,71,9,77,57,60,97,31])
 | 4,6=>Fu 2 (p [3,17,7,14])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(6,0,p [3,46,4,100,9,66,79,14,95,14,107,20,115,66,122,192,125,51,126,212])| 5,7=>(1,5,p [3,13,4,10,9,11,79,4,95,4,107,11,115,5,122,63,126,27])| 6,5=>(6,8,p [9,40,61,8,65,8,69,8,79,16,81,8,85,8,95,16,97,24,122,216,126,328])| 6,6=>(60,264,p [4,48,9,384,57,192,79,288,107,384,115,384,122,4176,123,2064,126,2544])| 6,7=>(420,5016,p [7,552,9,4620,79,1308,95,1308,107,4584,115,1212,119,4584,122,7932,123,50676])| 7,5=>(1,0,L104)| 7,6=>(1,9,p [9,10,107,1,115,10,119,7,122,88,123,97,126,17])| 8,5=>(1,0,p [122,60,123,60])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(61,0,p [3,470,7,260,9,446,79,154,95,154,107,180,115,446,125,399,126,2132])| 5,7=>(1,0,p [3,8,4,4,7,4,9,11,79,4,95,4,107,10,115,2,122,19,125,8,126,33])| 6,6=>(60,264,p [4,48,9,576,95,480,115,576,122,576,123,2064,126,2544])| 6,7=>(4,39,p [9,44,107,33,115,8,119,37,122,124,123,427,126,49])| 7,6=>(1,9,p [9,10,107,1,115,1,119,16,122,28,123,114])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(85,0,p [3,1292,7,512,9,856,115,417,119,1119,125,462])| 6,7=>(420,1530,p [3,4800,7,1500,9,4620,79,420,95,420,115,3120,119,4020,122,9060,123,10560])| _,_=>(0,0,[])
 | 5,7=>Fu 6 (p [3,90,7,14,119,48,122,2])
 | 5,8=>Fu 1 (p [3,20])
 | _,_=>Fu 0 []
private def m_2_1_rows : List K7TRow := [
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,60,4,1,3,60,4,2,2,40,4,3,1,20,7,3,4,60⟩,
⟨2,0,0,2,6,0,F,57,0,1,0,1,7,0,0,0,0,0,0,0,0,4,1,3,33,4,1,3,29,5,1,4,51⟩,
⟨2,0,0,2,10,0,F,53,0,1,0,1,7,0,0,0,0,3,1,2,29,0,0,0,0,4,1,3,33,5,1,4,51⟩,
⟨2,0,0,2,18,0,F,45,0,1,0,1,7,0,0,0,0,3,1,2,26,4,1,3,36,0,0,0,0,5,1,4,51⟩,
⟨2,0,0,2,34,0,F,29,0,1,0,1,10,0,0,0,0,3,1,2,31,4,1,3,46,4,1,3,33,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,51,0,1,0,1,10,3,1,2,26,0,0,0,0,0,0,0,0,4,1,3,33,5,1,4,51⟩,
⟨2,0,0,2,20,0,F,43,0,1,0,1,9,3,1,2,23,0,0,0,0,4,1,3,37,0,0,0,0,5,1,4,51⟩,
⟨2,0,0,2,36,0,F,27,0,1,0,1,8,3,1,2,33,0,0,0,0,4,1,3,46,4,1,3,33,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,39,0,1,0,1,9,3,1,2,26,3,1,2,34,0,0,0,0,0,0,0,0,5,1,4,51⟩,
⟨2,0,0,2,40,0,F,23,0,1,0,1,13,3,1,2,35,3,1,2,39,0,0,0,0,4,1,3,33,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,15,0,1,0,1,7,3,1,2,33,3,1,2,36,4,1,3,44,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,42,3,1,2,13,3,1,2,14,5,1,4,51⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,26,0,0,0,0,3,1,2,27,3,1,2,17,5,1,4,51⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,28,3,1,2,34,0,0,0,0,3,1,2,7,5,1,4,51⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,26,3,1,2,31,3,1,2,13,0,0,0,0,5,1,4,51⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,35,3,1,2,36,3,1,2,33,3,1,2,17,0,0,0,0⟩,
⟨1,0,1,4,0,0,T,63,0,2,0,2,60,4,1,3,60,4,2,2,2,5,3,2,0,5,3,2,58,8,3,5,60⟩,
⟨2,0,1,3,2,0,F,61,0,1,0,1,60,0,0,0,0,3,1,2,60,4,2,2,60,4,2,2,0,6,2,4,60⟩,
⟨2,0,1,3,4,0,F,59,0,1,0,1,60,3,1,2,60,0,0,0,0,4,2,2,60,4,2,2,0,6,2,4,60⟩,
⟨2,0,1,3,8,0,F,55,0,1,0,1,60,3,1,2,60,3,2,1,60,0,0,0,0,4,2,2,0,6,2,4,60⟩,
⟨2,0,1,3,16,0,F,47,0,1,0,1,60,3,1,2,60,3,2,1,60,4,2,2,0,0,0,0,0,6,2,4,60⟩,
⟨2,0,1,3,32,0,F,31,0,1,0,1,60,3,1,2,60,3,2,1,60,4,2,2,60,4,2,2,0,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,60,3,1,2,60,3,2,1,60,3,2,1,0,6,2,4,60⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,15,3,0,3,11,4,0,4,34⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,13,4,0,4,34⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,11,3,0,3,15,0,0,0,0,4,0,4,34⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,15,3,0,3,24,3,0,3,21,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,13,0,0,0,0,0,0,0,0,3,0,3,13,4,0,4,34⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,11,0,0,0,0,3,0,3,15,0,0,0,0,4,0,4,34⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,15,0,0,0,0,3,0,3,24,3,0,3,21,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,13,2,0,2,13,0,0,0,0,0,0,0,0,4,0,4,34⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,19,2,0,2,18,0,0,0,0,3,0,3,23,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,19,2,0,2,17,3,0,3,24,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,10,2,0,2,8,2,0,2,8,4,0,4,34⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,10,0,0,0,0,2,0,2,13,2,0,2,3,4,0,4,34⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,11,2,0,2,12,0,0,0,0,2,0,2,3,4,0,4,34⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,10,2,0,2,13,2,0,2,3,0,0,0,0,4,0,4,34⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,19,2,0,2,20,2,0,2,13,2,0,2,8,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,61,0,1,0,1,20,0,0,0,0,3,1,2,40,4,2,2,40,4,2,2,20,6,2,4,60⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,15,3,0,3,11,4,0,4,34⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,13,0,0,0,0,3,0,3,13,4,0,4,34⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,11,3,0,3,15,0,0,0,0,4,0,4,34⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,25,3,0,3,22,3,0,3,13,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,60,3,1,2,60,3,1,2,0,5,1,4,60⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,15,2,0,2,6,2,0,2,5,4,0,4,34⟩,
⟨1,1,0,3,4,2,F,59,0,1,0,1,20,3,1,2,40,0,0,0,0,4,2,2,40,4,2,2,20,6,2,4,60⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,15,3,0,3,11,4,0,4,34⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,13,0,0,0,0,0,0,0,0,3,0,3,13,4,0,4,34⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,11,0,0,0,0,3,0,3,15,0,0,0,0,4,0,4,34⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,22,0,0,0,0,3,0,3,25,3,0,3,13,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,60,0,0,0,0,3,1,2,60,3,1,2,0,5,1,4,60⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,10,0,0,0,0,2,0,2,13,2,0,2,3,4,0,4,34⟩
]
private def m_2_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 1,0,0,false=>0| 6,0,0,false=>1| 10,0,0,false=>2| 18,0,0,false=>3| 34,0,0,false=>4| 12,0,0,false=>5| 20,0,0,false=>6| 36,0,0,false=>7| 24,0,0,false=>8| 40,0,0,false=>9| 48,0,0,false=>10| 3,0,0,false=>11| 5,0,0,false=>12| 9,0,0,false=>13| 17,0,0,false=>14| 33,0,0,false=>15| 0,1,0,true=>16| 2,1,0,false=>17| 4,1,0,false=>18| 8,1,0,false=>19| 16,1,0,false=>20| 32,1,0,false=>21| 1,1,0,false=>22| 6,1,0,false=>23| 10,1,0,false=>24| 18,1,0,false=>25| 34,1,0,false=>26| 12,1,0,false=>27| 20,1,0,false=>28| 36,1,0,false=>29| 24,1,0,false=>30| 40,1,0,false=>31| 48,1,0,false=>32| 3,1,0,false=>33| 5,1,0,false=>34| 9,1,0,false=>35| 17,1,0,false=>36| 33,1,0,false=>37| 2,0,1,false=>38| 6,0,1,false=>39| 10,0,1,false=>40| 18,0,1,false=>41| 34,0,1,false=>42| 2,1,1,false=>43| 3,0,1,false=>44| 4,0,2,false=>45| 6,0,2,false=>46| 12,0,2,false=>47| 20,0,2,false=>48| 36,0,2,false=>49| 4,1,2,false=>50| 5,0,2,false=>51| _,_,_,_=>0
private def m_2_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L3| 5=>p [59,1,79,1,95,1,107,1,115,1,119,1,122,10,123,8,125,2]| _=>[]
private def m_2_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 1,6,6=>L5| 1,7,6=>L5| 2,6,6=>L6| 2,7,6=>L6| _,_,_=>[]
private def m_2_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 (p [9,20,34,40,122,100])
 | 0,2=>Fu 1 (p [9,20,34,40,122,40])
 | 1,1=>Fu 1 []
 | 1,2=>Fu 1 (p [37,30,59,16,65,5,69,5,79,4,95,5,122,60])
 | 1,3=>Fb fun| 6,4=>(1,0,L708)| 6,5=>(6,12,p [34,126,37,54,59,10,61,36,65,42,69,52,95,4,107,10,119,10,122,226,123,120,126,44])| 7,4=>(1,0,L708)| 7,5=>(6,14,p [34,162,37,56,61,40,65,42,69,54,122,272,123,168,126,4])| 8,4=>(1,0,L708)| 8,5=>(2,7,p [34,61,37,21,61,18,65,14,69,18,122,114,123,84,127,15])| 9,4=>(1,0,p [34,20,122,20,123,40])| _,_=>(0,0,[])
 | 1,4=>Fu 4 (p [34,35,37,2,59,32,61,69,65,69,69,69,73,33,122,104])
 | 2,1=>Fu 1 (p [59,60,122,60])
 | 2,2=>Fb fun| 6,3=>(1,0,L715)| 6,4=>(6,0,p [9,4,34,124,79,2,97,4,122,478,125,1,126,234])| 6,5=>(60,174,p [34,1254,41,300,59,120,61,408,81,120,85,300,107,120,115,108,119,120,122,5838,123,1740,126,810])| 7,3=>(1,0,L715)| 7,4=>(1,0,p [34,22,41,2,85,2,122,82,126,36])| 7,5=>(22,81,p [34,467,41,110,59,54,61,184,81,44,85,110,107,54,115,54,119,54,122,2251,123,810,126,211])| 8,3=>(1,0,L715)| 8,4=>(1,0,p [34,22,41,2,122,82,126,38])| 8,5=>(2,9,p [34,67,41,10,61,20,81,4,85,10,122,239,123,108,127,7])| 9,3=>(1,0,L715)| 9,4=>(1,0,p [34,22,41,2,122,82,123,38])| 10,3=>(1,0,L715)| _,_=>(0,0,[])
 | 2,3=>Fb fun| 6,4=>(46,9,p [3,30,34,20,59,16,81,2,85,2,107,16,115,16,119,16,122,2772,126,2672])| 6,5=>(17,41,p [3,104,34,82,59,120,61,79,81,89,85,85,107,31,115,35,119,120,122,1456,123,98,126,417])| 7,4=>(420,90,p [34,300,59,60,81,120,85,120,107,60,115,60,119,60,122,25200,123,900,126,24420])| 7,5=>(1,0,p [34,18,61,18,81,13,85,13,122,94,126,16])| 8,4=>(1,0,p [34,2,61,2,81,2,122,62,126,56])| 8,5=>(1,0,p [34,18,61,18,81,10,85,16,122,94,126,16])| 9,4=>(1,0,p [34,2,61,2,81,2,122,62,123,56])| _,_=>(0,0,[])
 | 2,4=>Fu 4 (p [41,26,59,39,61,65,81,65,85,65,89,45,122,136])
 | 3,1=>Fu 1 (p [79,60,122,60])
 | 3,2=>Fb fun| 6,3=>(1,0,p [115,20,122,40,126,40])| 6,4=>(1,0,L733)| 6,5=>(179,341,p [3,399,9,1419,34,3411,61,112,69,794,79,172,85,794,95,172,119,1419,122,17333,126,5397])| 6,6=>(2,9,p [9,15,59,4,65,5,69,5,81,5,85,5,97,30,107,35,115,9,119,19,122,134,123,70])| 6,7=>(60,396,p [9,24,59,378,79,6,95,6,97,24,107,1200,115,402,119,402,122,1596,123,3936])| 7,3=>(1,0,p [115,20,122,40,126,40])| 7,4=>(1,0,L733)| 7,5=>(11,46,p [9,97,34,231,59,15,61,10,69,56,85,56,119,112,122,1187,123,318,126,245])| 7,6=>(12,41,p [9,43,34,220,79,2,95,2,97,240,107,55,115,43,119,43,122,1106,123,402])| 8,3=>(1,0,L739)| 8,4=>(1,0,L733)| 8,5=>(60,396,p [34,2388,45,24,122,7968,123,4752])| 9,3=>(1,0,L739)| 9,4=>(1,0,L733)| 10,3=>(1,0,L739)| _,_=>(0,0,[])
 | 3,3=>Fb fun| 6,4=>(1,0,p [115,14,122,32,126,46])| 6,5=>(1,0,L742)| 6,6=>(52,71,p [7,30,9,459,34,939,65,123,69,175,81,71,85,227,103,293,119,314,122,4832,123,76,126,1673])| 6,7=>(420,3270,p [9,5520,55,720,65,2220,79,30,81,2220,95,30,97,3060,107,1350,115,5520,119,6240,122,3060,123,27420])| 7,4=>(1,0,p [115,14,122,32,126,46])| 7,5=>(1,0,L742)| 7,6=>(4,9,p [34,107,45,9,97,3,103,33,122,391,123,202])| 8,4=>(1,0,p [107,14,122,32,126,46])| 8,5=>(1,0,p [34,12,55,6,97,2,115,8,122,72,123,38])| 9,4=>(1,0,p [107,14,122,32,123,46])| _,_=>(0,0,[])
 | 3,4=>Fu 2 (p [7,4,9,37,65,25,81,25,97,18,107,40,122,114])
 | 3,5=>Fu 2 (p [3,1,7,4,9,36,65,23,81,23,97,18,107,41])
 | 3,6=>Fu 1260 (p [3,14980,9,840,65,840,81,840,97,3360,103,7980,107,25620])
 | 4,1=>Fu 1 (p [61,20])
 | 4,2=>Fb fun| 6,3=>(136,97,p [3,490,7,92,34,2303,126,1342])| 6,4=>(43,17,p [3,88,9,7,34,786,79,7,95,7,107,7,119,7,126,603])| 6,5=>(31,42,p [3,51,34,424,41,93,59,18,65,99,79,12,81,6,95,12,97,205,101,6,119,105,123,162,126,196])| 6,6=>(112,226,p [3,578,7,44,34,1215,59,314,65,168,69,168,79,146,95,314,97,532,119,314,123,526])| 6,7=>(420,912,p [3,2928,7,860,34,3530,59,758,79,758,95,758,107,758,115,758,119,758,123,336])| 7,3=>(4,1,p [3,10,34,75,126,46])| 7,4=>(11,1,p [3,6,34,208,45,2,126,200])| 7,5=>(60,144,p [3,36,34,996,97,264,123,1656])| 7,6=>(420,720,p [3,540,34,7620,97,2280,123,7560])| 8,3=>(6,0,L762)| 8,4=>(4,0,p [3,1,34,76,126,76])| 8,5=>(1,3,p [34,16,123,36,126,2])| 9,3=>(6,0,L762)| 9,4=>(4,0,p [3,1,34,76,126,76])| 10,3=>(6,0,L762)| _,_=>(0,0,[])
 | 4,3=>Fb fun| 6,4=>(294,233,p [3,434,7,1574,9,1028,34,2205,49,2016,126,2498])| 6,5=>(186,202,p [3,235,7,1019,9,1949,34,1294,126,2043])| 6,6=>(64,54,p [3,86,7,238,9,282,34,557,49,742,126,494])| 6,7=>(27,45,p [3,134,7,102,9,20,34,124,49,385,95,54,115,47,123,48])| 7,4=>(48,9,p [7,214,9,90,34,475,49,594,126,330])| 7,5=>(24,11,p [7,92,9,384,34,232,126,220])| 7,6=>(54,66,p [7,194,34,479,49,864,123,660,126,138])| 8,4=>(12,0,p [7,46,34,127,49,192,126,66])| 8,5=>(4,0,p [7,6,9,58,34,47,123,56])| 9,4=>(12,0,p [7,46,34,127,123,258])| _,_=>(0,0,[])
 | 4,4=>Fu 1260 (p [3,5509,7,7296,9,3165,34,9245,59,205])
 | 4,5=>Fu 24 (p [3,120,7,227,34,2])
 | 4,6=>Fu 2 (p [3,29])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 6,5=>(24,27,p [9,162,65,108,85,108,107,54,115,54,122,1008,126,1332])| 6,6=>(2,9,p [34,18,59,6,107,6,115,6,122,192,123,96,126,78])| 6,7=>(420,2280,p [3,1500,34,7140,119,1200,122,45240,123,32880])| 7,5=>(1,0,L104)| 7,6=>(60,252,p [34,1008,45,36,122,6120,123,5076])| 8,5=>(1,0,p [122,60,123,60])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 6,6=>(2,9,p [34,18,59,6,107,6,115,6,122,72,123,96,126,78])| 6,7=>(420,3480,p [4,3180,34,10620,119,3300,122,34680,123,46080])| 7,6=>(60,252,p [34,1008,49,36,122,2520,123,5076])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 6,7=>(1,2,p [3,5,34,13,122,30,123,52])| _,_=>(0,0,[])
 | 5,7=>Fu 1 (p [3,17,119,9,122,6])
 | 5,8=>Fu 1 (p [3,20])
 | _,_=>Fu 0 []
private def m_3_1_rows : List K7TRow := [
⟨1,0,0,4,1,0,F,62,0,0,0,0,0,4,0,4,120,4,1,3,89,4,2,2,93,4,3,1,59,7,3,4,120⟩,
⟨1,0,0,3,1,0,T,62,0,0,0,0,0,4,0,4,120,4,1,3,92,4,2,2,0,4,2,2,28,7,2,5,120⟩,
⟨2,0,0,2,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,63,4,1,3,72,5,1,4,105⟩,
⟨2,0,0,2,10,0,F,52,0,0,0,0,0,0,0,0,0,3,0,3,59,0,0,0,0,4,1,3,76,5,1,4,105⟩,
⟨2,0,0,2,18,0,F,44,0,0,0,0,0,0,0,0,0,3,0,3,61,4,1,3,74,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,34,0,F,28,0,0,0,0,0,0,0,0,0,3,0,3,77,4,1,3,74,4,1,3,89,0,0,0,0⟩,
⟨2,0,0,2,12,0,F,50,0,0,0,0,0,3,0,3,59,0,0,0,0,0,0,0,0,4,1,3,76,5,1,4,105⟩,
⟨2,0,0,2,20,0,F,42,0,0,0,0,0,3,0,3,63,0,0,0,0,4,1,3,72,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,36,0,F,26,0,0,0,0,0,3,0,3,77,0,0,0,0,4,1,3,74,4,1,3,89,0,0,0,0⟩,
⟨2,0,0,2,24,0,F,38,0,0,0,0,0,3,0,3,88,3,1,2,47,0,0,0,0,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,40,0,F,22,0,0,0,0,0,3,0,3,92,3,1,2,59,0,0,0,0,4,1,3,89,0,0,0,0⟩,
⟨2,0,0,2,48,0,F,14,0,0,0,0,0,3,0,3,105,3,1,2,61,4,1,3,74,0,0,0,0,0,0,0,0⟩,
⟨2,0,0,2,3,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,52,3,1,2,48,3,1,2,35,5,1,4,105⟩,
⟨2,0,0,2,5,0,F,58,0,0,0,0,0,3,0,3,56,0,0,0,0,3,1,2,43,3,1,2,36,5,1,4,105⟩,
⟨2,0,0,2,9,0,F,54,0,0,0,0,0,3,0,3,72,3,1,2,31,0,0,0,0,3,1,2,33,5,1,4,105⟩,
⟨2,0,0,2,17,0,F,46,0,0,0,0,0,3,0,3,59,3,1,2,40,3,1,2,36,0,0,0,0,5,1,4,105⟩,
⟨2,0,0,2,33,0,F,30,0,0,0,0,0,3,0,3,95,3,1,2,56,3,1,2,53,3,1,2,36,0,0,0,0⟩,
⟨2,0,1,3,2,0,F,60,0,0,0,0,0,0,0,0,0,3,0,3,81,4,1,3,90,4,2,2,69,6,2,4,120⟩,
⟨2,0,1,3,4,0,F,58,0,0,0,0,0,3,0,3,81,0,0,0,0,4,1,3,90,4,2,2,69,6,2,4,120⟩,
⟨2,0,1,3,8,0,F,54,0,0,0,0,0,3,0,3,103,3,1,2,68,0,0,0,0,4,2,2,69,6,2,4,120⟩,
⟨2,0,1,3,16,0,F,46,0,0,0,0,0,3,0,3,110,3,1,2,69,4,2,2,61,0,0,0,0,6,2,4,120⟩,
⟨2,0,1,3,32,0,F,30,0,0,0,0,0,3,0,3,120,3,1,2,85,4,2,2,86,4,2,2,69,0,0,0,0⟩,
⟨2,0,1,3,1,0,F,62,0,0,0,0,0,3,0,3,100,3,1,2,61,3,2,1,24,3,2,1,56,6,2,4,120⟩,
⟨3,0,1,1,6,0,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,45,3,0,3,33,4,0,4,43⟩,
⟨3,0,1,1,10,0,F,52,0,0,0,0,0,0,0,0,0,2,0,2,31,0,0,0,0,3,0,3,46,4,0,4,43⟩,
⟨3,0,1,1,18,0,F,44,0,0,0,0,0,0,0,0,0,2,0,2,33,3,0,3,45,0,0,0,0,4,0,4,43⟩,
⟨3,0,1,1,34,0,F,28,0,0,0,0,0,0,0,0,0,2,0,2,31,3,0,3,45,3,0,3,45,0,0,0,0⟩,
⟨3,0,1,1,12,0,F,50,0,0,0,0,0,2,0,2,33,0,0,0,0,0,0,0,0,3,0,3,45,4,0,4,43⟩,
⟨3,0,1,1,20,0,F,42,0,0,0,0,0,2,0,2,33,0,0,0,0,3,0,3,45,0,0,0,0,4,0,4,43⟩,
⟨3,0,1,1,36,0,F,26,0,0,0,0,0,2,0,2,32,0,0,0,0,3,0,3,45,3,0,3,43,0,0,0,0⟩,
⟨3,0,1,1,24,0,F,38,0,0,0,0,0,2,0,2,50,2,0,2,28,0,0,0,0,0,0,0,0,4,0,4,43⟩,
⟨3,0,1,1,40,0,F,22,0,0,0,0,0,2,0,2,44,2,0,2,29,0,0,0,0,3,0,3,47,0,0,0,0⟩,
⟨3,0,1,1,48,0,F,14,0,0,0,0,0,2,0,2,44,2,0,2,32,3,0,3,45,0,0,0,0,0,0,0,0⟩,
⟨3,0,1,1,3,0,F,60,0,0,0,0,0,0,0,0,0,2,0,2,24,2,0,2,28,2,0,2,26,4,0,4,43⟩,
⟨3,0,1,1,5,0,F,58,0,0,0,0,0,2,0,2,26,0,0,0,0,2,0,2,24,2,0,2,28,4,0,4,43⟩,
⟨3,0,1,1,9,0,F,54,0,0,0,0,0,2,0,2,33,2,0,2,19,0,0,0,0,2,0,2,25,4,0,4,43⟩,
⟨3,0,1,1,17,0,F,46,0,0,0,0,0,2,0,2,25,2,0,2,20,2,0,2,32,0,0,0,0,4,0,4,43⟩,
⟨3,0,1,1,33,0,F,30,0,0,0,0,0,2,0,2,33,2,0,2,24,2,0,2,32,2,0,2,31,0,0,0,0⟩,
⟨1,1,0,3,2,1,F,60,0,0,0,0,0,0,0,0,0,3,0,3,89,4,1,3,104,4,2,2,47,6,2,4,120⟩,
⟨2,1,0,1,6,1,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,34,3,0,3,43,4,0,4,44⟩,
⟨2,1,0,1,10,1,F,52,0,0,0,0,0,0,0,0,0,2,0,2,27,0,0,0,0,3,0,3,45,4,0,4,49⟩,
⟨2,1,0,1,18,1,F,44,0,0,0,0,0,0,0,0,0,2,0,2,27,3,0,3,45,0,0,0,0,4,0,4,49⟩,
⟨2,1,0,1,34,1,F,28,0,0,0,0,0,0,0,0,0,2,0,2,31,3,0,3,45,3,0,3,45,0,0,0,0⟩,
⟨2,1,1,2,2,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,61,3,1,2,40,3,1,2,58,5,1,4,81⟩,
⟨2,1,0,1,3,1,F,60,0,0,0,0,0,0,0,0,0,2,0,2,24,2,0,2,24,2,0,2,24,4,0,4,49⟩,
⟨1,1,0,3,4,2,F,58,0,0,0,0,0,3,0,3,89,0,0,0,0,4,1,3,104,4,2,2,47,6,2,4,120⟩,
⟨2,1,0,1,6,2,F,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,45,3,0,3,30,4,0,4,45⟩,
⟨2,1,0,1,12,2,F,50,0,0,0,0,0,2,0,2,27,0,0,0,0,0,0,0,0,3,0,3,45,4,0,4,49⟩,
⟨2,1,0,1,20,2,F,42,0,0,0,0,0,2,0,2,27,0,0,0,0,3,0,3,45,0,0,0,0,4,0,4,49⟩,
⟨2,1,0,1,36,2,F,26,0,0,0,0,0,2,0,2,31,0,0,0,0,3,0,3,45,3,0,3,45,0,0,0,0⟩,
⟨2,1,1,2,4,2,F,58,0,0,0,0,0,2,0,2,65,0,0,0,0,3,1,2,36,3,1,2,58,5,1,4,81⟩,
⟨2,1,0,1,5,2,F,58,0,0,0,0,0,2,0,2,24,0,0,0,0,2,0,2,23,2,0,2,24,4,0,4,49⟩
]
private def m_3_1_ty : ℕ → ℕ → ℕ → Bool → ℕ
 | 1,0,0,false=>0| 1,0,0,true=>1| 6,0,0,false=>2| 10,0,0,false=>3| 18,0,0,false=>4| 34,0,0,false=>5| 12,0,0,false=>6| 20,0,0,false=>7| 36,0,0,false=>8| 24,0,0,false=>9| 40,0,0,false=>10| 48,0,0,false=>11| 3,0,0,false=>12| 5,0,0,false=>13| 9,0,0,false=>14| 17,0,0,false=>15| 33,0,0,false=>16| 2,1,0,false=>17| 4,1,0,false=>18| 8,1,0,false=>19| 16,1,0,false=>20| 32,1,0,false=>21| 1,1,0,false=>22| 6,1,0,false=>23| 10,1,0,false=>24| 18,1,0,false=>25| 34,1,0,false=>26| 12,1,0,false=>27| 20,1,0,false=>28| 36,1,0,false=>29| 24,1,0,false=>30| 40,1,0,false=>31| 48,1,0,false=>32| 3,1,0,false=>33| 5,1,0,false=>34| 9,1,0,false=>35| 17,1,0,false=>36| 33,1,0,false=>37| 2,0,1,false=>38| 6,0,1,false=>39| 10,0,1,false=>40| 18,0,1,false=>41| 34,0,1,false=>42| 2,1,1,false=>43| 3,0,1,false=>44| 4,0,2,false=>45| 6,0,2,false=>46| 12,0,2,false=>47| 20,0,2,false=>48| 36,0,2,false=>49| 4,1,2,false=>50| 5,0,2,false=>51| _,_,_,_=>0
private def m_3_1_hi : ℕ → List (ℕ × ℕ)| 0=>L0| 1=>L0| 2=>L1| 3=>L2| 4=>L112| _=>[]
private def m_3_1_ci : ℕ → ℕ → ℕ → List (ℕ × ℕ)
 | 3,5,3=>p [9,43,61,17,69,17,73,9,85,26,119,34,122,77,125,17,126,43]| 3,5,4=>L245| 4,5,3=>L544| 4,5,4=>L247| 5,5,5=>L248| 5,5,8=>L249| _,_,_=>[]
private def m_3_1_cap : ℕ → ℕ → FastCap
 | 0,1=>Fu 1 []
 | 0,2=>Fu 1 []
 | 1,1=>Fu 1 []
 | 1,2=>Fu 19 (p [3,85,37,157,65,100,69,100,73,1,79,622])
 | 1,3=>Fb fun| 5,4=>(420,0,p [9,6360,59,720,61,5880,75,360,81,5280,85,1080,95,720,97,1080,107,720,115,1980,119,300,125,1860,126,33660])| 5,5=>(24,87,p [3,234,9,216,37,168,61,696,65,168,75,168,81,72,95,144,97,144,115,72,119,144,122,1773,126,939])| 5,6=>(420,2145,p [3,6720,4,5790,9,2220,37,6420,61,15240,65,6000,69,3150,91,960,97,1290,103,180,107,930,115,930,119,3360,122,24300])| 6,4=>(12,7,p [9,70,37,50,61,16,75,120,79,152,81,70,95,14,107,14,122,578,126,990])| 6,5=>(32,35,p [3,90,9,80,37,640,61,1072,65,544,69,320,95,80,97,80,119,80,122,3167,126,999])| 6,6=>(2,17,p [9,6,37,26,61,68,65,24,69,12,75,8,95,6,103,2,107,6,115,6,119,8,122,28,123,178])| 7,4=>(1,0,p [37,10,61,6,65,7,75,10,79,15,122,54,126,72])| 7,5=>(60,66,p [34,102,37,1266,61,1758,65,1086,69,600,95,66,115,66,119,66,122,5898,123,660,126,2058])| 7,6=>(6,36,p [37,118,59,8,61,226,65,100,69,58,95,8,107,8,115,8,119,6,122,264,123,402])| 8,4=>(1,0,p [30,10,37,10,61,6,95,15,122,54,126,79])| 8,5=>(6,11,p [37,120,61,178,65,102,69,60,79,30,122,603,123,307])| 9,4=>(1,0,p [30,10,37,10,61,6,95,15,122,54,123,79])| _,_=>(0,0,[])
 | 1,4=>Fb fun| 5,5=>(32,0,p [3,374,5,10,7,104,34,150,37,640,61,1216,65,544,69,320,125,161,126,170])| 5,6=>(119,402,p [3,1832,7,420,37,2220,59,160,61,4310,65,2023,69,1030,79,275,95,160,115,160])| 6,5=>(60,234,p [3,252,9,120,37,828,61,2340,65,1020,69,600,95,120,97,60,107,60,115,60,119,120,123,1884,126,1224])| 6,6=>(573,1874,p [3,5008,7,948,9,664,37,12333,61,23220,65,10614,69,7267,73,873,95,664,107,664,119,664,123,8584])| 7,5=>(4,13,p [37,72,61,170,65,88,69,60,73,20,123,156,126,38])| 7,6=>(227,738,p [3,829,7,163,37,4852,61,9761,65,4767,69,3178,73,908,123,6872])| 8,5=>(1,5,p [34,1,37,21,61,42,65,20,69,13,73,2,119,1,123,63])| _,_=>(0,0,[])
 | 2,1=>Fu 1 []
 | 2,2=>Fu 2 (p [41,47,61,47,81,33,85,31,95,11,103,1,122,82])
 | 2,3=>Fb fun| 5,4=>(1260,154,p [3,7448,7,868,81,16380,85,15120,116,5040,125,2464,126,56700])| 5,5=>(300,1252,p [3,4404,5,92,7,1174,9,1448,41,3600,59,466,79,1914,81,2824,85,2224,97,1324,107,590,115,590,125,107,126,4138])| 5,6=>(199,790,p [3,3331,7,799,41,3389,59,661,79,1162,81,2458,85,1700,111,126,115,559])| 6,4=>(420,450,p [3,1680,9,900,79,900,81,6480,85,6060,97,900,119,240,121,1260,126,19020])| 6,5=>(93,561,p [3,501,7,169,9,431,41,1370,61,564,79,431,81,1305,85,1212,97,276,107,155,115,155,119,155,121,279,123,4220,126,264])| 6,6=>(471,2427,p [3,4956,5,219,7,1386,9,906,41,7198,59,1352,61,1546,79,2258,81,5749,85,4807,97,1848,107,410,115,410,123,11295])| 7,4=>(1,0,p [81,21,85,20,121,3,126,48])| 7,5=>(6,32,p [41,76,59,8,61,58,79,6,81,110,85,104,119,8,121,4,123,370,126,34])| 7,6=>(86,403,p [3,233,7,117,41,1360,61,747,81,1462,85,1376,123,4136])| 8,4=>(1,0,p [81,21,121,3,126,68])| 8,5=>(4,31,p [34,3,41,92,59,4,61,47,81,68,85,64,95,9,121,12,123,372,127,71])| 9,4=>(1,0,p [81,21,121,3,123,68])| _,_=>(0,0,[])
 | 2,4=>Fu 12 (p [3,138,7,14,41,81,61,61,81,217,85,205,89,13])
 | 3,1=>Fu 2 (p [7,11,34,15])
 | 3,2=>Fb fun| 5,5=>(60,0,p [3,402,7,360,61,210,69,750,79,660,81,300,85,750,95,660,122,2454,125,489,126,1500])| 5,6=>(44,285,p [3,905,4,532,59,284,65,85,69,135,79,397,81,305,85,135,95,397,97,85,107,397,115,262,122,1241,126,50])| 5,7=>(949,6201,p [3,20670,4,9745,7,19,59,7763,61,3413,79,7763,81,3448,85,1297,91,1332,95,6466,107,7763,115,7763])| 6,3=>(11,16,p [61,271,69,160,85,160,119,32,122,45,126,496])| 6,4=>(120,159,p [3,30,7,174,61,3060,69,1500,81,600,85,1500,122,6546,126,4320])| 6,5=>(120,159,p [3,30,7,174,61,3219,69,1500,81,600,85,1500,122,10548,126,4161])| 6,6=>(4,35,p [59,46,61,43,65,16,69,16,79,10,81,26,85,26,97,16,107,14,115,14,116,28,122,19,123,334])| 6,7=>(159,1202,p [3,950,59,2068,61,1537,65,531,69,531,79,280,81,811,85,811,97,531,107,1006,115,1006,116,285,123,8639])| 7,3=>(25,32,p [7,32,61,645,69,320,85,320,122,687,126,1040])| 7,4=>(25,32,p [7,32,61,645,69,320,81,125,85,320,122,1727,126,915])| 7,5=>(1260,3675,p [7,490,59,6370,61,29435,69,15750,81,6300,85,15750,122,117180,123,21000,126,41685])| 7,6=>(55,413,p [7,88,59,423,61,699,65,283,69,166,79,55,81,503,85,221,97,166,107,55,115,172,116,650,122,2111,123,3964])| 8,3=>(1,0,L835)| 8,4=>(1,0,p [61,45,122,87,126,48])| 8,5=>(2,23,p [59,1,61,21,79,2,81,8,85,2,107,27,115,2,116,46,122,186,123,271,127,24])| 9,3=>(1,0,L835)| 9,4=>(1,0,p [61,45,122,87,126,48])| 10,3=>(1,0,L835)| _,_=>(0,0,[])
 | 3,3=>Fb fun| 5,5=>(2,0,p [3,34,4,16,9,12,45,26,79,9,95,9,115,12,119,12,122,54,125,21,126,76])| 5,6=>(65,381,p [3,1420,4,232,9,411,45,917,79,411,95,411,115,339,119,339,122,3656,126,1657])| 5,7=>(13,122,p [3,347,4,201,5,328,9,54,21,54,45,219,79,54,95,54,115,4,119,4,123,125])| 6,4=>(6,0,p [9,66,109,66,122,270,125,11,126,514])| 6,5=>(13,79,p [3,184,9,112,45,237,69,48,79,64,85,48,95,64,119,96,122,1209,123,260,126,433])| 6,6=>(6,80,p [9,37,45,100,49,11,61,2,79,38,95,46,97,9,107,39,115,7,122,12,123,867])| 6,7=>(38,364,p [3,412,5,18,9,209,45,573,79,209,95,209,107,254,115,130,123,2978])| 7,4=>(1,0,p [49,11,122,56,126,93])| 7,5=>(1,7,p [45,25,97,12,122,93,123,84,126,25])| 7,6=>(4,49,p [9,22,45,74,49,4,65,7,79,26,81,7,95,26,97,18,107,16,122,106,123,536])| 8,4=>(1,0,p [57,11,122,56,126,93])| 8,5=>(1,14,p [9,14,53,2,107,14,122,116,123,172])| 9,4=>(1,0,p [57,11,122,56,123,93])| _,_=>(0,0,[])
 | 3,4=>Fu 6 (p [3,6,9,160,65,94,81,94,97,174,101,94,105,78,122,558])
 | 3,5=>Fu 16 (p [3,287,7,21,9,260,97,256,122,7])
 | 3,6=>Fu 1 (p [3,26,7,4])
 | 4,1=>Fu 1 (p [61,59,122,57])
 | 4,2=>Fb fun| 5,5=>(57,0,p [3,460,7,161,34,638,59,217,69,40,79,177,95,217,107,217,115,415,119,217,125,345,126,1529])| 5,6=>(79,506,p [3,1790,5,2013,7,121,59,79,65,79,95,79,115,942,119,79,126,68])| 5,7=>(159,645,p [3,2615,5,1774,7,368,59,1769,115,2349])| 6,3=>(420,0,L857)| 6,4=>(1,0,p [59,10,122,16,126,59])| 6,5=>(25,83,p [3,192,34,428,59,164,61,52,65,82,79,30,81,82,95,30,115,122,119,164,122,775,123,172,126,651])| 6,6=>(216,1434,p [3,2100,7,314,59,1301,69,216,79,1085,95,1301,97,648,107,653,115,4222,119,1301,123,8040,126,234])| 6,7=>(6,36,p [3,88,5,122,7,10,59,58,65,6,95,6,115,48,119,6,123,96])| 7,3=>(420,0,L857)| 7,4=>(1,0,p [59,10,122,16,126,59])| 7,5=>(6,26,p [34,132,59,20,61,16,65,4,81,4,107,12,119,20,122,186,123,256,126,178])| 7,6=>(1260,9121,p [7,1337,59,651,61,651,107,651,115,39998,119,651,123,104825])| 8,3=>(420,0,L857)| 8,4=>(1,0,p [34,10,122,16,126,59])| 8,5=>(1,10,p [59,13,115,29,122,39,123,120,127,13])| 9,3=>(420,0,L857)| 9,4=>(1,0,p [34,10,122,16,126,59])| 10,3=>(420,0,L857)| _,_=>(0,0,[])
 | 4,3=>Fb fun| 5,5=>(11,0,p [4,162,7,12,9,220,111,143,125,31,126,542])| 5,6=>(1260,3080,p [4,18340,7,3360,9,34020,30,16380,119,11900,122,26600,126,54880])| 5,7=>(107,726,p [3,1520,4,1937,9,2901,25,842,79,24,95,24,107,345,111,1391,119,1094,123,2248])| 6,4=>(4,0,L869)| 6,5=>(60,18,p [7,108,9,1200,111,780,122,1632,126,3180])| 6,6=>(420,1740,p [4,8760,9,11340,30,5460,119,4680,122,14040,123,7440,126,16560])| 6,7=>(62,443,p [7,369,9,1970,30,510,69,296,85,296,97,296,107,286,119,295,123,3997])| 7,4=>(4,0,L869)| 7,5=>(1,0,p [9,17,111,13,122,29,126,59])| 7,6=>(4,27,p [7,6,9,53,30,52,122,226,123,422])| 8,4=>(4,0,p [7,17,49,59,55,52,57,21,126,173])| 8,5=>(1,0,p [9,17,55,13,122,29,123,59])| 9,4=>(4,0,p [7,17,55,52,57,21,123,232])| _,_=>(0,0,[])
 | 4,4=>Fu 60 (p [3,232,7,492,9,1992,55,384,69,396,85,396,97,396])
 | 4,5=>Fu 1 (p [3,19,7,6,9,1,55,13])
 | 4,6=>Fu 2 (p [3,39,7,21])
 | 5,1=>Fu 1 []
 | 5,2=>Fu 1 []
 | 5,3=>Fu 1 []
 | 5,4=>Fb fun| 5,6=>(60,0,p [3,1296,4,2340,59,225,79,225,95,225,107,225,115,225,122,7362,125,972,126,3960])| 5,7=>(420,4880,p [3,20680,4,13400,59,1900,107,1900,115,1900,119,7380,122,79420,126,2820])| 6,5=>(12,25,p [3,60,9,50,79,50,95,50,97,20,107,30,115,30,122,1200,126,1280])| 6,6=>(4,57,p [4,42,59,15,79,15,95,15,107,15,115,15,122,648,123,582,126,252])| 6,7=>(24,495,p [7,45,119,855,122,2295,123,5850])| 7,5=>(1,0,L381)| 7,6=>(4,75,p [7,2,34,60,122,722,123,1014])| 8,5=>(1,0,p [122,120,123,120])| _,_=>(0,0,[])
 | 5,5=>Fb fun| 5,6=>(60,0,p [3,1296,4,2340,59,225,79,225,95,225,107,225,115,225,122,162,125,972,126,3960])| 5,7=>(24,0,p [3,692,4,1218,59,214,107,214,115,214,122,1342,125,505,126,1246])| 6,6=>(4,57,p [4,42,59,15,79,15,95,15,107,15,115,15,122,168,123,582,126,252])| 6,7=>(4,102,p [59,25,107,25,115,25,119,33,122,348,123,1236])| 7,6=>(4,75,p [7,2,119,60,122,242,123,1014])| _,_=>(0,0,[])
 | 5,6=>Fb fun| 5,7=>(420,0,p [3,14220,7,5460,119,6300,125,6330,126,10380])| 6,7=>(420,3870,p [3,7200,7,2880,119,6300,122,19260,123,44820])| _,_=>(0,0,[])
 | 5,7=>Fu 1 (p [3,30,7,5,119,15,122,5])
 | 5,8=>Fu 1 (p [3,30,7,10])
 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma m_0_1_sig : checkK7SigTableStd123 m_0_1_rows 1 2 p_sz p_ws (k7ValidSigStd 1 2 0 p_sz p_ws) m_0_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_0_1_flow : checkFlowTableForced 6 m_0_1_rows.length 60 (fun i => (m_0_1_rows.getD i rD).nd) (fun i c => (m_0_1_rows.getD i rD).cAllow c) (fun i c => (m_0_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_0_1_rows.getD i rD).cAvf c) (fun i c => (m_0_1_rows.getD i rD).cPrev c) (fun i c => (m_0_1_rows.getD i rD).cSc c) (fun i c => (m_0_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_0_1_cap_ok : checkAllCapFast m_0_1_rows 123 13 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_0_1_hi m_0_1_ci m_0_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1A_1_sig : checkK7SigTableStd123 m_1A_1_rows 1 2 p_sz p_ws vsig_1A m_1A_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1A_1_flow : checkFlowTableForced 6 m_1A_1_rows.length 120 (fun i => (m_1A_1_rows.getD i rD).nd) (fun i c => (m_1A_1_rows.getD i rD).cAllow c) (fun i c => (m_1A_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1A_1_rows.getD i rD).cAvf c) (fun i c => (m_1A_1_rows.getD i rD).cPrev c) (fun i c => (m_1A_1_rows.getD i rD).cSc c) (fun i c => (m_1A_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1A_1_cap_ok : checkAllCapFast m_1A_1_rows 123 13 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_1A_1_hi m_1A_1_ci m_1A_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1B0_1_sig : checkK7SigTableStd123 m_1B0_1_rows 1 2 p_sz p_ws vsig_1B0 m_1B0_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1B0_1_flow : checkFlowTableForced 6 m_1B0_1_rows.length 120 (fun i => (m_1B0_1_rows.getD i rD).nd) (fun i c => (m_1B0_1_rows.getD i rD).cAllow c) (fun i c => (m_1B0_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1B0_1_rows.getD i rD).cAvf c) (fun i c => (m_1B0_1_rows.getD i rD).cPrev c) (fun i c => (m_1B0_1_rows.getD i rD).cSc c) (fun i c => (m_1B0_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1B0_1_cap_ok : checkAllCapFast m_1B0_1_rows 123 13 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_1B0_1_hi m_1B0_1_ci m_1B0_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1B1_1_sig : checkK7SigTableStd123 m_1B1_1_rows 1 2 p_sz p_ws vsig_1B1 m_1B1_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1B1_1_flow : checkFlowTableForced 6 m_1B1_1_rows.length 120 (fun i => (m_1B1_1_rows.getD i rD).nd) (fun i c => (m_1B1_1_rows.getD i rD).cAllow c) (fun i c => (m_1B1_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1B1_1_rows.getD i rD).cAvf c) (fun i c => (m_1B1_1_rows.getD i rD).cPrev c) (fun i c => (m_1B1_1_rows.getD i rD).cSc c) (fun i c => (m_1B1_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1B1_1_cap_ok : checkAllCapFast m_1B1_1_rows 123 13 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_1B1_1_hi m_1B1_1_ci m_1B1_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1C_1_sig : checkK7SigTableStd123 m_1C_1_rows 1 2 p_sz p_ws vsig_1C m_1C_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_1C_1_flow : checkFlowTableForced 6 m_1C_1_rows.length 60 (fun i => (m_1C_1_rows.getD i rD).nd) (fun i c => (m_1C_1_rows.getD i rD).cAllow c) (fun i c => (m_1C_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_1C_1_rows.getD i rD).cAvf c) (fun i c => (m_1C_1_rows.getD i rD).cPrev c) (fun i c => (m_1C_1_rows.getD i rD).cSc c) (fun i c => (m_1C_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_1C_1_cap_ok : checkAllCapFast m_1C_1_rows 123 13 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_1C_1_hi m_1C_1_ci m_1C_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_1_sig : checkK7SigTableStd123 m_2_1_rows 1 2 p_sz p_ws vsig_2 m_2_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_2_1_flow : checkFlowTableForced 6 m_2_1_rows.length 60 (fun i => (m_2_1_rows.getD i rD).nd) (fun i c => (m_2_1_rows.getD i rD).cAllow c) (fun i c => (m_2_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_2_1_rows.getD i rD).cAvf c) (fun i c => (m_2_1_rows.getD i rD).cPrev c) (fun i c => (m_2_1_rows.getD i rD).cSc c) (fun i c => (m_2_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_2_1_cap_ok : checkAllCapFast m_2_1_rows 123 13 2 60 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_2_1_hi m_2_1_ci m_2_1_cap = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_1_sig : checkK7SigTableStd123 m_3_1_rows 1 2 p_sz p_ws (k7ValidSigStd 1 2 3 p_sz p_ws) m_3_1_ty = true := by rfl
set_option maxHeartbeats 2000000 in
private lemma m_3_1_flow : checkFlowTableForced 6 m_3_1_rows.length 120 (fun i => (m_3_1_rows.getD i rD).nd) (fun i c => (m_3_1_rows.getD i rD).cAllow c) (fun i c => (m_3_1_rows.getD i rD).cPairG c) (fun _ _ => false) (fun i c => (m_3_1_rows.getD i rD).cAvf c) (fun i c => (m_3_1_rows.getD i rD).cPrev c) (fun i c => (m_3_1_rows.getD i rD).cSc c) (fun i c => (m_3_1_rows.getD i rD).cX c) = true := by rfl
set_option maxHeartbeats 4000000 in
private lemma m_3_1_cap_ok : checkAllCapFast m_3_1_rows 123 13 2 120 p_ws (s123AN p_sz p_ws false true) (s123BN 13 3 1 2 1 p_sz p_ws false true) m_3_1_hi m_3_1_ci m_3_1_cap = true := by rfl
end K7Leaf

set_option maxHeartbeats 1200000 in
open Finset K7Eng K7Leaf in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq' hsz hcb1 hcb2 hI hextra
  have hcS_eq : ∀ c : Fin 7, cS c3 c = (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id := fun c => by
    ext v; simp only [cS, mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    exact ⟨fun ⟨A, hA, hv⟩ => ⟨A.1, ⟨A.2, A.2, hA⟩, hv⟩, fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨⟨b, hb⟩, hc, hv⟩⟩
  have hwsq : ∀ (c₁ c₂ : Fin 7), c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
      (cS c3 c₁).card ≤ (cS c3 c₂).card + A.1.card - 1 → ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty :=
    fun c₁ c₂ hne A hA hle => hwsq' c₁ c₂ hne A hA (by rw [← hcS_eq c₁, ← hcS_eq c₂]; exact hle)
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hszs7 : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = p_sz c.1 := fun c => by rw [hsz c]; fin_cases c <;> rfl
  have hL3c : L3.card = 13 := by
    have hc7_bij : Function.Bijective c7 := (Fintype.bijective_iff_injective_and_card c7).mpr ⟨hc7_inj, rfl⟩
    have hpart : (univ : Finset ↑L3).card = ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c).card := by
      rw [← card_biUnion]; congr 1; ext X; simp
      intro a _ b _ hab; exact disjoint_left.mpr fun X h1' h2' => hab ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
    have hsum : ∑ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = L3.card := by
      have hbij := Fintype.sum_bijective c7 hc7_bij (fun y => (univ.filter fun B : ↑L3 => c3 B = c7 y).card) (fun y => (univ.filter fun B : ↑L3 => c3 B = y).card) (fun _ => rfl)
      rw [hbij, ← hpart, card_univ, Fintype.card_coe]
    rw [← hsum, Fin.sum_univ_seven]; simp only [hszs7]; rfl
  have hcb1' : c3 ⟨b₁, hb₁3⟩ = c7 ⟨1, by decide⟩ := hcb1 hb₁3
  have hcb2' : c3 ⟨b₂, hb₂3⟩ = c7 ⟨2, by decide⟩ := hcb2 hb₂3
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
    have hb : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 c), (if B = ⟨b₂, hb₂3⟩ then 1 else 0) = if c = ⟨2, by decide⟩ then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hc : c = ⟨2, by decide⟩
      · subst hc; simp [hcb2']
      · rw [if_neg hc, if_neg]; intro hm; exact hc (hc7_inj ((mem_filter.mp hm).2.symm.trans hcb2'))
    rw [ha, hb]; fin_cases c <;> rfl
  let Vact : B13 := univ.filter fun v : Fin 13 => (if v ∈ cS c3 (c7 6) then 5 else 6) < (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  obtain ⟨hVact_disj, hnd_out, hout_T6sl, hVact_iff, hbase_v⟩ :=
    k7_max3_vact_base L rfl hsize hlin hcov b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c7 hc7_inj 1 2 p_sz p_ws hszs7 hws7 (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2'
  dsimp only [B13] at hVact_iff hbase_v
  let m6 (v : Fin 13) := mask6Of fun c : Fin 6 => v ∈ cS c3 (c7 ⟨c.1, by omega⟩)
  let sl (v : Fin 13) := if v ∈ cS c3 (c7 6) then 1 else 0
  let b4v (v : Fin 13) := if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0
  have htb : ∀ x (k : Fin 6), (m6 x).testBit k.1 = true ↔ x ∈ cS c3 (c7 ⟨k.1, by omega⟩) := fun x k => tbM6 _ k
  have hd2_le12 : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12 := fun v hv => by rw [(hbase_v v hv).2.2.1]; omega
  have hd2_ne11 : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≠ 11 := fun v hv => by
    rw [(hbase_v v hv).2.2.1]; exact d2_ne_11_of_vact hb₁3 hb₂3 v (hbase_v v hv).1
  have hm6_pow : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 → sl v = 0 →
      ∃ k : Fin 6, m6 v = 1 <<< k.1 ∧ v ∈ cS c3 (c7 ⟨k.1, by omega⟩) := fun v hv h10 hsl0 => by
    have hb := hbase_v v hv
    have hp1 : pop6 (m6 v) = 1 := by
      have hd4 : (if b4v v = 0 then 0 else 1) = 0 := by
        by_contra hne; have : b4v v ≠ 0 := by intro h; rw [if_pos h] at hne; exact hne rfl
        have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := by
          by_cases h1 : v ∈ b₁; exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁3, h1⟩⟩
          have h2 : v ∈ b₂ := by dsimp only [b4v] at this; rw [if_neg h1] at this; by_contra hn2; rw [if_neg hn2] at this; exact this rfl
          exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb₂3, h2⟩⟩
        rw [hb.2.2.1] at h10; rw [hb.1] at hpos; dsimp only [b4v] at this; rw [if_neg this] at h10; omega
      rw [hb.2.2.1] at h10; dsimp only [sl, b4v] at hsl0 hd4; rw [hsl0, hd4] at h10; change pop6 (mask6Of _) = 1; omega
    have hm6_lt : m6 v < 64 := mask6Of_lt _
    have hpow : ∀ n < 64, pop6 n = 1 → n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by decide
    rcases hpow (m6 v) hm6_lt hp1 with h | h | h | h | h | h
    · exact ⟨0, h, (htb v ⟨0, by decide⟩).mp (by rw [h]; rfl)⟩
    · exact ⟨1, h, (htb v ⟨1, by decide⟩).mp (by rw [h]; rfl)⟩
    · exact ⟨2, h, (htb v ⟨2, by decide⟩).mp (by rw [h]; rfl)⟩
    · exact ⟨3, h, (htb v ⟨3, by decide⟩).mp (by rw [h]; rfl)⟩
    · exact ⟨4, h, (htb v ⟨4, by decide⟩).mp (by rw [h]; rfl)⟩
    · exact ⟨5, h, (htb v ⟨5, by decide⟩).mp (by rw [h]; rfl)⟩
  have hL3_ge3 : ∀ b ∈ L3, 3 ≤ b.card := fun b hb => (mem_filter.mp hb).2
  by_cases h0 : ∃ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12
  · obtain ⟨v0, hv0V, hv0_12⟩ := h0
    have huniq0 : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 → v = v0 := fun v hv hv12 => by
      by_contra hne
      have h0d : ∀ x ∈ Vact, (L.filter fun e => e.card = 2 ∧ x ∈ e).card = 12 → x ∉ L3.biUnion id := fun x hx hx12 hm => by
        obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hm
        have hpos : 1 ≤ (L3.filter fun b => x ∈ b).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩⟩
        have hb' := hbase_v x hx; rw [hb'.2.2.1] at hx12; rw [hb'.1] at hpos; omega
      have hsub : L3.biUnion id ⊆ univ \ {v, v0} := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_insert.mp hm with rfl | h'; exact h0d x hv hv12 hx; rw [mem_singleton.mp h'] at hx; exact h0d v0 hv0V hv0_12 hx⟩
      have hc := card_le_card hsub; rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_pair hne] at hc; omega
    have hv_ok : ∀ v ∈ Vact, k7ValidSigStd 1 2 0 p_sz p_ws (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
      have hb := hbase_v v hv; unfold k7ValidSigStd; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
      rw [if_pos (by decide)]; by_cases hveq : v0 = v
      · subst hveq; simp only [decide_true, ↓reduceIte, beq_iff_eq]; rw [k7Rank_eq_tbl, ← hb.2.2.1, hv0_12]; cases decide (sl v0 = 1) <;> cases (m6 v0).testBit 0 <;> decide
      · have hne : some v0 ≠ some v := fun h => hveq (Option.some.inj h)
        rw [if_neg (by simp [hne]), if_pos rfl, Nat.blt_eq]
        have hne12' : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≠ 12 := fun h12 => hveq (huniq0 v hv h12).symm
        rw [k7Rank_eq_tbl, ← hb.2.2.1]; exact k7RankTbl_pos_of_ne12 _ _ _ hne12'
    exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_0_1_rows 60 (k7ValidSigStd 1 2 0 p_sz p_ws) m_0_1_ty m_0_1_hi m_0_1_ci m_0_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_0_1_sig m_0_1_flow m_0_1_cap_ok
  · have hle10 : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 10 := fun v hv => by
      have hle12 := hd2_le12 v hv; have hne11 := hd2_ne11 v hv; have hn12 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≠ 12 := fun h => h0 ⟨v, hv, h⟩; omega
    by_cases h1A : ∃ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ m6 v = 32
    · obtain ⟨v0, hv0V, hv0_10, hv0_sl, hv0_m6⟩ := h1A
      have hv0_S5 : v0 ∈ cS c3 (c7 5) := (htb v0 ⟨5, by decide⟩).mp (by rw [hv0_m6]; rfl)
      have hv0_d3 : (L3.filter fun b => v0 ∈ b).card = 1 := by dsimp only [m6, sl] at hv0_m6 hv0_sl; rw [(hbase_v v0 hv0V).1, hv0_m6, hv0_sl]; rfl
      have hv_ok : ∀ v ∈ Vact, vsig_1A (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
        have hb := hbase_v v hv; unfold vsig_1A; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
        rw [← hb.2.2.1]
        by_cases hveq : v0 = v
        · subst hveq; simp only [decide_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hv0_10, hv0_sl⟩, hv0_m6⟩
        · rw [if_neg (by simp [hveq])]; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
          refine ⟨hle10 v hv, ?_⟩
          by_contra hbad; push Not at hbad
          rcases hbad with ⟨⟨hv10, hvsl⟩, hvm6⟩
          have hvS5 : v ∈ cS c3 (c7 5) := (htb v ⟨5, by decide⟩).mp (by rw [hvm6]; rfl)
          have hge3 := sing3_other_d3_ge3 hL3_ge3 hd3 c3 hne_all hwsq (c7 5) (hszs7 5) (hws7 5) v0 v hv0_S5 hvS5 (Ne.symm hveq) hv0_d3; dsimp only [B13] at hge3
          have hd3v := hb.1; dsimp only [m6, sl] at hvm6 hvsl; rw [hvm6, hvsl] at hd3v; change _ = 1 + 0 at hd3v; rw [hd3v] at hge3; omega
      exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_1A_1_rows 120 vsig_1A m_1A_1_ty m_1A_1_hi m_1A_1_ci m_1A_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_1A_1_sig m_1A_1_flow m_1A_1_cap_ok
    · have hno5 : ∀ v ∈ Vact, ¬ ((L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ m6 v = 32) := fun v hv h => h1A ⟨v, hv, h⟩
      by_cases h1B : ∃ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ (m6 v = 8 ∨ m6 v = 16)
      · obtain ⟨v0, hv0V, hv0_10, hv0_sl, hv0_m6⟩ := h1B
        by_cases hsl10 : ∃ u ∈ Vact, (L.filter fun e => e.card = 2 ∧ u ∈ e).card = 10 ∧ sl u = 1
        · obtain ⟨u, huV, hu10, husl⟩ := hsl10
          have huS6 : u ∈ cS c3 (c7 6) := by dsimp only [sl] at husl; by_contra hn; rw [if_neg hn] at husl; omega
          have hu_d3 : (L3.filter fun b => u ∈ b).card = 1 := by
            have hbu := hbase_v u huV; rw [hbu.2.2.1] at hu10; rw [hbu.1]; dsimp only [sl] at husl; omega
          have hv_ok : ∀ v ∈ Vact, vsig_1B1 (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
            have hb := hbase_v v hv; unfold vsig_1B1; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
            rw [← hb.2.2.1]
            by_cases hveq : v0 = v
            · subst hveq; simp only [decide_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨⟨hv0_10, hv0_sl⟩, hv0_m6⟩
            · rw [if_neg (by simp [hveq])]; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
              refine ⟨⟨hle10 v hv, ?_⟩, ?_⟩
              · by_contra hbad; push Not at hbad; exact hno5 v hv ⟨hbad.1.1, hbad.1.2, hbad.2⟩
              · by_contra hbad; push Not at hbad; rcases hbad with ⟨hvsl, hvd3⟩; dsimp only [m6, sl] at hvd3
                have hvS6 : v ∈ cS c3 (c7 6) := by dsimp only [sl] at hvsl; by_contra hn; rw [if_neg hn] at hvsl; omega
                have hne_vu : v ≠ u := fun heq => by subst heq; have := hb.1; omega
                have hge3 := sing3_other_d3_ge3 hL3_ge3 hd3 c3 hne_all hwsq (c7 6) (hszs7 6) (hws7 6) u v huS6 hvS6 hne_vu hu_d3; dsimp only [B13] at hge3
                rw [hb.1] at hge3; omega
          exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_1B1_1_rows 120 vsig_1B1 m_1B1_1_ty m_1B1_1_hi m_1B1_1_ci m_1B1_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_1B1_1_sig m_1B1_1_flow m_1B1_1_cap_ok
        · have hnosl : ∀ v ∈ Vact, ¬ ((L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 1) := fun v hv h => hsl10 ⟨v, hv, h⟩
          have hv_ok : ∀ v ∈ Vact, vsig_1B0 (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
            have hb := hbase_v v hv; unfold vsig_1B0; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
            rw [← hb.2.2.1]
            by_cases hveq : v0 = v
            · subst hveq; simp only [decide_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨⟨hv0_10, hv0_sl⟩, hv0_m6⟩
            · rw [if_neg (by simp [hveq])]; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
              refine ⟨⟨hle10 v hv, ?_⟩, ?_⟩
              · by_contra hbad; push Not at hbad; exact hnosl v hv hbad
              · by_contra hbad; push Not at hbad; exact hno5 v hv ⟨hbad.1.1, hbad.1.2, hbad.2⟩
          exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_1B0_1_rows 120 vsig_1B0 m_1B0_1_ty m_1B0_1_hi m_1B0_1_ci m_1B0_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_1B0_1_sig m_1B0_1_flow m_1B0_1_cap_ok
      · have hno34 : ∀ v ∈ Vact, ¬ ((L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ (m6 v = 8 ∨ m6 v = 16)) := fun v hv h => h1B ⟨v, hv, h⟩
        by_cases h1C : ∃ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ (m6 v = 2 ∨ m6 v = 4)
        · obtain ⟨v0, hv0V, hv0_10, hv0_sl, hv0_m6⟩ := h1C
          have hv_ok : ∀ v ∈ Vact, vsig_1C (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
            have hb := hbase_v v hv; unfold vsig_1C; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
            rw [← hb.2.2.1]
            by_cases hveq : v0 = v
            · subst hveq; simp only [decide_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨⟨hv0_10, hv0_sl⟩, hv0_m6⟩
            · rw [if_neg (by simp [hveq])]; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.or_eq_false_iff, beq_iff_eq]
              refine ⟨hle10 v hv, ?_⟩
              by_contra hbad; push Not at hbad
              rcases hbad with ⟨⟨hv10, hvsl⟩, h345⟩
              by_cases h8 : m6 v = 8
              · exact hno34 v hv ⟨hv10, hvsl, Or.inl h8⟩
              · by_cases h16 : m6 v = 16
                · exact hno34 v hv ⟨hv10, hvsl, Or.inr h16⟩
                · exact hno5 v hv ⟨hv10, hvsl, h345 ⟨h8, h16⟩⟩
          exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_1C_1_rows 60 vsig_1C m_1C_1_ty m_1C_1_hi m_1C_1_ci m_1C_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_1C_1_sig m_1C_1_flow m_1C_1_cap_ok
        · have hno12 : ∀ v ∈ Vact, ¬ ((L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 0 ∧ (m6 v = 2 ∨ m6 v = 4)) := fun v hv h => h1C ⟨v, hv, h⟩
          have hno_not0 : ∀ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 → sl v = 0 → (m6 v).testBit 0 = true := fun v hv h10 hsl0 => by
            obtain ⟨k, hkm, _⟩ := hm6_pow v hv h10 hsl0
            fin_cases k
            · rw [hkm]; rfl
            · exact absurd ⟨h10, hsl0, Or.inl hkm⟩ (hno12 v hv)
            · exact absurd ⟨h10, hsl0, Or.inr hkm⟩ (hno12 v hv)
            · exact absurd ⟨h10, hsl0, Or.inl hkm⟩ (hno34 v hv)
            · exact absurd ⟨h10, hsl0, Or.inr hkm⟩ (hno34 v hv)
            · exact absurd ⟨h10, hsl0, hkm⟩ (hno5 v hv)
          by_cases h2 : ∃ v ∈ Vact, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧ sl v = 1
          · obtain ⟨v0, hv0V, hv0_10, hv0_sl⟩ := h2
            have hv0_S6 : v0 ∈ cS c3 (c7 6) := by dsimp only [sl] at hv0_sl; by_contra hn; rw [if_neg hn] at hv0_sl; omega
            have hv0_d3 : (L3.filter fun b => v0 ∈ b).card = 1 := by
              have hb0 := hbase_v v0 hv0V; rw [hb0.2.2.1] at hv0_10; rw [hb0.1]; dsimp only [sl] at hv0_sl; omega
            have hv_ok : ∀ v ∈ Vact, vsig_2 (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
              have hb := hbase_v v hv; unfold vsig_2; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
              rw [← hb.2.2.1]
              by_cases hveq : v0 = v
              · subst hveq; simp only [decide_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]; exact ⟨hv0_10, hv0_sl⟩
              · rw [if_neg (by simp [hveq])]; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
                refine ⟨⟨hle10 v hv, ?_⟩, ?_⟩
                · by_contra hbad; push Not at hbad
                  have hvS6 : v ∈ cS c3 (c7 6) := by dsimp only [sl] at hbad; by_contra hn; rw [if_neg hn] at hbad; omega
                  have hge3 := sing3_other_d3_ge3 hL3_ge3 hd3 c3 hne_all hwsq (c7 6) (hszs7 6) (hws7 6) v0 v hv0_S6 hvS6 (Ne.symm hveq) hv0_d3; dsimp only [B13] at hge3
                  rw [hb.2.2.1] at hbad; rw [hb.1] at hge3; omega
                · by_contra hbad; push Not at hbad
                  have ht := hno_not0 v hv hbad.1.1 hbad.1.2; rw [ht] at hbad; exact hbad.2 rfl
            exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_2_1_rows 60 vsig_2 m_2_1_ty m_2_1_hi m_2_1_ci m_2_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_2_1_sig m_2_1_flow m_2_1_cap_ok
          · obtain ⟨v0, hv0_ge10⟩ := hextra
            have hv0V : v0 ∈ Vact := (hVact_iff v0).mpr (by split_ifs <;> omega)
            have hv0_10 : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card = 10 := by have := hle10 v0 hv0V; omega
            have hv0_sl0 : sl v0 = 0 := by
              by_contra hne; have h1 : sl v0 = 1 := by dsimp only [sl] at hne ⊢; split_ifs at hne ⊢ <;> omega
              exact h2 ⟨v0, hv0V, hv0_10, h1⟩
            have hv0_in0 : (m6 v0).testBit 0 = true := hno_not0 v0 hv0V hv0_10 hv0_sl0
            have hv_ok : ∀ v ∈ Vact, k7ValidSigStd 1 2 3 p_sz p_ws (m6 v) (sl v) (b4v v) (decide (some v0 = some v)) = true := fun v hv => by
              have hb := hbase_v v hv; unfold k7ValidSigStd; rw [Bool.and_eq_true]; refine ⟨hb.2.2.2, ?_⟩
              rw [if_pos (by decide)]
              by_cases hveq : v0 = v
              · subst hveq; simp only [decide_true, ↓reduceIte, beq_iff_eq]
                rw [k7Rank_eq_tbl, ← hb.2.2.1, hv0_10, hv0_sl0, hv0_in0]; decide
              · rw [if_neg (by simp [hveq]), if_neg (by decide), if_neg (by decide), Nat.ble_eq]
                have h10' := hle10 v hv
                rw [k7Rank_eq_tbl, ← hb.2.2.1]
                by_cases h10v : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10
                · have hsl0v : sl v = 0 := by
                    by_contra hn; have h1 : sl v = 1 := by dsimp only [sl] at hn ⊢; split_ifs at hn ⊢ <;> omega
                    exact h2 ⟨v, hv, h10v, h1⟩
                  have hin0v := hno_not0 v hv h10v hsl0v
                  rw [h10v, hsl0v, hin0v]; decide
                · unfold k7RankTbl; split <;> omega
            exact close_k7_max3_fast_std123_mode L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hne_all hwsq c7 hc7_inj 13 3 1 2 1 p_sz p_ws hL3c (by decide) hszs7 hws7 rfl (by decide) (by decide) (by decide) hb₁3 hb₂3 hcb1' hcb2' hI (some v0) Vact hVact_disj (hnd_out (some v0)) false true (fun h => absurd h (by decide)) m_3_1_rows 120 (k7ValidSigStd 1 2 3 p_sz p_ws) m_3_1_ty m_3_1_hi m_3_1_ci m_3_1_cap hv_ok (fun _ => filter_some_card_one Vact v0 hv0V) m_3_1_sig m_3_1_flow m_3_1_cap_ok


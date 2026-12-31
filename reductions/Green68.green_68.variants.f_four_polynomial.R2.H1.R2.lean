import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2
import Mathlib

/- Credit @eetswa7. Source: accepted #409456 uniform slicing; private verified finite sampling work by @eetswa7 (AI-assisted). Uniform scalar slices of arbitrary caps, adapted
from verified universal shear variance (dc7d8a2113955886fa8e) and
shared graph projection (821011aadbbe5a9eb92e). -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2
open Finset

theorem balanced_hash {A B H : Type*} [Fintype B] [Fintype H]
    [DecidableEq A] [DecidableEq B] [Nonempty B] [Nonempty H]
    (S : Finset A) (f : H→A→B)
    (hc : ∀ x∈S,∀ y∈S,x≠y→
      (∑ h:H, if f h x=f h y then (1:ℝ) else 0) ≤ (Fintype.card H:ℝ)/Fintype.card B) :
    ∃ h:H, ∑ b:B, (((S.filter fun x=>f h x=b).card:ℝ)-(S.card:ℝ)/Fintype.card B)^2 ≤ S.card := by
  classical
  let cnt (h:H) (b:B) : ℝ := ∑ x∈S, if f h x=b then 1 else 0
  have hcard (h:H) (b:B) : cnt h b=((S.filter fun x=>f h x=b).card:ℝ) := by
    unfold cnt
    rw [←sum_filter]
    simp
  have hmass (h:H) : ∑ b:B,cnt h b=S.card := by
    unfold cnt
    rw [sum_comm]
    simp
  have hsecond (h:H) : ∑ b:B,(cnt h b)^2 =
      ∑ x∈S,∑ y∈S,if f h x=f h y then (1:ℝ) else 0 := by
    unfold cnt
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [sum_eq_single (f h x)]
    · by_cases he:f h x=f h y <;> simp [he,eq_comm]
    · intro b hb hbx
      simp [Ne.symm hbx]
    · simp
  let n : ℝ := S.card
  let q : ℝ := Fintype.card B
  let m : ℝ := Fintype.card H
  have hq : q>0 := by positivity
  have hs (h:H) : ∑ b:B,(cnt h b-n/q)^2=(∑ b:B,(cnt h b)^2)-n^2/q := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
    rw [hmass]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change _-2*n*(n/q)+q*(n/q)^2=_-n^2/q
    field_simp
    ring
  have hh : (∑ h:H,∑ x∈S,∑ y∈S,if f h x=f h y then (1:ℝ) else 0)≤ m*n+m*n^2/q := by
    rw [sum_comm]
    calc
      _=∑ x∈S,∑ y∈S,∑ h:H,if f h x=f h y then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
      _ ≤ ∑ x∈S,∑ y∈S,((if x=y then m else 0)+m/q) := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        by_cases he:x=y
        · subst y
          simp [m]
          exact div_nonneg (by positivity) hq.le
        · simp [he]
          simpa [m,q] using hc x hx y hy he
      _=m*n+m*n^2/q := by
        simp_rw [sum_add_distrib]
        simp [sum_ite_eq',n,m]
        ring
  have hv : (∑ h:H,∑ b:B,(cnt h b-n/q)^2)≤ m*n := by
    simp_rw [hs,hsecond]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change _-m*(n^2/q)≤ m*n
    calc
      _ ≤ (m*n+m*n^2/q)-m*(n^2/q) := sub_le_sub_right hh _
      _=_ := by ring
  by_contra! hn
  have ht := sum_lt_sum_of_nonempty (s:=univ) (f:=fun _:H=>(S.card:ℝ))
    (g:=fun h=>∑ b:B,(cnt h b-n/q)^2) univ_nonempty (fun h _=>by
      simp_rw [hcard]
      exact hn h)
  simp at ht
  exact (not_lt_of_ge hv) ht

theorem row_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d e r:K) (hn:d≠0∨e≠0) :
    (∑ ab:K×K,if ab.1*d+ab.2*e=r then (1:ℝ) else 0)=Fintype.card K := by
  classical
  rw [Fintype.sum_prod_type]
  rcases hn with hd|he
  · rw [sum_comm]
    have h (b:K) : (∑ a:K,if a*d+b*e=r then (1:ℝ) else 0)=1 := by
      rw [sum_eq_single ((r-b*e)/d)]
      · have heq : (r-b*e)/d*d+b*e=r := by field_simp <;> ring
        simp [heq]
      · intro a ha hne
        have hh : a*d+b*e≠r := by
          intro h
          apply hne
          apply (eq_div_iff hd).2
          linear_combination h
        simp [hh]
      · simp
    simp [h]
  · have h (a:K) : (∑ b:K,if a*d+b*e=r then (1:ℝ) else 0)=1 := by
      rw [sum_eq_single ((r-a*d)/e)]
      · have heq : a*d+(r-a*d)/e*e=r := by field_simp <;> ring
        simp [heq]
      · intro b hb hne
        have hh : a*d+b*e≠r := by
          intro h
          apply hne
          apply (eq_div_iff he).2
          linear_combination h
        simp [hh]
      · simp
    simp [h]

theorem select_base {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Fin 3→K)) (hS : S.Nonempty) :
    ∃ a b:K, ((((univ : Finset K).filter fun t=>
      ((S.filter fun x=>x 0+a*x 1+b*x 2=t).card:ℝ)<(S.card:ℝ)/(2*Fintype.card K)).card:ℝ)*S.card
      ≤4*(Fintype.card K:ℝ)^2) := by
  classical
  let f (h:K×K) (x:Fin 3→K) := x 0+h.1*x 1+h.2*x 2
  have hc (x y:Fin 3→K) (hxy:x≠y) :
      (∑ h:K×K,if f h x=f h y then (1:ℝ) else 0) ≤ (Fintype.card (K×K):ℝ)/Fintype.card K := by
    by_cases hn:x 1=y 1 ∧ x 2=y 2
    · have h0:x 0≠y 0 := by
        intro he
        apply hxy
        funext i
        fin_cases i
        · exact he
        · exact hn.1
        · exact hn.2
      have hh (ab:K×K) : f ab x≠f ab y := by simpa [f,hn.1,hn.2] using h0
      simp [hh]
    · have h12 : x 1-y 1≠0∨x 2-y 2≠0 := by
        by_contra! h
        exact hn ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2⟩
      have he (ab:K×K) : f ab x=f ab y ↔
          ab.1*(x 1-y 1)+ab.2*(x 2-y 2)=y 0-x 0 := by
        unfold f
        constructor <;> intro h <;> linear_combination h
      simp_rw [he,row_count _ _ _ h12,Fintype.card_prod,Nat.cast_mul]
      have hq:(Fintype.card K:ℝ)≠0 := by positivity
      field_simp <;> norm_num
  obtain ⟨ab,hv⟩ := balanced_hash S f (fun x _ y _ hxy=>hc x y hxy)
  refine ⟨ab.1,ab.2,?_⟩
  let n:ℝ := S.card
  let q:ℝ := Fintype.card K
  have hn : 0<n := by dsimp [n]; exact_mod_cast hS.card_pos
  have hq : 0<q := by positivity
  let w (t:K) : ℝ := (S.filter fun x=>f ab x=t).card
  let bad := univ.filter fun t:K=>w t<n/(2*q)
  have hbad (t:K) (ht:t∈bad) : (n/(2*q))^2 ≤ (w t-n/q)^2 := by
    have hh := (mem_filter.mp ht).2
    have h2 : n/(2*q) ≤ n/q-w t := by
      have heq:n/q=2*(n/(2*q)) := by field_simp <;> ring
      linarith
    have h0:0 ≤ n/(2*q) := by positivity
    nlinarith
  have hb : (bad.card:ℝ)*(n/(2*q))^2 ≤ n := by
    calc
      _=∑ _t∈bad,(n/(2*q))^2 := by simp
      _ ≤ ∑ t∈bad,(w t-n/q)^2 := sum_le_sum hbad
      _ ≤ ∑ t:K,(w t-n/q)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
      _ ≤ n := hv
  have hq2 : (0:ℝ)<4*q^2 := by positivity
  have h := (div_le_iff₀ hq2).mp (show (bad.card:ℝ)*n^2/(4*q^2) ≤ n by
    convert hb using 1 <;> field_simp <;> ring)
  change (bad.card:ℝ)*n ≤ 4*q^2
  apply (le_of_mul_le_mul_right ?_ hn)
  nlinarith


theorem uniform_slices {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (S:Finset (Fin 3→K)) (hS:16*Fintype.card K ≤ S.card)
    (k:ℕ) (hk:(k:ℝ) ≤ (S.card:ℝ)/(2*Fintype.card K)) :
    ∃ (a b:K) (D:K→Finset (Fin 3→K)),
      (∀ t,D t⊆S.filter (fun x=>x 0+a*x 1+b*x 2=t)) ∧
      (∀ t,(D t).card=k∨(D t).card=0) ∧
      4*(univ.filter fun t=>(D t).card≠k).card ≤ Fintype.card K := by
  classical
  have hne:S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hS)
  obtain ⟨a,b,hbad⟩ := select_base S hne
  let T (t:K) := S.filter fun x=>x 0+a*x 1+b*x 2=t
  have hsub (t:K) : ∃ W:Finset (Fin 3→K), W⊆T t ∧
      (k ≤ (T t).card→W.card=k) ∧ (¬k ≤ (T t).card→W.card=0) := by
    by_cases hh:k ≤ (T t).card
    · obtain ⟨W,hW,hWc⟩ := exists_subset_card_eq hh
      exact ⟨W,hW,fun _=>hWc,fun h=>False.elim (h hh)⟩
    · exact ⟨∅,empty_subset _,fun h=>False.elim (hh h),by simp⟩
  choose D hD hDk hDz using hsub
  refine ⟨a,b,D,hD,?_,?_⟩
  · intro t
    by_cases h:k ≤ (T t).card
    · exact Or.inl (hDk t h)
    · exact Or.inr (hDz t h)
  · let M := univ.filter fun t=>(D t).card≠k
    have hle:M.card ≤ (univ.filter fun t=>((T t).card:ℝ)<(S.card:ℝ)/(2*Fintype.card K)).card := by
      apply card_le_card
      intro t ht
      have hn := (mem_filter.mp ht).2
      have hf:(T t).card<k := by
        by_contra! h
        exact hn (hDk t h)
      exact mem_filter.mpr ⟨mem_univ _,(show ((T t).card:ℝ)<k by exact_mod_cast hf).trans_le hk⟩
    have hMn : (M.card:ℝ)*S.card ≤ 4*(Fintype.card K:ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)).trans hbad
    have hh : (16:ℝ)*Fintype.card K ≤ S.card := by exact_mod_cast hS
    have hp : (M.card:ℝ)*(16*Fintype.card K) ≤ 4*(Fintype.card K:ℝ)^2 :=
      (mul_le_mul_of_nonneg_left hh (by positivity)).trans hMn
    have hf : (4:ℝ)*M.card ≤ Fintype.card K := by
      apply (le_of_mul_le_mul_right ?_ (show 0<4*(Fintype.card K:ℝ) by positivity))
      nlinarith only [hp]
    exact_mod_cast hf

theorem shared_slice_projection {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b:K) (D:K→Finset (Fin 3→K)) (k:ℕ)
    (hslice : ∀ t,∀ x∈D t,x 0+a*x 1+b*x 2=t)
    (hD : ∀ t,(D t).card ≤ k) :
    ∃ c:K,(univ.filter fun t=>¬Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (D t:Set _)).card ≤ k^2 := by
  classical
  let badS (t:K) := univ.filter fun c:K=>¬Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (D t:Set _)
  have hbadS (t:K) : (badS t).card ≤ (D t).card^2 := by
    have hw (c:K) (hc:c∈badS t) :
        ∃ u∈D t,∃ v∈D t,u≠v∧u 1+c*u 2=v 1+c*v 2 := by
      have hn := (mem_filter.mp hc).2
      unfold Set.InjOn at hn
      push Not at hn
      obtain ⟨u,hu,v,hv,he,hne⟩ := hn
      exact ⟨u,hu,v,hv,hne,he⟩
    have hc (c:K) : c∈badS t→∃ z:(Fin 3→K)×(Fin 3→K),
        z∈D t×ˢD t ∧ z.1≠z.2 ∧ z.1 1+c*z.1 2=z.2 1+c*z.2 2 := by
      intro hc
      obtain ⟨u,hu,v,hv,hne,he⟩ := hw c hc
      exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,hne,he⟩
    let pick (c:K) := if h:c∈badS t then Classical.choose (hc c h) else (0,0)
    have hpick (c:K) (h:c∈badS t) : pick c∈D t×ˢD t ∧
        (pick c).1≠(pick c).2 ∧ (pick c).1 1+c*(pick c).1 2=(pick c).2 1+c*(pick c).2 2 := by
      simpa [pick,h] using Classical.choose_spec (hc c h)
    have hcard : (badS t).card ≤ (D t×ˢD t).card := by
      apply card_le_card_of_injOn pick
      · intro c h
        exact (hpick c h).1
      · intro c hc d hd he
        obtain ⟨hmem,hne,h1⟩ := hpick c hc
        have h2 := (hpick d hd).2.2
        rw [←he] at h2
        let u := (pick c).1
        let v := (pick c).2
        change u 1+c*u 2=v 1+c*v 2 at h1
        change u 1+d*u 2=v 1+d*v 2 at h2
        have hu := hslice t u (mem_product.mp hmem).1
        have hv := hslice t v (mem_product.mp hmem).2
        have huv2 : u 2≠v 2 := by
          intro he2
          have he1 : u 1=v 1 := by rw [he2] at h1; exact add_right_cancel h1
          have he0 : u 0=v 0 := by rw [he1,he2] at hu; linear_combination hu-hv
          apply hne
          funext i
          fin_cases i
          · exact he0
          · exact he1
          · exact he2
        have hcd : (c-d)*(u 2-v 2)=0 := by linear_combination h1-h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcd).resolve_right (sub_ne_zero.mpr huv2))
    simpa [pow_two] using hcard
  let badL (c:K) := univ.filter fun t:K=>¬Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (D t:Set _)
  have hsum : ∑ c:K,(badL c).card ≤ Fintype.card K*k^2 := by
    have hh : (∑ c:K,(badL c).card)=∑ t:K,(badS t).card := by
      simp only [badL,badS,card_filter]
      exact sum_comm
    rw [hh]
    calc
      _ ≤ ∑ t:K,(D t).card^2 := sum_le_sum (fun t _=>hbadS t)
      _ ≤ ∑ _t:K,k^2 := sum_le_sum (fun t _=>Nat.pow_le_pow_left (hD t) _)
      _=_ := by simp
  by_contra! h
  have hs : Fintype.card K*k^2<∑ c:K,(badL c).card := by
    rw [←show (∑ _t:K,k^2)=Fintype.card K*k^2 by simp]
    apply sum_lt_sum
    · intro c hc
      exact (h c).le
    · exact ⟨0,mem_univ _,h 0⟩
  exact (not_lt_of_ge hsum) hs

theorem remove_bad_slices {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b:K) (D:K→Finset (Fin 3→K)) (k:ℕ)
    (hslice : ∀ t,∀ x∈D t,x 0+a*x 1+b*x 2=t)
    (hD : ∀ t,(D t).card=k∨(D t).card=0)
    (hDense:4*(univ.filter fun t=>(D t).card≠k).card ≤ Fintype.card K)
    (hk : 4*k^2 ≤ Fintype.card K) :
    ∃ (c:K) (E:K→Finset (Fin 3→K)),
      (∀ t,E t⊆D t) ∧
      (∀ t,(E t).card=k∨(E t).card=0) ∧
      2*(univ.filter fun t=>(E t).card≠k).card ≤ Fintype.card K ∧
      (∀ t,Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (E t:Set _)) := by
  classical
  obtain ⟨c,hc⟩ := shared_slice_projection a b D k hslice (fun t=>(hD t).elim (fun h=>h.le) (fun h=>by omega))
  let bad := univ.filter fun t:K=>¬Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (D t:Set _)
  let E (t:K) := if t∈bad then ∅ else D t
  refine ⟨c,E,?_,?_,?_,?_⟩
  · intro t
    by_cases h:t∈bad <;> simp [E,h]
  · intro t
    by_cases h:t∈bad
    · simp [E,h]
    · simpa [E,h] using hD t
  · let M := univ.filter fun t=>(D t).card≠k
    let N := univ.filter fun t=>(E t).card≠k
    have hMN:N⊆M∪bad := by
      intro t ht
      by_cases h:t∈bad
      · exact mem_union_right _ h
      · apply mem_union_left
        simpa [N,M,E,h] using ht
    have hh := (card_le_card hMN).trans (card_union_le _ _)
    change 4*M.card ≤ _ at hDense
    change bad.card ≤ k^2 at hc
    change 2*N.card ≤ _
    omega
  · intro t
    by_cases h:t∈bad
    · simp [E,h,Set.InjOn]
    · have hh : Set.InjOn (fun x:Fin 3→K=>x 1+c*x 2) (D t:Set _) := by
        by_contra hn
        exact h (mem_filter.mpr ⟨mem_univ _,hn⟩)
      simpa [E,h] using hh

theorem union_slices {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (S:Finset (Fin 3→K)) (a b:K) (D:K→Finset (Fin 3→K)) (k:ℕ)
    (hD:∀ t,D t⊆S.filter (fun x=>x 0+a*x 1+b*x 2=t))
    (hcard:∀ t,(D t).card=k∨(D t).card=0)
    (hDense:2*(univ.filter fun t=>(D t).card≠k).card ≤ Fintype.card K) :
    ∃ T:Finset (Fin 3→K),T⊆S ∧
      (∀ t,T.filter (fun x=>x 0+a*x 1+b*x 2=t)=D t) ∧
      Fintype.card K*k ≤ 2*T.card := by
  classical
  let T := univ.biUnion D
  have hf (t:K) : T.filter (fun x=>x 0+a*x 1+b*x 2=t)=D t := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxT,hxt⟩ := mem_filter.mp hx
      obtain ⟨s,hs,hxs⟩ := mem_biUnion.mp hxT
      have he := (mem_filter.mp (hD s hxs)).2
      have hst:s=t := he.symm.trans hxt
      simpa [hst] using hxs
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,mem_univ _,hx⟩,(mem_filter.mp (hD t hx)).2⟩
  have hT : T⊆S := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hD t hxt)).1
  have hTc:T.card=∑ t:K,(D t).card := by
    rw [card_eq_sum_card_fiberwise (f:=fun x=>x 0+a*x 1+b*x 2) (t:=univ) (fun _ _=>mem_univ _)]
    simp_rw [hf]
  let G := univ.filter fun t=>(D t).card=k
  have hG : Fintype.card K ≤ 2*G.card := by
    have hh := card_filter_add_card_filter_not (s:=(univ:Finset K)) (p:=fun t=>(D t).card=k)
    simp only [card_univ] at hh
    change G.card+(univ.filter fun t=>(D t).card≠k).card=Fintype.card K at hh
    omega
  have hg : G.card*k ≤ T.card := by
    rw [hTc]
    calc
      _=∑ t∈G,(D t).card := by
        rw [show (∑ t∈G,(D t).card)=∑ _t∈G,k from sum_congr rfl (fun t ht=>(mem_filter.mp ht).2)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  refine ⟨T,hT,hf,?_⟩
  calc
    _ ≤ (2*G.card)*k := Nat.mul_le_mul_right _ hG
    _=2*(G.card*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2

/-! Triangular linear transformations preserve the exact Green68 H1 conditions. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2
open MvPolynomial Finset

theorem affine_equiv_collinear {K : Type*} [Field K] {d:ℕ}
    (f : (Fin d→K) ≃ (Fin d→K)) (D : (Fin d→K)→(Fin d→K))
    (hl : ∀ x v (t : K), f (x+t • v)=f x+t • D v)
    (S : Set (Fin d→K)) (hS : Collinear K S) : Collinear K (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hS
  · rw [collinear_iff_of_mem ha] at hS
    obtain ⟨v,hv⟩ := hS
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨f a,D v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s • v+a at hs
    have hx' : x=a+s • v := by simpa [add_comm] using hs
    refine ⟨s,?_⟩
    change f x=s • D v+f a
    rw [hx',hl,add_comm]

theorem affine_equiv_cap {K : Type*} [Field K] {d:ℕ}
    (f : (Fin d→K) ≃ (Fin d→K)) (D : (Fin d→K)→(Fin d→K))
    (hl : ∀ x v (t : K), f.symm (x+t • v)=f.symm x+t • D v)
    (B : Finset (Fin d→K)) (cap : ∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin d→K))) :
    ∀ S⊆B.map f.toEmbedding,S.card=3 → ¬ Collinear K (S : Set (Fin d→K)) := by
  classical
  intro S hS hcard hcol
  let T:=S.map f.symm.toEmbedding
  have hT : T⊆B := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_map.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_map.mp (hS hy)
    have he : f z=y:=hzy
    have he' : f.symm y=x:=hxy
    rw [←he,f.symm_apply_apply] at he'
    simpa [←he'] using hz
  apply cap T hT (by simpa [T] using hcard)
  have h := affine_equiv_collinear f.symm D hl (S : Set (Fin d→K)) hcol
  simpa [T] using h

theorem bind_affine_degree_le {K:Type*} [Field K] {σ τ:Type*}
    (g : σ→MvPolynomial τ K) (hg : ∀ i,(g i).totalDegree ≤ 1) (P:MvPolynomial σ K) :
    (bind₁ g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i hi
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

theorem transform_slices (p:ℕ) [Fact p.Prime] (S:Finset (Fin 3→ZMod p)) (a b c:ZMod p)
    (hcap:Green68.MeetsLinesInAtMost 2 S) (A:ℕ)
    (hC:∀ F:MvPolynomial (Fin 3) (ZMod p), F≠0→F.totalDegree ≤ 3→
      (S.filter fun x=>eval x F=0).card^4 ≤ A*p*S.card^3) :
    ∃ T:Finset (Fin 3→ZMod p),T.card=S.card ∧ Green68.MeetsLinesInAtMost 2 T ∧
      (∀ F:MvPolynomial (Fin 3) (ZMod p), F≠0→F.totalDegree ≤ 3→
        (T.filter fun x=>eval x F=0).card^4 ≤ A*p*T.card^3) ∧
      (∀ t,(T.filter fun x=>x 0=t).card=(S.filter fun x=>x 0+a*x 1+b*x 2=t).card) ∧
      ((∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1+c*x 2)
        ((S.filter fun x=>x 0+a*x 1+b*x 2=t):Set _)) →
        ∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1) ((T.filter fun x=>x 0=t):Set _)) := by
  classical
  let E : (Fin 3→ZMod p) ≃ (Fin 3→ZMod p) := {
    toFun := fun x=>![x 0+a*x 1+b*x 2,x 1+c*x 2,x 2]
    invFun := fun y=>![y 0-a*y 1+(a*c-b)*y 2,y 1-c*y 2,y 2]
    left_inv := by intro x; funext i; fin_cases i <;> simp <;> ring
    right_inv := by intro x; funext i; fin_cases i <;> simp <;> ring }
  let T:=S.map E.toEmbedding
  have hline : ∀ x v (t:ZMod p), E.symm (x+t • v)=E.symm x+t • E.symm v := by
    intro x v t
    funext i
    fin_cases i <;> simp [E] <;> ring
  refine ⟨T,card_map _,affine_equiv_cap E E.symm hline S hcap,?_,?_,?_⟩
  · intro F hF hd
    let g : Fin 3→MvPolynomial (Fin 3) (ZMod p) := ![X 0+C a*X 1+C b*X 2,X 1+C c*X 2,X 2]
    let q : Fin 3→MvPolynomial (Fin 3) (ZMod p) := ![X 0-C a*X 1+C (a*c-b)*X 2,X 1-C c*X 2,X 2]
    have hg : ∀ i,(g i).totalDegree ≤ 1 := by
      intro i
      fin_cases i
      · change (X 0+C a*X 1+C b*X 2 : MvPolynomial (Fin 3) (ZMod p)).totalDegree ≤ 1
        apply (totalDegree_add _ _).trans
        refine max_le ?_ ((totalDegree_mul _ _).trans (by simp))
        apply (totalDegree_add _ _).trans
        exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))
      · change (X 1+C c*X 2 : MvPolynomial (Fin 3) (ZMod p)).totalDegree ≤ 1
        apply (totalDegree_add _ _).trans
        exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))
      · simp [g]
    have hcomp : (fun i=>bind₁ q (g i))=X := by
      funext i
      fin_cases i <;> simp [g,q,bind₁_X_right,map_add,map_mul,map_sub] <;> ring
    have hn : bind₁ g F≠0 := by
      intro hz
      apply hF
      have hh := congrArg (fun P=>bind₁ q P) hz
      rw [bind₁_bind₁,hcomp,bind₁_X_left,map_zero] at hh
      exact hh
    have heval (x:Fin 3→ZMod p) : eval x (bind₁ g F)=eval (E x) F := by
      change eval₂Hom (RingHom.id _) x _=_
      rw [eval₂Hom_bind₁]
      change eval (fun i=>eval x (g i)) F=_
      congr 2
      funext i
      fin_cases i <;> simp [g,E]
    have hset : T.filter (fun y=>eval y F=0) =
        (S.filter fun x=>eval x (bind₁ g F)=0).map E.toEmbedding := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyT,hyF⟩:=mem_filter.mp hy
        obtain ⟨x,hx,rfl⟩:=mem_map.mp hyT
        exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(heval x).trans hyF⟩,rfl⟩
      · intro hy
        obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
        obtain ⟨hxS,hxF⟩:=mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_map.mpr ⟨x,hxS,rfl⟩,(heval x).symm.trans hxF⟩
    rw [hset,card_map,show T.card=S.card from card_map _]
    exact hC _ hn ((bind_affine_degree_le g hg F).trans hd)
  · intro t
    have hset : T.filter (fun y=>y 0=t) =
        (S.filter fun x=>x 0+a*x 1+b*x 2=t).map E.toEmbedding := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyT,hy0⟩:=mem_filter.mp hy
        obtain ⟨x,hx,rfl⟩:=mem_map.mp hyT
        exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hy0⟩,rfl⟩
      · intro hy
        obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
        obtain ⟨hxS,hx0⟩:=mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_map.mpr ⟨x,hxS,rfl⟩,hx0⟩
    rw [hset,card_map]
  · intro hproj t y hy z hz he
    have hy' : y∈T.filter (fun x=>x 0=t):=hy
    have hz' : z∈T.filter (fun x=>x 0=t):=hz
    obtain ⟨hyT,hy0⟩:=mem_filter.mp hy'
    obtain ⟨hzT,hz0⟩:=mem_filter.mp hz'
    obtain ⟨u,hu,rfl⟩:=mem_map.mp hyT
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hzT
    have hu' : u∈S.filter (fun x=>x 0+a*x 1+b*x 2=t):=mem_filter.mpr ⟨hu,hy0⟩
    have hv' : v∈S.filter (fun x=>x 0+a*x 1+b*x 2=t):=mem_filter.mpr ⟨hv,hz0⟩
    exact congrArg E (hproj t hu' hv' he)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2
open Finset MvPolynomial

theorem uniform_subcap (p:ℕ) [Fact p.Prime] (S:Finset (Fin 3→ZMod p))
    (hS:16*p ≤ S.card) :
    let k:=S.card/(2*p)
    ∃ (a b c:ZMod p) (T:Finset (Fin 3→ZMod p)),
      T⊆S ∧ S.card ≤ 8*T.card ∧
      (∀ t,(T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card=k ∨
        (T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card=0) ∧
      2*(univ.filter fun t:ZMod p=>
        (T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card≠k).card ≤ p ∧
      (4*k^2 ≤ p→∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1+c*x 2)
        ((T.filter fun x=>x 0+a*x 1+b*x 2=t):Set _)) := by
  classical
  let k:=S.card/(2*p)
  have hk : (k:ℝ) ≤ (S.card:ℝ)/(2*Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    apply (le_div_iff₀ (by have := (Fact.out : p.Prime).pos; positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self S.card (2*p)
  have hkn : S.card ≤ 2*p*(k+1) := by
    have hmod:=Nat.mod_lt S.card (show 0<2*p by have := (Fact.out : p.Prime).pos; positivity)
    have heq:=Nat.mod_add_div S.card (2*p)
    change S.card ≤ 2*p*(S.card/(2*p)+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hkpos : 1 ≤ k := by
    apply (Nat.le_div_iff_mul_le (by have := (Fact.out : p.Prime).pos; positivity : 0<2*p)).mpr
    omega
  have hn4 : S.card ≤ 4*p*k := by
    calc
      _ ≤ 2*p*(k+1) := hkn
      _ ≤ 2*p*(2*k) := Nat.mul_le_mul_left _ (by omega)
      _=_ := by ring
  obtain ⟨a,b,D,hD,hDcard,hDdense⟩ := uniform_slices S (by simpa [ZMod.card] using hS) k hk
  have hfinish (c:ZMod p) (E:ZMod p→Finset (Fin 3→ZMod p))
      (hE:∀ t,E t⊆S.filter (fun x=>x 0+a*x 1+b*x 2=t))
      (hEcard:∀ t,(E t).card=k∨(E t).card=0)
      (hEdense:2*(univ.filter fun t=>(E t).card≠k).card ≤ Fintype.card (ZMod p))
      (hproj:4*k^2 ≤ p→∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1+c*x 2) (E t:Set _)) :
      ∃ (a b c:ZMod p) (T:Finset (Fin 3→ZMod p)),
        T⊆S ∧ S.card ≤ 8*T.card ∧
        (∀ t,(T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card=k∨
          (T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card=0) ∧
        2*(univ.filter fun t:ZMod p=>
          (T.filter (fun x=>x 0+a*x 1+b*x 2=t)).card≠k).card ≤ p ∧
        (4*k^2 ≤ p→∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1+c*x 2)
          ((T.filter fun x=>x 0+a*x 1+b*x 2=t):Set _)) := by
    obtain ⟨T,hT,hf,hmass⟩ := union_slices S a b E k hE hEcard hEdense
    have hnT : S.card ≤ 8*T.card := by
      rw [ZMod.card] at hmass
      calc
        _ ≤ 4*p*k := hn4
        _=4*(p*k) := by ring
        _ ≤ 4*(2*T.card) := Nat.mul_le_mul_left _ hmass
        _=_ := by ring
    refine ⟨a,b,c,T,hT,hnT,?_,?_,?_⟩
    · intro t
      rw [hf]
      exact hEcard t
    · simp_rw [hf]
      simpa [ZMod.card] using hEdense
    · intro h t
      rw [hf]
      exact hproj h t
  by_cases hthin:4*k^2 ≤ p
  · have hs : ∀ t,∀ x∈D t,x 0+a*x 1+b*x 2=t := fun t x hx=>(mem_filter.mp (hD t hx)).2
    obtain ⟨c,E,hsub,hEcard,hEdense,hEp⟩ := remove_bad_slices a b D k hs hDcard hDdense
      (by simpa [ZMod.card] using hthin)
    exact hfinish c E (fun t=>(hsub t).trans (hD t)) hEcard hEdense (fun _=>hEp)
  · exact hfinish 0 D hD hDcard (by omega) (fun h=>False.elim (hthin h))

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2
open Finset MvPolynomial

-- Thin uniform graph fibres, after one global triangular linear transformation.
private def OldThin : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ (B:Finset (Fin 3→ZMod p)) (k:ℕ), Green68.MeetsLinesInAtMost 2 B →
      (∀ t,(B.filter (fun x=>x 0=t)).card=k∨(B.filter (fun x=>x 0=t)).card=0) →
      2*(univ.filter fun t:ZMod p=>(B.filter (fun x=>x 0=t)).card≠k).card ≤ p →
      4*k^2 ≤ p →
      (∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1) ((B.filter fun x=>x 0=t):Set _)) →
      (∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3 →
        (B.filter fun x=>eval x F=0).card^4 ≤ K*p*B.card^3) →
      (k:ℝ) ≤ C*(p:ℝ)^ε

-- Thick uniform planar fibres (no graph condition required).
private def OldThick : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ (B:Finset (Fin 3→ZMod p)) (k:ℕ), Green68.MeetsLinesInAtMost 2 B →
      (∀ t,(B.filter (fun x=>x 0=t)).card=k∨(B.filter (fun x=>x 0=t)).card=0) →
      2*(univ.filter fun t:ZMod p=>(B.filter (fun x=>x 0=t)).card≠k).card ≤ p →
      p<4*k^2 →
      (∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3 →
        (B.filter fun x=>eval x F=0).card^4 ≤ K*p*B.card^3) →
      (k:ℝ) ≤ C*(p:ℝ)^ε

theorem uniform_target : OldThin → OldThick →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2.H1 := by
  classical
  intro h1 h2 K ε hε
  obtain ⟨C1,hC1⟩:=h1 (512*K) ε hε
  obtain ⟨C2,hC2⟩:=h2 (512*K) ε hε
  let R:=max (max C1 C2) 0
  refine ⟨max 16 (2*(R+1)),?_⟩
  intro p hp B hcap hC
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp0:(0:ℝ)<p := by exact_mod_cast hp.out.pos
  have hpow:1 ≤ (p:ℝ)^ε := Real.one_le_rpow hp1 hε.le
  have hbase:(p:ℝ)^(1+ε)=(p:ℝ)*(p:ℝ)^ε := by rw [Real.rpow_add hp0,Real.rpow_one]
  rw [hbase]
  by_cases hsmall:B.card<16*p
  · have hh:(B.card:ℝ) ≤ 16*(p:ℝ) := by exact_mod_cast hsmall.le
    calc
      _ ≤ 16*(p:ℝ) := hh
      _ ≤ 16*((p:ℝ)*(p:ℝ)^ε) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hp0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hn:16*p ≤ B.card := Nat.le_of_not_gt hsmall
    let k:=B.card/(2*p)
    obtain ⟨a,b,c,S,hS,hnS,hScard,hSdense,hSproj⟩ := uniform_subcap p B hn
    have hcapS:Green68.MeetsLinesInAtMost 2 S := fun V hV=>hcap V (hV.trans hS)
    have hCS (F:MvPolynomial (Fin 3) (ZMod p)) (hF:F≠0) (hd:F.totalDegree ≤ 3) :
        (S.filter fun x=>eval x F=0).card^4 ≤ (512*K)*p*S.card^3 := by
      have hcard : (S.filter fun x=>eval x F=0).card ≤ (B.filter fun x=>eval x F=0).card :=
        card_le_card (fun x hx=>mem_filter.mpr ⟨hS (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      calc
        _ ≤ (B.filter fun x=>eval x F=0).card^4 := Nat.pow_le_pow_left hcard 4
        _ ≤ K*p*B.card^3 := hC F hF hd
        _ ≤ K*p*(8*S.card)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnS 3)
        _=_ := by ring
    obtain ⟨T,hTcard,hTcap,hTC,hTslice,hTproj⟩ := transform_slices p S a b c hcapS (512*K) hCS
    have hTuniform:∀ t,(T.filter (fun x=>x 0=t)).card=k∨(T.filter (fun x=>x 0=t)).card=0 := by
      intro t
      rw [hTslice]
      exact hScard t
    have hTdense:2*(univ.filter fun t:ZMod p=>(T.filter (fun x=>x 0=t)).card≠k).card ≤ p := by
      simp_rw [hTslice]
      exact hSdense
    have hK:(k:ℝ) ≤ R*(p:ℝ)^ε := by
      by_cases hthin:4*k^2 ≤ p
      · have hh:=hC1 p T k hTcap hTuniform hTdense hthin (hTproj (hSproj hthin)) hTC
        exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_left C1 C2).trans (le_max_left _ _)) (by positivity))
      · have hh:=hC2 p T k hTcap hTuniform hTdense (Nat.lt_of_not_ge hthin) hTC
        exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_right C1 C2).trans (le_max_left _ _)) (by positivity))
    have hnK : B.card ≤ 2*p*(k+1) := by
      have hmod:=Nat.mod_lt B.card (show 0<2*p by have := (Fact.out : p.Prime).pos; positivity)
      have heq:=Nat.mod_add_div B.card (2*p)
      change B.card ≤ 2*p*(B.card/(2*p)+1)
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hnKr : (B.card:ℝ) ≤ 2*(p:ℝ)*((k:ℝ)+1) := by exact_mod_cast hnK
    calc
      _ ≤ 2*(p:ℝ)*((k:ℝ)+1) := hnKr
      _ ≤ 2*(p:ℝ)*((R+1)*(p:ℝ)^ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hK,hpow]
      _=2*(R+1)*((p:ℝ)*(p:ℝ)^ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)



/- Fixed K=1 thin inverse theorem. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ (B:Finset (Fin 3→ZMod p)) (k:ℕ), Green68.MeetsLinesInAtMost 2 B →
      (∀ t,(B.filter (fun x=>x 0=t)).card=k∨(B.filter (fun x=>x 0=t)).card=0) →
      2*(univ.filter fun t:ZMod p=>(B.filter (fun x=>x 0=t)).card≠k).card ≤ p →
      4*k^2 ≤ p →
      (∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1) ((B.filter fun x=>x 0=t):Set _)) →
      (∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3 →
        (B.filter fun x=>eval x F=0).card^4 ≤ p*B.card^3) →
      (k:ℝ) ≤ C*(p:ℝ)^ε


/- Independent thick-to-thin uniformly sampled subcap. -/
def H2 : Prop :=
  ∀ (p:ℕ) [Fact p.Prime]
    (B:Finset (Fin 3→ZMod p)) (k K:ℕ)
    (hp:64 ≤ p) (hcap:Green68.MeetsLinesInAtMost 2 B)
    (hu:∀ t,(B.filter fun x=>x 0=t).card=k∨(B.filter fun x=>x 0=t).card=0)
    (hd:2*(univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card≠k).card ≤ p)
    (hk:p<4*k^2)
    (hC:∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3→
      (B.filter fun x=>eval x F=0).card^4 ≤ K*p*B.card^3)
    (htail:(p:ℝ)^64*Real.exp (-(p:ℝ)/2)<1),
    let l:=p.sqrt/4
    ∃ T:Finset (Fin 3→ZMod p),T⊆B ∧ Green68.MeetsLinesInAtMost 2 T ∧
      (∀ t,(T.filter fun x=>x 0=t).card=l∨(T.filter fun x=>x 0=t).card=0) ∧
      2*(univ.filter fun t:ZMod p=>(T.filter fun x=>x 0=t).card≠l).card ≤ p ∧
      4*l^2 ≤ p ∧
      (∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1) ((T.filter fun x=>x 0=t):Set _)) ∧
      (∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3→
        (T.filter fun x=>eval x F=0).card^4 ≤ (24^4*max K 1)*p*T.card^3)

/- Independent thin-to-fixed-K=1 uniformly sampled subcap. -/
def H3 : Prop :=
  ∀ (p:ℕ) [Fact p.Prime]
    (B:Finset (Fin 3→ZMod p)) (k K:ℕ)
    (hk64:64 ≤ k) (hklarge:(24^4*K)^2 ≤ k) (hcap:Green68.MeetsLinesInAtMost 2 B)
    (hu:∀ t,(B.filter fun x=>x 0=t).card=k∨(B.filter fun x=>x 0=t).card=0)
    (hd:2*(univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card≠k).card ≤ p)
    (hk:k ≤ p)
    (hC:∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3→
      (B.filter fun x=>eval x F=0).card^4 ≤ K*p*B.card^3)
    (htail:(p:ℝ)^64*Real.exp (-(p:ℝ)/2)<1),
    let l:=k.sqrt/4
    ∃ T:Finset (Fin 3→ZMod p),T⊆B ∧ Green68.MeetsLinesInAtMost 2 T ∧
      (∀ t,(T.filter fun x=>x 0=t).card=l∨(T.filter fun x=>x 0=t).card=0) ∧
      2*(univ.filter fun t:ZMod p=>(T.filter fun x=>x 0=t).card≠l).card ≤ p ∧
      4*l^2 ≤ p ∧
      (∀ t,Set.InjOn (fun x:Fin 3→ZMod p=>x 1) ((T.filter fun x=>x 0=t):Set _)) ∧
      (∀ F:MvPolynomial (Fin 3) (ZMod p),F≠0→F.totalDegree ≤ 3→
        (T.filter fun x=>eval x F=0).card^4 ≤ p*T.card^3)

theorem eventually_tail :
    ∃ P:ℕ,∀ p:ℕ,P ≤ p→(p:ℝ)^64*Real.exp (-(p:ℝ)/2)<1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 64 (1/2) (by norm_num)
  have he : ∀ᶠ x:ℝ in Filter.atTop, x^((64:ℝ))*Real.exp (-(1/2)*x)<1 :=
    h.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp he
  obtain ⟨P,hP⟩ := exists_nat_gt R
  refine ⟨P,?_⟩
  intro p hp
  have hx : R ≤ (p:ℝ) := hP.le.trans (by exact_mod_cast hp)
  have hh:=hR p hx
  rw [show ((64:ℝ))=(64:ℕ) by norm_num,Real.rpow_natCast] at hh
  convert hh using 1 <;> ring

theorem prime_bound_of_thin_bound (p:ℕ) (hp:0<p) (R:ℝ) (hR:0 ≤ R)
    (h:((p.sqrt/4:ℕ):ℝ) ≤ R*(p:ℝ)^(1/4:ℝ)) :
    (p:ℝ) ≤ 256*(R+1)^4 := by
  let l:=p.sqrt/4
  have hmod:=Nat.mod_lt p.sqrt (by decide : 0<4)
  have heq:=Nat.mod_add_div p.sqrt 4
  have hs:p.sqrt+1 ≤ 4*l+4 := by
    dsimp [l]
    omega
  have hpL:p ≤ (4*l+4)^2 := (Nat.lt_succ_sqrt' p).le.trans (Nat.pow_le_pow_left hs 2)
  have hpLR:(p:ℝ) ≤ (4*(l:ℝ)+4)^2 := by exact_mod_cast hpL
  let t:ℝ := (p:ℝ)^(1/4:ℝ)
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0:(0:ℝ)<p := by exact_mod_cast hp
  have ht:1 ≤ t := Real.one_le_rpow hp1 (by norm_num)
  have ht4:t^4=(p:ℝ) := by
    dsimp [t]
    rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]
    norm_num
  have hlin:4*(l:ℝ)+4 ≤ 4*(R+1)*t := by
    change (l:ℝ) ≤ R*t at h
    nlinarith
  have hpT:(p:ℝ) ≤ (4*(R+1)*t)^2 := hpLR.trans (pow_le_pow_left₀ (by positivity) hlin 2)
  apply (le_of_mul_le_mul_right ?_ hp0)
  calc
    (p:ℝ)*p=(p:ℝ)^2 := by ring
    _ ≤ ((4*(R+1)*t)^2)^2 := pow_le_pow_left₀ hp0.le hpT 2
    _=256*(R+1)^4*p := by rw [←ht4]; ring

theorem recover_k_from_root (p k:ℕ) (hp:0<p) (ε R:ℝ) (hε:0<ε) (hR:0 ≤ R)
    (h:((k.sqrt/4:ℕ):ℝ) ≤ R*(p:ℝ)^(ε/2)) :
    (k:ℝ) ≤ 16*(R+1)^2*(p:ℝ)^ε := by
  let l:=k.sqrt/4
  have hmod:=Nat.mod_lt k.sqrt (by decide : 0<4)
  have heq:=Nat.mod_add_div k.sqrt 4
  have hs:k.sqrt+1 ≤ 4*l+4 := by dsimp [l]; omega
  have hkL:k ≤ (4*l+4)^2 := (Nat.lt_succ_sqrt' k).le.trans (Nat.pow_le_pow_left hs 2)
  have hkLR:(k:ℝ) ≤ (4*(l:ℝ)+4)^2 := by exact_mod_cast hkL
  let t:ℝ := (p:ℝ)^(ε/2)
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0:(0:ℝ)<p := by exact_mod_cast hp
  have ht:1 ≤ t := Real.one_le_rpow hp1 (by linarith)
  have ht2:t^2=(p:ℝ)^ε := by
    dsimp [t]
    rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]
    congr 1
    norm_num
  have hlin:4*(l:ℝ)+4 ≤ 4*(R+1)*t := by change (l:ℝ) ≤ R*t at h; nlinarith
  calc
    _ ≤ (4*(l:ℝ)+4)^2 := hkLR
    _ ≤ (4*(R+1)*t)^2 := pow_le_pow_left₀ (by positivity) hlin 2
    _=_ := by rw [←ht2]; ring

theorem uniform_mass (p:ℕ) [Fact p.Prime] (B:Finset (Fin 3→ZMod p)) (k:ℕ)
    (hu:∀ t,(B.filter fun x=>x 0=t).card=k∨(B.filter fun x=>x 0=t).card=0)
    (hd:2*(univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card≠k).card ≤ p) :
    let G:=univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card=k
    p ≤ 2*G.card ∧ B.card=G.card*k := by
  intro G
  classical
  have hh := card_filter_add_card_filter_not (s:=(univ:Finset (ZMod p)))
      (p:=fun t=>(B.filter fun x=>x 0=t).card=k)
  simp only [card_univ,ZMod.card] at hh
  change G.card+(univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card≠k).card=p at hh
  refine ⟨by omega,?_⟩
  rw [card_eq_sum_card_fiberwise (f:=fun x=>x 0) (t:=univ) (fun _ _=>mem_univ _)]
  have hf (t:ZMod p) : (B.filter fun x=>x 0=t).card=if t∈G then k else 0 := by
    by_cases h:t∈G
    · simp [h,(mem_filter.mp h).2]
    · rw [if_neg h]
      rcases hu t with he|he
      · exact False.elim (h (mem_filter.mpr ⟨mem_univ _,he⟩))
      · exact he
  simp_rw [hf]
  rw [←sum_filter]
  simp [G]

theorem thick_from_thin (h:OldThin) (sample:H2) : OldThick := by
  classical
  intro K ε hε
  let K':ℕ := 24^4*max K 1
  obtain ⟨C,hC⟩:=h K' (1/4) (by norm_num)
  obtain ⟨P,hP⟩:=eventually_tail
  let R:=max C 0
  let M:ℝ := max (max (64:ℝ) P) (256*(R+1)^4)
  refine ⟨M^3,?_⟩
  intro p hp B k hcap hu hd hk hconc
  have hp0:0<p := hp.out.pos
  have hpR:(0:ℝ)<p := by exact_mod_cast hp0
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp0
  have hpM:(p:ℝ) ≤ M := by
    by_cases hsmall : p< max 64 P
    · have h' : (p:ℝ)≤ max (64:ℝ) P := by exact_mod_cast hsmall.le
      exact h'.trans (le_max_left _ _)
    · have hlarge:max 64 P ≤ p := Nat.le_of_not_gt hsmall
      have hp64:64 ≤ p := (le_max_left _ _).trans hlarge
      have hpP:P ≤ p := (le_max_right _ _).trans hlarge
      obtain ⟨T,hT,hTcap,hTu,hTd,hTl,hTproj,hTC⟩:=
        sample p B k K hp64 hcap hu hd hk hconc (hP p hpP)
      have hl := hC p T (p.sqrt/4) hTcap hTu hTd hTl hTproj hTC
      have hl' : ((p.sqrt/4:ℕ):ℝ) ≤ R*(p:ℝ)^(1/4:ℝ) :=
        hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      exact (prime_bound_of_thin_bound p hp0 R (le_max_right _ _) hl').trans (le_max_right _ _)
  let G:=univ.filter fun t:ZMod p=>(B.filter fun x=>x 0=t).card=k
  obtain ⟨hG,hB⟩:=uniform_mass p B k hu hd
  change p ≤ 2*G.card at hG
  change B.card=G.card*k at hB
  have hGpos:1 ≤ G.card := by omega
  have hkB:k ≤ B.card := by
    rw [hB]
    simpa using Nat.mul_le_mul_right k hGpos
  have hkp:k ≤ p^3 := hkB.trans (by simpa [Fintype.card_fun,ZMod.card] using card_le_univ B)
  have hkR:(k:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hkp
  calc
    _ ≤ (p:ℝ)^3 := hkR
    _ ≤ M^3 := pow_le_pow_left₀ hpR.le hpM 3
    _ ≤ M^3*(p:ℝ)^ε := by
      have hpow:=Real.one_le_rpow hp1 hε.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ M^3)

theorem thin_from_K1 (h:H1) (sample:H3) : OldThin := by
  classical
  intro K ε hε
  obtain ⟨C,hC⟩:=h (ε/2) (by linarith)
  obtain ⟨P,hP⟩:=eventually_tail
  let R:=max C 0
  let L:ℕ:=max 64 ((24^4*K)^2)
  let M:ℝ:=max (max (L:ℝ) P) (16*(R+1)^2)
  refine ⟨M,?_⟩
  intro p hp B k hcap hu hd hk hproj hconc
  have hp0:0<p := hp.out.pos
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp0
  have hpow:1 ≤ (p:ℝ)^ε := Real.one_le_rpow hp1 hε.le
  have hkle:k ≤ p := by
    by_cases hz:k=0
    · omega
    · have hsq:k ≤ k^2 := by simpa only [one_mul,pow_two] using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
      omega
  by_cases hsmall:k<L
  · have hh:(k:ℝ) ≤ L := by exact_mod_cast hsmall.le
    have hm:(k:ℝ) ≤ M := hh.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact hm.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (show 0 ≤ M by positivity))
  by_cases hpsmall:p<P
  · have hh:(k:ℝ) ≤ P := by exact_mod_cast hkle.trans hpsmall.le
    have hm:(k:ℝ) ≤ M := hh.trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hm.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (show 0 ≤ M by positivity))
  have hkL:L ≤ k := Nat.le_of_not_gt hsmall
  have hk64:64 ≤ k := (le_max_left _ _).trans hkL
  have hklarge:(24^4*K)^2 ≤ k := (le_max_right _ _).trans hkL
  obtain ⟨T,hT,hTcap,hTu,hTd,hTl,hTproj,hTC⟩:=
    sample p B k K hk64 hklarge hcap hu hd hkle hconc (hP p (Nat.le_of_not_gt hpsmall))
  have hl := hC p T (k.sqrt/4) hTcap hTu hTd hTl hTproj hTC
  have hl' : ((k.sqrt/4:ℕ):ℝ) ≤ R*(p:ℝ)^(ε/2) :=
    hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hk' := recover_k_from_root p k hp0 ε R hε (le_max_right _ _) hl'
  exact hk'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


theorem main : H1 → H2 → H3 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2.H1 := by
  intro h1 h2 h3
  have hthin := thin_from_K1 h1 h3
  exact uniform_target hthin (thick_from_thin hthin h2)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H1_R2

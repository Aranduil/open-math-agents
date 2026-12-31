import FormalConjectures.ErdosProblems.«1186»

-- Problem: Erdős Problem 1186 — van der Waerden
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Shortening: @mnewlin (Hales–Jewett lines with a uniform bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ab428683acba26f56c73c879732dc484ae8eff3/proofs/Erdos1186.erdos_1186.variants.van_der_waerden.lean (via LTS Wiki)
-- Source: https://www.renyi.hu/~p_erdos/1980-03.pdf#page=5 (7)

/-
Use arbitrary shifts and dilations A,D in [1,q]. Tag the resulting AP by its
original bounded b,s. Given the AP and b,s, its difference recovers D and
its first term recovers A. Thus the number of APs is at least q²/(K*M).
Retains the credited Hales–Jewett line argument and exact density conclusion.
-/

open Combinatorics Finset Filter

namespace OMA

/-- Van der Waerden inside a dilated box, with uniform bounds. -/
private theorem vdw_core (k : ℕ) (hk : 1 ≤ k) : ∃ M : ℕ, ∀ (c : ℕ → Bool) (A D : ℕ),
    ∃ b s : ℕ, 1 ≤ s ∧ s ≤ M ∧ b + s * (k - 1) ≤ M * (k - 1) ∧
      ∀ i < k, c (A + D * (b + s * i)) = c (A + D * b) := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨Fintype.card ι, fun c A D => ?_⟩
  obtain ⟨l, col, hl⟩ := hι (fun v => c (A + D * ∑ i, (v i : ℕ)))
  let S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let z : Fin k := ⟨0, by omega⟩
  let b : ℕ := ∑ i, (l z i : ℕ)
  have hsum (x : Fin k) : ∑ i, (l x i : ℕ) = b+S.card*(x : ℕ) := by
    have he (i : ι) : (l x i : ℕ) = (l z i : ℕ)+if l.idxFun i=none then (x : ℕ) else 0 := by
      cases h : l.idxFun i <;> simp [h,z]
    simp only [he,sum_add_distrib,←sum_filter,sum_const]
    rfl
  have hspos : 1 ≤ S.card := card_pos.mpr ⟨l.proper.choose, by simp [S, l.proper.choose_spec]⟩
  have hsle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hcol : ∀ i (hi : i < k), c (A + D * (b + S.card * i)) = col := by
    intro i hi
    simpa only [hsum ⟨i, hi⟩] using hl ⟨i, hi⟩
  refine ⟨b, S.card, hspos, hsle, ?_, ?_⟩
  · have h := hsum ⟨k - 1, by omega⟩
    have hle : ∑ i, ((l ⟨k - 1, by omega⟩ i : Fin k) : ℕ) ≤ ∑ _i : ι, (k - 1) :=
      Finset.sum_le_sum (fun i _ => by have := (l ⟨k - 1, by omega⟩ i).2; omega)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [h] at hle
    exact hle
  · intro i hi
    exact (hcol i hi).trans (by simpa using (hcol 0 (by omega)).symm)

end OMA

open Erdos1186 in
theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.van_der_waerden := by
  intro k hk
  obtain ⟨M,hM⟩ := OMA.vdw_core k (by omega)
  have Mp : 0 < M := by
    obtain ⟨_,s,hs,h,_,_⟩ := hM (fun _ => true) 0 1
    omega
  let K := M*(k-1)+1
  let C := (2*K)^2*(K*M)
  have Kp : 0 < K := Nat.succ_pos _
  have Cp : 0 < C := by positivity
  have bound (n : ℕ) (hn : K ≤ n) : n^2 ≤ C * minMonoCount k n := by
    obtain ⟨c,hc⟩ : ∃ c, monoCount k n c = minMonoCount k n :=
      Nat.sInf_mem (show {m : ℕ | ∃ c, monoCount k n c = m}.Nonempty from ⟨_,fun _ => true,rfl⟩)
    let q := n/K
    have qp : 1 ≤ q := (Nat.le_div_iff_mul_le Kp).2 (by simpa)
    have hqn : q*K ≤ n := Nat.div_mul_le_self ..
    have hnq : n ≤ 2*K*q := by nlinarith [show n<K*(q+1) from Nat.lt_mul_div_succ n Kp]
    choose b s hp hs hb hm using hM c
    let F (p : ℕ × ℕ) := ((p.1+p.2*b p.1 p.2,p.2*s p.1 p.2),(b p.1 p.2,s p.1 p.2))
    have count : q*q ≤ monoCount k n c * (K*M) := by
      rw [← show #(Icc 1 q ×ˢ Icc 1 q) = q*q by simp]
      unfold monoCount
      rw [← show #(Icc 0 (M*(k-1)) ×ˢ Icc 1 M) = K*M by simp [K], ← card_product]
      apply card_le_card_of_injOn F
      · rintro ⟨A,D⟩ h
        simp only [mem_coe,mem_product,mem_Icc] at h
        have ht : A+D*b A D+(k-1)*(D*s A D) ≤ n := by
          unfold K at hqn
          nlinarith [h.1.2,Nat.mul_le_mul h.2.2 (hb A D)]
        have hB := hb A D
        have hd := Nat.mul_pos (show 0<D by omega) (hp A D)
        have := Nat.le_mul_of_pos_left (D*s A D) (show 0<k-1 by omega)
        simp only [F,mem_coe,mem_product,mem_filter,mem_Icc]
        refine ⟨⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,ht,fun i hi => ?_⟩,⟨by omega,by omega⟩,hp A D,hs A D⟩
        rw [show A+D*b A D+i*(D*s A D)=A+D*(b A D+s A D*i) by ring]
        exact hm A D i hi
      · rintro ⟨A,D⟩ _ ⟨B,E⟩ _ h
        simp only [F,Prod.mk.injEq] at h
        have e : D = E := Nat.eq_of_mul_eq_mul_right (hp B E) (h.2.2 ▸ h.1.2)
        subst E
        have e' : A+D*b A D=B+D*b A D := by simpa only [← h.2.1] using h.1.1
        exact Prod.ext (Nat.add_right_cancel e') rfl
    rw [← hc]
    calc n^2 ≤ (2*K*q)^2 := Nat.pow_le_pow_left hnq 2
      _ = (2*K)^2*(q*q) := by ring
      _ ≤ (2*K)^2*(monoCount k n c*(K*M)) := Nat.mul_le_mul_left _ count
      _ = C*monoCount k n c := by unfold C; ring
  unfold δ
  refine lt_of_lt_of_le (show (0:ℝ)<1/C by positivity)
    (le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨1,eventually_map.mpr ?_⟩) ?_)
  · refine Eventually.of_forall fun n => div_le_one_of_le₀ ?_ (by positivity)
    rw [sq]
    have hm : monoCount k n (fun _ => true) ≤ n*n := by
      unfold monoCount
      exact (card_filter_le ..).trans (by simp)
    exact_mod_cast (minMonoCount_le k n (fun _ => true)).trans hm
  · filter_upwards [eventually_ge_atTop K] with n hn
    have := Kp.trans_le hn
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast bound n hn

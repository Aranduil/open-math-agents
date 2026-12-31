import OMAStatements.S_mo_296423
import Mathlib

open OMA.S_mo_296423
open scoped BigOperators

namespace OMA.P_mo_296423

variable {S : Type*} [CommRing S] {r : ℕ} (G : StdGradedRing S r)

theorem mixed (M : GradedModule G) (h : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M), IsGradedSurj f := by
  letI := M.addCommGroup
  obtain ⟨k, deg, gen, hg, hs⟩ := h
  let scalar (a : S) : M.carrier →+ M.carrier := AddMonoidHom.mk' (M.smul a) (M.smul_add a)
  let f : GradedHom (twistDirectSum G (fun i => -deg i)) M :=
    { toFun := fun x => ∑ i, M.smul (x i) (gen i)
      map_add := fun x y => by
        change (∑ i, M.smul (x i + y i) (gen i)) =
          (∑ i, M.smul (x i) (gen i)) + ∑ i, M.smul (y i) (gen i)
        simp only [M.add_smul]
        exact Finset.sum_add_distrib
      map_smul := fun a x => by
        change (∑ i, M.smul (a * x i) (gen i)) = scalar a _
        simp only [M.mul_smul, map_sum, scalar, AddMonoidHom.mk'_apply]
      map_homog := fun {d x} hx => by
        apply Finset.sum_induction _ (M.homog d) (fun _ _ => M.homog_add) (M.homog_zero d)
        intro i _
        have hi := M.homog_smul (hx i) (hg i)
        simpa [twistDirectSum, add_assoc] using hi }
  refine ⟨k, _, f, fun d m hm => ?_⟩
  obtain ⟨c, hc, hcm⟩ := hs d m hm
  exact ⟨c, fun i => by simpa [sub_eq_add_neg] using hc i, hcm.symm⟩

def monomial {m : ℕ} (w : Fin m → Fin (r + 1)) : S :=
  ∏ j, G.gen (w j)

theorem monomial_homog (m : ℕ) (w : Fin m → Fin (r + 1)) :
    G.homog (m : ℤ) (monomial G w) := by
  induction m with
  | zero => simpa [monomial] using G.homog_one
  | succ m ih =>
      rw [monomial, Fin.prod_univ_succ]
      simpa [monomial, Fin.tail, add_comm] using G.homog_mul (G.gen_deg (w 0)) (ih (Fin.tail w))

theorem factor (z : ℤ) (hz : 0 ≤ z) (m : ℕ) (s : S) (hs : G.homog (z + m) s) :
    ∃ c : (Fin m → Fin (r + 1)) → S, (∀ w, G.homog z (c w)) ∧
      s = ∑ w, c w * monomial G w := by
  classical
  induction m generalizing s with
  | zero =>
      exact ⟨fun _ => s, fun _ => by simpa using hs, by simp [monomial]⟩
  | succ m ih =>
      have he : ((z + m).toNat : ℤ) = z + m := Int.toNat_of_nonneg (by positivity)
      obtain ⟨a, ha, hsa⟩ := G.gen_deg1 (z + m).toNat s
        (by simpa [he, Int.natCast_succ, add_assoc] using hs)
      choose c hc hca using fun j => ih (a j) (by simpa [he] using ha j)
      refine ⟨fun w => c (w 0) (Fin.tail w), fun w => hc _ _, ?_⟩
      let e := Fin.consEquiv (fun _ : Fin (m + 1) => Fin (r + 1))
      rw [← e.sum_comp, Fintype.sum_prod_type, hsa]
      apply Finset.sum_congr rfl
      intro j _
      rw [hca j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      simp [e, Fin.consEquiv, monomial, Fin.prod_univ_succ, mul_left_comm, mul_comm, mul_assoc]

theorem proj_of_eventual {P M : GradedModule G} (f : GradedHom P M)
    (hf : IsEventuallySurj f) : IsProjSurj f := by
  obtain ⟨b, hb⟩ := hf
  intro j d m hm
  let e := (max b d - d).toNat
  have he : (e : ℤ) = max b d - d := Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_right b d))
  have hp (n : ℕ) : G.homog (n : ℤ) (G.gen j ^ n) := by
    induction n with
    | zero => simpa using G.homog_one
    | succ n ih => simpa [pow_succ] using G.homog_mul ih (G.gen_deg j)
  obtain ⟨p, hp', hfp⟩ := hb (d + e) (by rw [he]; linarith [le_max_left b d])
    (M.smul (G.gen j ^ e) m) (by simpa [add_comm] using M.homog_smul (hp e) hm)
  exact ⟨e, p, hp', hfp⟩

theorem uniform (k : ℕ) (n : Fin k → ℤ) (N : ℤ) (hN : ∀ i, N ≤ n i) :
    ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
      IsEventuallySurj g ∧ IsProjSurj g := by
  classical
  let m (i : Fin k) := (n i - N).toNat
  have hm (i : Fin k) : (m i : ℤ) = n i - N := Int.toNat_of_nonneg (sub_nonneg.mpr (hN i))
  let e := Fintype.equivFin (Σ i : Fin k, Fin (m i) → Fin (r + 1))
  let g : GradedHom (twistDirectSum G (fun _ => N)) (twistDirectSum G n) :=
    { toFun := fun x i => ∑ w, x (e ⟨i,w⟩) * monomial G w
      map_add := fun x y => funext fun i => by
        change (∑ w, (x (e ⟨i,w⟩) + y (e ⟨i,w⟩)) * monomial G w) = _
        simp only [add_mul, Finset.sum_add_distrib]
        rfl
      map_smul := fun a x => funext fun i => by
        change (∑ w, (a * x (e ⟨i,w⟩)) * monomial G w) = a * _
        simp only [mul_assoc, Finset.mul_sum]
      map_homog := fun {d x} hx i => by
        apply Finset.sum_induction _ (G.homog (d + n i)) (fun _ _ => G.homog_add) (G.homog_zero _)
        intro w _
        have hh := G.homog_mul (hx (e ⟨i,w⟩)) (monomial_homog G (m i) w)
        simpa only [hm, show d + N + (n i - N) = d + n i by omega] using hh }
  have hg : IsEventuallySurj g := by
    refine ⟨-N, fun d hd x hx => ?_⟩
    choose c hc hcx using fun i => factor G (d + N) (by omega) (m i) (x i)
      (by simpa only [hm, show d + N + (n i - N) = d + n i by omega] using hx i)
    refine ⟨fun a => c (e.symm a).1 (e.symm a).2, fun a => hc _ _, funext fun i => ?_⟩
    change (∑ w : Fin (m i) → Fin (r + 1),
      c (e.symm (e ⟨i, w⟩)).1 (e.symm (e ⟨i, w⟩)).2 * monomial G w) = x i
    calc
      _ = ∑ w, c i w * monomial G w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [e.symm_apply_apply]
      _ = x i := (hcx i).symm
  exact ⟨_, g, hg, proj_of_eventual G g hg⟩

theorem sharp (hn : (1 : S) ≠ 0) (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then 0 else 1))) :
    ¬ IsGradedSurj f := by
  intro hf
  let F : (Fin K → S) →+ (Fin 2 → S) := AddMonoidHom.mk' f.toFun f.map_add
  have basis (i : Fin 2) : (twistDirectSum G (fun j : Fin 2 => if j.1 = 0 then 0 else 1)).homog
      (-(if i.1 = 0 then 0 else 1)) (Pi.single i 1) := by
    intro j
    by_cases h : j = i
    · subst j
      simpa using G.homog_one
    · simpa [Pi.single_eq_of_ne h] using G.homog_zero (-(if i.1 = 0 then 0 else 1) + (if j.1 = 0 then 0 else 1))
  obtain ⟨p, hp, hfp⟩ := hf (-1) (Pi.single 1 1) (by simpa using basis 1)
  have hN : 0 < N := by
    by_contra h
    have hz : p = (0 : Fin K → S) := funext fun i => G.homog_neg_eq_zero (by omega : -1 + N < 0) (hp i)
    have he : F p = _ := hfp
    rw [hz, map_zero] at he
    exact hn (by simpa using (congr_fun he (1 : Fin 2)).symm)
  have hz (v : Fin K → S) : F v 0 = 0 := by
    refine Pi.single_induction (fun v => F v 0 = 0) v (by simp) ?_ ?_
    · intro x y hx hy
      simp [hx, hy]
    · intro i a
      have hi : (twistDirectSum G (fun _ : Fin K => N)).homog (-N) (Pi.single i 1) := by
        intro j
        by_cases h : j = i
        · subst j
          simpa using G.homog_one
        · simpa [Pi.single_eq_of_ne h] using G.homog_zero (-N + N)
      have hzero : F (Pi.single i 1) 0 = 0 :=
        G.homog_neg_eq_zero (by simpa using hN : -N + (if (0 : Fin 2).1 = 0 then 0 else 1) < 0)
          (f.map_homog hi 0)
      have he := congr_fun (f.map_smul a (Pi.single i 1)) (0 : Fin 2)
      change F (fun j => a * (Pi.single i (1 : S) : Fin K → S) j) 0 = a * F (Pi.single i 1) 0 at he
      rw [hzero, mul_zero] at he
      have hsingle : (fun j => a * (Pi.single i (1 : S) : Fin K → S) j) = Pi.single i a := by
        ext j
        by_cases h : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h]
      rwa [hsingle] at he
  obtain ⟨q, _, hq⟩ := hf 0 (Pi.single 0 1) (by simpa using basis 0)
  exact hn (by simpa using (congr_fun hq (0 : Fin 2)).symm.trans (hz q))

end OMA.P_mo_296423

open OMA.P_mo_296423

theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  refine ⟨mixed G, uniform G, ?_, sharp G⟩
  intro M hM
  obtain ⟨k, n, f, hf⟩ := mixed G M hM
  let N : ℤ := -((∑ i, (-n i).toNat : ℕ) : ℤ)
  have hN (i : Fin k) : (N : ℤ) ≤ n i := by
    have hi : (-n i).toNat ≤ ∑ j, (-n j).toNat :=
      Finset.single_le_sum (f := fun j => (-n j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [N]
    omega
  obtain ⟨K, g, ⟨b, hb⟩, _⟩ := uniform G k n N hN
  let h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M :=
    ⟨fun x => f.toFun (g.toFun x), fun x y => by rw [g.map_add, f.map_add],
      fun a x => by rw [g.map_smul, f.map_smul], fun hx => f.map_homog (g.map_homog hx)⟩
  have he : IsEventuallySurj h := by
    refine ⟨b, fun d hd m hm => ?_⟩
    obtain ⟨q, hq, rfl⟩ := hf d m hm
    obtain ⟨p, hp, rfl⟩ := hb d hd q hq
    exact ⟨p, hp, rfl⟩
  exact ⟨N, K, h, he, proj_of_eventual G h he⟩

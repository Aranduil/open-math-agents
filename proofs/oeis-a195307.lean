import OMAStatements.S_oeis_a195307
import Mathlib

/-!
Corneth's prime-parent conjecture. The finite contradiction and witness are
due to @Air-crypto. @PEIWEIWU-AYS regrouped each parent's possible new
oblongs by their quotient after removing the gcd. These lemmas connect
those quotient counts directly to the registered definition.
-/
namespace OblongCertificate

open OMA.S_oeis_a195307

private def ob (t : ℕ) := t*(t+1)
private def indices (m : ℕ) := (Finset.Icc 1 m).filter fun t => ob t ∣ m
private theorem mem_indices {m t : ℕ} (hm : 0 < m) :
    t ∈ indices m ↔ 0 < t ∧ ob t ∣ m := by
  simp only [indices,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨lo,_⟩,dv⟩; exact ⟨lo,dv⟩
  · rintro ⟨lo,dv⟩
    exact ⟨⟨lo,Nat.le_of_dvd hm (dvd_trans (dvd_mul_right t (t+1)) dv)⟩,dv⟩

private def ratio (m t : ℕ) := ob t / (ob t).gcd m

private theorem ratio_dvd {m t p : ℕ} (hm : 0 < m) (dv : ob t∣m*p) :
    ratio m t ∣ p := by
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_right _ hm)).2
  exact dvd_gcd_mul_of_dvd_mul dv

private theorem ratio_ne_one {m t : ℕ} (no : ¬ob t∣m) : ratio m t ≠ 1 := by
  intro e
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_left (ob t) m)
  change ob t / _ = 1 at e
  rw [e,one_mul] at h
  exact no (h ▸ Nat.gcd_dvd_right (ob t) m)

private theorem neighboring_divisor {m p t : ℕ} (pp : p.Prime) (dv : ob t∣m*p) :
    t∣m ∨ t+1∣m := by
  by_cases a : p∣t
  · have b : ¬p∣t+1 := fun h => pp.not_dvd_one ((Nat.dvd_add_iff_right a).mpr h)
    exact Or.inr ((pp.coprime_iff_not_dvd.mpr b).symm.dvd_of_dvd_mul_right
      ((dvd_mul_left (t+1) t).trans dv))
  · exact Or.inl ((pp.coprime_iff_not_dvd.mpr a).symm.dvd_of_dvd_mul_right
      ((dvd_mul_right t (t+1)).trans dv))

private def active (m cap : ℕ) (ds : List ℕ) :=
  (ds ++ ds.map (·-1)).filter fun t =>
    decide (0 < t ∧ 1 < ratio m t ∧ ratio m t≤cap/m)

private theorem child_score {m p cap : ℕ} (hm : 0 < m) (pp : p.Prime) (lim : m*p≤cap)
    (ds : List ℕ) (cover : ∀ d, d∣m → d∈ds) :
    oblongCount (m*p) ≤ oblongCount m + ((active m cap ds).map (ratio m)).count p := by
  have hmp : 0 < m*p := Nat.mul_pos hm pp.pos
  have incl : indices m ⊆ indices (m*p) := by
    intro t ht
    obtain ⟨lo,dv⟩ := (mem_indices hm).mp ht
    exact (mem_indices hmp).mpr ⟨lo,dv.trans (dvd_mul_right m p)⟩
  have sub : indices (m*p) \ indices m ⊆
      ((active m cap ds).filter fun t => ratio m t == p).toFinset := by
    intro t ht
    obtain ⟨ht,old⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨lo,dv⟩ := (mem_indices hmp).mp ht
    have no : ¬ob t∣m := fun d => old ((mem_indices hm).mpr ⟨lo,d⟩)
    have rp := (pp.eq_one_or_self_of_dvd _ (ratio_dvd hm dv)).resolve_left (ratio_ne_one no)
    have pm : p ≤ cap / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [mul_comm p m] using lim)
    have mem : t∈ds ++ ds.map (·-1) := by
      rcases neighboring_divisor pp dv with d|d
      · exact List.mem_append_left _ (cover _ d)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨t+1,cover _ d,by omega⟩)
    apply List.mem_toFinset.mpr
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
    · simp [lo,rp,pp.one_lt,pm]
    · simp [rp]
  have b := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have c := Finset.card_sdiff_add_card_eq_card incl
  change (indices (m*p)).card ≤ (indices m).card + _
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  change _ ≤ _ + ((active m cap ds).filter fun t => ratio m t == p).length
  omega

private def factorsValue (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun (p,e) => p^e).prod
private def factorDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap fun i => (factorDivs fs).map (p^i * ·)

private theorem factor_cover (fs : List (ℕ × ℕ)) (pr : ∀ f ∈ fs, Nat.Prime f.1)
    (d : ℕ) (hd : d∣factorsValue fs) : d∈factorDivs fs := by
  induction fs generalizing d with
  | nil => simpa [factorsValue,factorDivs] using hd
  | cons f fs ih =>
    obtain ⟨p,e⟩ := f
    change d∣p^e * factorsValue fs at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (pr (p,e) (by simp))).mp ha
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,ih (fun f hf => pr f (by simp [hf])) b hb,rfl⟩⟩

private def existing (m : ℕ) (ds : List ℕ) :=
  ds.filter fun d => decide (0 < d ∧ ob d ∣ m)

private theorem score_upper {m : ℕ} (hm : 0 < m) (ds : List ℕ) (cover : ∀ d, d∣m → d∈ds) :
    oblongCount m ≤ (existing m ds).length := by
  apply (Finset.card_le_card (t := (existing m ds).toFinset) _).trans (List.toFinset_card_le _)
  intro d hd
  obtain ⟨pos,dv⟩ := (mem_indices hm).mp hd
  have mem := cover d ((dvd_mul_right d (d+1)).trans dv)
  simp [existing,mem,pos,dv]

private theorem score_lower {m : ℕ} (hm : 0 < m) (ws : List ℕ)
    (ok : ws.all (fun d => decide (0 < d ∧ ob d ∣ m)) = true) (uniq : ws.Nodup) :
    ws.length ≤ oblongCount m := by
  rw [← List.toFinset_card_of_nodup uniq]
  apply Finset.card_le_card
  intro d hd
  apply (mem_indices hm).mpr
  simpa using List.all_eq_true.mp ok d (List.mem_toFinset.mp hd)

private abbrev Table := List (ℕ × ℕ)
private def InTable (tab : Table) (n : ℕ) := ∃ s, (n,s)∈tab
private def Lower (tab : Table) := ∀ b∈tab, 0 < b.1 ∧ b.2 ≤ oblongCount b.1
private def Child (tab : Table) (cap m : ℕ) := ∀ p : ℕ, p.Prime → m*p≤cap →
    IsRecord (m*p) → InTable tab (m*p)

private def safe (tab : Table) (m s p k : ℕ) : Bool :=
  tab.any fun b => decide (b.1=m*p ∨ (b.1 < m*p ∧ s+k ≤ b.2))

private def expand (runs : Table) := runs.flatMap fun r => List.replicate r.2 r.1
private def valid (f : ℕ → ℕ → Bool) (lo : ℕ) : Table → Bool
  | [] => true
  | (q,d)::rs => decide (lo < q) && f q d && valid f q rs

private theorem valid_spec (f : ℕ → ℕ → Bool) (p : ℕ) (rs : Table) (lo : ℕ)
    (good : valid f lo rs = true) :
    (p ≤ lo → (expand rs).count p = 0) ∧
    ((expand rs).count p ≠ 0 → f p ((expand rs).count p) = true) := by
  induction rs generalizing lo with
  | nil => simp [expand]
  | cons r rs ih =>
    obtain ⟨q,d⟩ := r
    have ⟨⟨lt,test⟩,tail⟩ : (lo < q ∧ f q d = true) ∧ valid f q rs = true := by
      simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using good
    obtain ⟨first,second⟩ := ih q tail
    change (p ≤ lo → (List.replicate d q ++ expand rs).count p = 0) ∧
      ((List.replicate d q ++ expand rs).count p ≠ 0 →
        f p ((List.replicate d q ++ expand rs).count p) = true)
    by_cases eq : q=p
    · subst q
      have zero := first (le_refl p)
      simpa [List.count_replicate,zero,show ¬p≤lo by omega] using
        (show d ≠ 0 → f p d = true from fun _ => test)
    · simpa [List.count_replicate,eq] using
        (And.intro (fun (h : p≤lo) => first (by omega)) second)

private def binOrder : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | k+1, x::y::xs =>
    let l := x::y::xs
    let low := fun n : ℕ => !(n.testBit k)
    binOrder k (l.filter low) ++ binOrder k (l.filter fun n => !low n)

private theorem bin_perm (bits : ℕ) (xs : List ℕ) : (binOrder bits xs).Perm xs := by
  induction bits generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match xs with
    | [] | [_] => exact List.Perm.refl _
    | x::y::ys =>
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private theorem child_of_checks {cap m score bits : ℕ} (tab fs runs : Table)
    (hm : 0 < m) (fac : factorsValue fs = m) (pr : ∀ e∈fs, Nat.Prime e.1)
    (upper : (existing m (factorDivs fs)).length ≤ score)
    (pack : (binOrder bits ((active m cap (factorDivs fs)).map (ratio m))) = expand runs)
    (ok : valid (safe tab m score) 0 runs = true) (bench : Lower tab) : Child tab cap m := by
  intro p pp lim rec
  have cover (d : ℕ) (hd : d∣m) : d∈factorDivs fs :=
    factor_cover fs pr d (fac.symm ▸ hd)
  have delta := child_score hm pp lim _ cover
  have count := (bin_perm bits ((active m cap (factorDivs fs)).map (ratio m))).count_eq p
  rw [pack] at count
  rw [←count] at delta
  have better := rec.2 m hm (by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt hm)
  have nonzero : (expand runs).count p ≠ 0 := by omega
  have test := (valid_spec _ p _ _ ok).2 nonzero
  simp only [safe,List.any_eq_true,
    decide_eq_true_eq] at test
  obtain ⟨⟨b,s⟩,mem,eq|⟨below,ub⟩⟩ := test
  · change b = m*p at eq; subst b; exact ⟨s,mem⟩
  · obtain ⟨pos,lb⟩ := bench (b,s) mem
    have earlier := rec.2 b pos below
    have le := (score_upper hm _ cover).trans upper
    change s ≤ oblongCount b at lb
    omega

private theorem finish {cap bound : ℕ} (tab : Table) (positive : 0 < cap)
    (base : InTable tab 1)
    (rows : ∀ b∈tab, oblongCount b.1 ≤ bound ∧ Child tab cap b.1)
    (witness : bound < oblongCount cap) : ¬ (type_of% @OMA.S_oeis_a195307.main) := by
  classical
  intro parent
  have cover (n : ℕ) : n ≤ cap → IsRecord n → InTable tab n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro limit record
      by_cases unit : n=1
      · simpa [unit] using base
      have pos := record.1
      obtain ⟨p,pp,dv,prev⟩ := parent n (by omega) record
      have prod := Nat.div_mul_cancel dv
      obtain ⟨s,found⟩ := ih (n/p) (Nat.div_lt_self pos pp.one_lt)
        ((Nat.div_le_self _ _).trans limit) prev
      have closed := (rows (n/p,s) found).2
      exact prod ▸ closed p pp (prod.symm ▸ limit) (prod.symm ▸ record)
  have existsHit : ∃ n : ℕ, 0 < n ∧ bound < oblongCount n := ⟨cap,positive,witness⟩
  obtain ⟨pos,high⟩ := Nat.find_spec existsHit
  have record : IsRecord (Nat.find existsHit) := by
    refine ⟨pos,?_⟩
    intro m hm lt
    have pre := Nat.find_min existsHit lt
    have boundM : oblongCount m ≤ bound := by
      by_contra! big
      exact pre ⟨hm,big⟩
    omega
  obtain ⟨score,hit⟩ := cover (Nat.find existsHit)
    (Nat.find_min' existsHit ⟨positive,witness⟩) record
  exact Nat.not_lt_of_ge (rows (_,score) hit).1 high

private def records : Table := [(1, 0), (2, 1), (6, 2), (12, 3), (60, 5), (180, 6), (360, 7), (420, 8), (840, 9), (1260, 10), (2520, 12), (5040, 13), (13860, 14), (27720, 17), (55440, 18), (83160, 19), (166320, 20), (277200, 21), (360360, 24), (720720, 26), (1081080, 27), (2162160, 29), (2827440, 30), (4324320, 32), (6126120, 34), (12252240, 39), (24504480, 40), (36756720, 44), (73513440, 47), (147026880, 49), (183783600, 50), (232792560, 52), (367567200, 54), (465585120, 55), (698377680, 58), (1163962800, 62), (1396755360, 63), (2327925600, 66), (3491888400, 69), (5354228880, 72), (6983776800, 75), (10708457760, 76), (13967553600, 78), (16062686640, 80), (26771144400, 84), (32125373280, 86), (53542288800, 89), (64250746560, 90), (80313433200, 93), (107084577600, 94), (160626866400, 100), (321253732800, 106), (481880599200, 107), (642507465600, 109), (931635825120, 112), (963761198400, 113), (1552726375200, 116), (1863271650240, 117), (2248776129600, 119), (2329089562800, 121), (3105452750400, 122)]

private def factors0 : Table := []
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs0 : Table := [(2, 1)]
private def hits0 : List ℕ := []
private theorem primes0 : ∀ e∈factors0, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors0.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower0 : 0 < 1 ∧ 0 ≤ oblongCount 1 :=
  ⟨by decide, score_lower (by decide) hits0 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper0 : (existing 1 (factorDivs factors0)).length ≤ 0 := by decide +kernel

private def factors1 : Table := [(2, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs1 : Table := [(3, 1)]
private def hits1 : List ℕ := [1]
private theorem primes1 : ∀ e∈factors1, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors1.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower1 : 0 < 2 ∧ 1 ≤ oblongCount 2 :=
  ⟨by decide, score_lower (by decide) hits1 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper1 : (existing 2 (factorDivs factors1)).length ≤ 1 := by decide +kernel

private def factors2 : Table := [(2, 1), (3, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs2 : Table := [(2, 1), (5, 1), (7, 1)]
private def hits2 : List ℕ := [1, 2]
private theorem primes2 : ∀ e∈factors2, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors2.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower2 : 0 < 6 ∧ 2 ≤ oblongCount 6 :=
  ⟨by decide, score_lower (by decide) hits2 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper2 : (existing 6 (factorDivs factors2)).length ≤ 2 := by decide +kernel

private def factors3 : Table := [(2, 2), (3, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs3 : Table := [(5, 2), (7, 1), (11, 1), (13, 1)]
private def hits3 : List ℕ := [1, 2, 3]
private theorem primes3 : ∀ e∈factors3, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors3.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower3 : 0 < 12 ∧ 3 ≤ oblongCount 12 :=
  ⟨by decide, score_lower (by decide) hits3 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper3 : (existing 12 (factorDivs factors3)).length ≤ 3 := by decide +kernel

private def factors4 : Table := [(2, 2), (3, 1), (5, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs4 : Table := [(3, 1), (4, 1), (7, 3), (11, 2), (13, 1), (19, 1), (29, 1), (31, 1), (59, 1), (61, 1)]
private def hits4 : List ℕ := [1, 2, 3, 4, 5]
private theorem primes4 : ∀ e∈factors4, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors4.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower4 : 0 < 60 ∧ 5 ≤ oblongCount 60 :=
  ⟨by decide, score_lower (by decide) hits4 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper4 : (existing 60 (factorDivs factors4)).length ≤ 5 := by decide +kernel

private def factors5 : Table := [(2, 2), (3, 2), (5, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs5 : Table := [(2, 1), (4, 1), (7, 4), (11, 3), (13, 1), (17, 1), (19, 2), (23, 1), (29, 1), (31, 1), (37, 1), (59, 1), (61, 1), (89, 1), (91, 1), (179, 1), (181, 1)]
private def hits5 : List ℕ := [1, 2, 3, 4, 5, 9]
private theorem primes5 : ∀ e∈factors5, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors5.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower5 : 0 < 180 ∧ 6 ≤ oblongCount 180 :=
  ⟨by decide, score_lower (by decide) hits5 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper5 : (existing 180 (factorDivs factors5)).length ≤ 6 := by decide +kernel

private def factors6 : Table := [(2, 3), (3, 2), (5, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs6 : Table := [(2, 1), (5, 1), (7, 5), (11, 3), (13, 2), (17, 1), (19, 2), (23, 2), (29, 1), (31, 1), (37, 1), (41, 1), (59, 1), (61, 1), (71, 1), (73, 1), (89, 1), (91, 1), (119, 1), (121, 1), (179, 1), (181, 1), (359, 1), (361, 1)]
private def hits6 : List ℕ := [1, 2, 3, 4, 5, 8, 9]
private theorem primes6 : ∀ e∈factors6, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors6.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower6 : 0 < 360 ∧ 7 ≤ oblongCount 360 :=
  ⟨by decide, score_lower (by decide) hits6 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper6 : (existing 360 (factorDivs factors6)).length ≤ 7 := by decide +kernel

private def factors7 : Table := [(2, 2), (3, 1), (5, 1), (7, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs7 : Table := [(2, 1), (3, 2), (4, 1), (9, 1), (11, 3), (13, 2), (17, 2), (19, 1), (23, 1), (26, 1), (29, 2), (31, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (71, 1), (83, 1), (139, 1), (209, 1), (211, 1), (419, 1), (421, 1)]
private def hits7 : List ℕ := [1, 2, 3, 4, 5, 6, 14, 20]
private theorem primes7 : ∀ e∈factors7, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors7.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower7 : 0 < 420 ∧ 8 ≤ oblongCount 420 :=
  ⟨by decide, score_lower (by decide) hits7 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper7 : (existing 420 (factorDivs factors7)).length ≤ 8 := by decide +kernel

private def factors8 : Table := [(2, 3), (3, 1), (5, 1), (7, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs8 : Table := [(2, 1), (3, 3), (5, 1), (9, 1), (11, 4), (13, 4), (17, 3), (19, 2), (23, 2), (29, 2), (31, 1), (41, 2), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (71, 1), (83, 1), (93, 1), (121, 1), (139, 1), (167, 1), (169, 1), (209, 1), (211, 1), (281, 1), (419, 1), (421, 1), (839, 1), (841, 1)]
private def hits8 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 14, 20]
private theorem primes8 : ∀ e∈factors8, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors8.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower8 : 0 < 840 ∧ 9 ≤ oblongCount 840 :=
  ⟨by decide, score_lower (by decide) hits8 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper8 : (existing 840 (factorDivs factors8)).length ≤ 9 := by decide +kernel

private def factors9 : Table := [(2, 2), (3, 2), (5, 1), (7, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs9 : Table := [(2, 2), (3, 1), (4, 1), (11, 4), (13, 3), (16, 1), (17, 3), (19, 2), (23, 2), (25, 1), (26, 1), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (71, 1), (79, 1), (83, 1), (89, 1), (127, 1), (139, 1), (157, 1), (179, 1), (181, 1), (209, 1), (211, 1), (251, 1), (253, 1), (419, 1), (421, 1), (629, 1), (631, 1), (1259, 1), (1261, 1)]
private def hits9 : List ℕ := [1, 2, 3, 4, 5, 6, 9, 14, 20, 35]
private theorem primes9 : ∀ e∈factors9, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors9.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower9 : 0 < 1260 ∧ 10 ≤ oblongCount 1260 :=
  ⟨by decide, score_lower (by decide) hits9 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper9 : (existing 1260 (factorDivs factors9)).length ≤ 10 := by decide +kernel

private def factors10 : Table := [(2, 3), (3, 2), (5, 1), (7, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs10 : Table := [(2, 1), (3, 1), (5, 1), (8, 1), (11, 5), (13, 5), (17, 4), (19, 3), (23, 3), (25, 1), (29, 2), (31, 3), (37, 1), (41, 2), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (71, 2), (73, 1), (79, 1), (83, 1), (89, 1), (101, 1), (121, 1), (127, 1), (139, 1), (157, 1), (167, 1), (169, 1), (179, 1), (181, 1), (209, 1), (211, 1), (251, 1), (253, 1), (281, 1), (359, 1), (361, 1), (419, 1), (421, 1), (503, 1), (629, 1), (631, 1), (839, 1), (841, 1), (1259, 1), (1261, 1), (2519, 1), (2521, 1)]
private def hits10 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 20, 35]
private theorem primes10 : ∀ e∈factors10, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors10.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower10 : 0 < 2520 ∧ 12 ≤ oblongCount 2520 :=
  ⟨by decide, score_lower (by decide) hits10 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper10 : (existing 2520 (factorDivs factors10)).length ≤ 12 := by decide +kernel

private def factors11 : Table := [(2, 4), (3, 2), (5, 1), (7, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs11 : Table := [(3, 1), (4, 1), (5, 1), (7, 1), (9, 1), (11, 5), (13, 5), (17, 5), (19, 3), (23, 3), (25, 1), (29, 3), (31, 3), (37, 2), (41, 2), (43, 1), (47, 2), (53, 1), (59, 1), (61, 1), (67, 1), (71, 2), (73, 1), (79, 2), (83, 1), (89, 1), (101, 1), (103, 1), (113, 1), (121, 1), (127, 1), (139, 1), (143, 1), (157, 1), (167, 1), (169, 1), (179, 1), (181, 1), (187, 1), (209, 1), (211, 1), (239, 1), (241, 1), (251, 1), (253, 1), (281, 1), (337, 1), (359, 1), (361, 1), (419, 1), (421, 1), (503, 1), (559, 1), (629, 1), (631, 1), (719, 1), (839, 1), (841, 1), (1007, 1), (1009, 1), (1259, 1), (1261, 1), (1679, 1), (1681, 1), (2519, 1), (2521, 1), (5039, 1), (5041, 1)]
private def hits11 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 20, 35]
private theorem primes11 : ∀ e∈factors11, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors11.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower11 : 0 < 5040 ∧ 13 ≤ oblongCount 5040 :=
  ⟨by decide, score_lower (by decide) hits11 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper11 : (existing 5040 (factorDivs factors11)).length ≤ 13 := by decide +kernel

private def factors12 : Table := [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs12 : Table := [(2, 3), (3, 2), (4, 1), (5, 1), (7, 1), (8, 1), (13, 5), (16, 1), (17, 5), (19, 5), (23, 5), (25, 1), (26, 1), (29, 2), (31, 3), (32, 1), (37, 2), (41, 2), (43, 2), (47, 2), (53, 1), (58, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 2), (83, 2), (89, 1), (103, 1), (109, 1), (124, 1), (127, 1), (131, 1), (139, 1), (157, 1), (171, 1), (173, 1), (179, 1), (181, 1), (185, 1), (193, 1), (197, 1), (199, 1), (211, 1), (221, 1), (247, 1), (251, 1), (257, 1), (277, 1), (283, 1), (289, 1), (307, 1), (331, 1), (347, 1), (397, 1), (419, 1), (421, 1), (461, 1), (463, 1), (577, 1), (629, 1), (631, 1), (659, 1), (661, 1), (769, 1), (866, 1), (923, 1), (989, 1), (991, 1), (1259, 1), (1261, 1), (1387, 1), (1541, 1), (1733, 1), (1979, 1), (2309, 1), (2311, 1), (2771, 1), (2773, 1), (4619, 1), (4621, 1), (6929, 1), (6931, 1), (13859, 1), (13861, 1)]
private def hits12 : List ℕ := [1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 20, 21, 35, 44]
private theorem primes12 : ∀ e∈factors12, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors12.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower12 : 0 < 13860 ∧ 14 ≤ oblongCount 13860 :=
  ⟨by decide, score_lower (by decide) hits12 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper12 : (existing 13860 (factorDivs factors12)).length ≤ 14 := by decide +kernel

private def factors13 : Table := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs13 : Table := [(2, 1), (3, 2), (4, 1), (5, 2), (7, 2), (8, 1), (11, 1), (13, 7), (16, 1), (17, 6), (19, 6), (23, 6), (25, 1), (29, 4), (31, 4), (37, 2), (41, 4), (43, 2), (47, 2), (53, 2), (59, 1), (61, 1), (62, 1), (67, 1), (71, 2), (73, 2), (79, 2), (83, 2), (89, 2), (101, 1), (103, 1), (109, 1), (113, 1), (127, 1), (131, 1), (139, 1), (157, 1), (167, 1), (169, 1), (171, 1), (173, 1), (179, 1), (181, 1), (185, 1), (193, 1), (197, 1), (199, 1), (211, 1), (221, 1), (229, 1), (247, 1), (251, 1), (257, 1), (263, 1), (277, 1), (281, 1), (283, 1), (289, 1), (307, 1), (331, 1), (347, 1), (359, 1), (361, 1), (397, 1), (419, 1), (421, 1), (433, 1), (439, 1), (461, 1), (463, 1), (503, 1), (577, 1), (617, 1), (629, 1), (631, 1), (659, 1), (661, 1), (769, 1), (793, 1), (839, 1), (841, 1), (923, 1), (989, 1), (991, 1), (1027, 1), (1109, 1), (1259, 1), (1261, 1), (1319, 1), (1321, 1), (1387, 1), (1541, 1), (1733, 1), (1847, 1), (1849, 1), (1979, 1), (2309, 1), (2311, 1), (2521, 1), (2771, 1), (2773, 1), (3079, 1), (3959, 1), (3961, 1), (4619, 1), (4621, 1), (5543, 1), (6929, 1), (6931, 1), (9239, 1), (9241, 1), (13859, 1), (13861, 1), (27719, 1), (27721, 1)]
private def hits13 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 20, 21, 35, 44, 55]
private theorem primes13 : ∀ e∈factors13, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors13.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower13 : 0 < 27720 ∧ 17 ≤ oblongCount 27720 :=
  ⟨by decide, score_lower (by decide) hits13 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper13 : (existing 27720 (factorDivs factors13)).length ≤ 17 := by decide +kernel

private def factors14 : Table := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs14 : Table := [(2, 1), (3, 2), (4, 1), (5, 3), (7, 3), (8, 1), (9, 1), (11, 1), (13, 8), (17, 8), (19, 6), (23, 6), (25, 1), (29, 5), (31, 5), (37, 3), (41, 4), (43, 2), (47, 3), (53, 2), (59, 2), (61, 1), (67, 2), (71, 2), (73, 2), (79, 3), (83, 2), (89, 2), (101, 1), (103, 2), (109, 1), (113, 2), (127, 1), (131, 1), (137, 1), (139, 1), (157, 1), (167, 1), (169, 1), (171, 1), (173, 1), (179, 1), (181, 1), (185, 1), (193, 1), (197, 1), (199, 1), (211, 1), (221, 1), (229, 1), (239, 1), (241, 1), (247, 1), (251, 1), (257, 1), (263, 1), (277, 1), (281, 1), (283, 1), (289, 1), (293, 1), (307, 1), (317, 1), (331, 1), (337, 1), (347, 1), (359, 1), (361, 1), (377, 1), (397, 1), (419, 1), (421, 1), (433, 1), (439, 1), (461, 1), (463, 1), (503, 1), (527, 1), (529, 1), (559, 1), (577, 1), (617, 1), (629, 1), (631, 1), (659, 1), (661, 1), (719, 1), (739, 1), (769, 1), (793, 1), (839, 1), (841, 1), (881, 1), (923, 1), (989, 1), (991, 1), (1007, 1), (1009, 1), (1027, 1), (1109, 1), (1231, 1), (1259, 1), (1261, 1), (1319, 1), (1321, 1), (1387, 1), (1541, 1), (1583, 1), (1679, 1), (1681, 1), (1733, 1), (1847, 1), (1849, 1), (1979, 1), (2053, 1), (2309, 1), (2311, 1), (2521, 1), (2641, 1), (2771, 1), (2773, 1), (3079, 1), (3697, 1), (3959, 1), (3961, 1), (4619, 1), (4621, 1), (5039, 1), (5041, 1), (5543, 1), (6161, 1), (6929, 1), (6931, 1), (7919, 1), (7921, 1), (9239, 1), (9241, 1), (11087, 1), (11089, 1), (13859, 1), (13861, 1), (18479, 1), (18481, 1), (27719, 1), (27721, 1), (55439, 1), (55441, 1)]
private def hits14 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 20, 21, 35, 44, 55]
private theorem primes14 : ∀ e∈factors14, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors14.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower14 : 0 < 55440 ∧ 18 ≤ oblongCount 55440 :=
  ⟨by decide, score_lower (by decide) hits14 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper14 : (existing 55440 (factorDivs factors14)).length ≤ 18 := by decide +kernel

private def factors15 : Table := [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs15 : Table := [(2, 1), (4, 1), (5, 2), (7, 3), (8, 1), (11, 1), (13, 8), (16, 1), (17, 8), (19, 7), (23, 6), (25, 1), (29, 4), (31, 5), (37, 3), (41, 4), (43, 4), (47, 3), (52, 1), (53, 4), (57, 1), (59, 1), (61, 1), (62, 1), (67, 2), (71, 2), (73, 2), (79, 2), (83, 2), (89, 2), (101, 1), (103, 1), (107, 1), (109, 2), (113, 1), (118, 1), (127, 1), (131, 1), (139, 1), (149, 1), (151, 1), (157, 1), (167, 1), (169, 1), (173, 1), (179, 1), (181, 1), (185, 1), (193, 1), (197, 1), (199, 1), (211, 1), (221, 1), (229, 1), (247, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (289, 1), (307, 1), (331, 1), (347, 1), (359, 1), (361, 1), (377, 1), (379, 1), (397, 1), (419, 1), (421, 1), (433, 1), (439, 1), (461, 1), (463, 1), (475, 1), (503, 1), (541, 1), (577, 1), (593, 1), (617, 1), (629, 1), (631, 1), (659, 1), (661, 1), (743, 1), (757, 1), (769, 1), (793, 1), (839, 1), (841, 1), (923, 1), (989, 1), (991, 1), (1027, 1), (1039, 1), (1079, 1), (1081, 1), (1109, 1), (1187, 1), (1189, 1), (1259, 1), (1261, 1), (1319, 1), (1321, 1), (1387, 1), (1511, 1), (1513, 1), (1541, 1), (1663, 1), (1697, 1), (1733, 1), (1847, 1), (1849, 1), (1889, 1), (1891, 1), (1979, 1), (2309, 1), (2311, 1), (2377, 1), (2521, 1), (2599, 1), (2771, 1), (2773, 1), (2969, 1), (2971, 1), (3079, 1), (3779, 1), (3781, 1), (3959, 1), (3961, 1), (4157, 1), (4159, 1), (4619, 1), (4621, 1), (5197, 1), (5543, 1), (5939, 1), (5941, 1), (6929, 1), (6931, 1), (7559, 1), (7561, 1), (8317, 1), (9239, 1), (9241, 1), (11881, 1), (13859, 1), (13861, 1), (16631, 1), (16633, 1), (20789, 1), (20791, 1), (27719, 1), (27721, 1), (41579, 1), (41581, 1), (83159, 1), (83161, 1)]
private def hits15 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 20, 21, 27, 35, 44, 54, 55]
private theorem primes15 : ∀ e∈factors15, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors15.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower15 : 0 < 83160 ∧ 19 ≤ oblongCount 83160 :=
  ⟨by decide, score_lower (by decide) hits15 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper15 : (existing 83160 (factorDivs factors15)).length ≤ 19 := by decide +kernel

private def factors16 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs16 : Table := [(2, 1), (3, 1), (4, 1), (5, 3), (7, 4), (8, 1), (11, 1), (13, 9), (17, 10), (19, 7), (23, 6), (25, 1), (26, 1), (29, 5), (31, 6), (37, 4), (41, 4), (43, 4), (47, 4), (53, 4), (55, 1), (57, 1), (59, 3), (61, 1), (67, 3), (71, 2), (73, 2), (79, 3), (83, 2), (89, 2), (101, 1), (103, 2), (107, 1), (109, 2), (113, 2), (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (167, 1), (169, 1), (173, 1), (179, 1), (181, 1), (185, 1), (193, 1), (197, 1), (199, 1), (211, 1), (221, 1), (229, 1), (239, 1), (241, 1), (247, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1), (283, 1), (289, 1), (293, 1), (307, 1), (317, 1), (331, 1), (337, 1), (347, 1), (359, 1), (361, 1), (377, 2), (379, 1), (397, 1), (419, 1), (421, 1), (431, 1), (433, 2), (439, 1), (461, 1), (463, 1), (475, 1), (503, 1), (527, 1), (529, 1), (541, 1), (559, 1), (577, 1), (593, 1), (617, 1), (629, 1), (631, 1), (659, 1), (661, 1), (679, 1), (719, 1), (739, 1), (743, 1), (757, 1), (769, 1), (793, 1), (839, 1), (841, 1), (881, 1), (923, 1), (989, 1), (991, 1), (1007, 1), (1009, 1), (1027, 1), (1039, 1), (1079, 1), (1081, 1), (1109, 1), (1187, 1), (1189, 1), (1231, 1), (1259, 1), (1261, 1), (1319, 1), (1321, 1), (1387, 1), (1511, 1), (1513, 1), (1541, 1), (1583, 1), (1663, 1), (1679, 1), (1681, 1), (1697, 1), (1733, 1), (1847, 1), (1849, 1), (1889, 1), (1891, 1), (1979, 1), (2053, 1), (2159, 1), (2161, 1), (2309, 1), (2311, 1), (2377, 1), (2521, 1), (2599, 1), (2641, 1), (2771, 1), (2773, 1), (2969, 1), (2971, 1), (3023, 1), (3079, 1), (3697, 1), (3779, 1), (3781, 1), (3959, 1), (3961, 1), (4157, 1), (4159, 1), (4619, 1), (4621, 1), (4751, 1), (5039, 1), (5041, 1), (5197, 1), (5543, 1), (5939, 1), (5941, 1), (6161, 1), (6653, 1), (6929, 1), (6931, 1), (7559, 1), (7561, 1), (7919, 1), (7921, 1), (8317, 1), (9239, 1), (9241, 1), (11087, 1), (11089, 1), (11881, 1), (13859, 1), (13861, 1), (15119, 1), (15121, 1), (16631, 1), (16633, 1), (18479, 1), (18481, 1), (20789, 1), (20791, 1), (23759, 1), (23761, 1), (27719, 1), (27721, 1), (33263, 1), (41579, 1), (41581, 1), (55439, 1), (55441, 1), (83159, 1), (83161, 1), (166319, 1), (166321, 1)]
private def hits16 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 20, 21, 27, 35, 44, 54, 55]
private theorem primes16 : ∀ e∈factors16, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors16.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower16 : 0 < 166320 ∧ 20 ≤ oblongCount 166320 :=
  ⟨by decide, score_lower (by decide) hits16 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper16 : (existing 166320 (factorDivs factors16)).length ≤ 20 := by decide +kernel

private def factors17 : Table := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs17 : Table := [(2, 2), (3, 2), (4, 1), (5, 1), (7, 4), (8, 1), (9, 1), (11, 1), (13, 9), (17, 9), (19, 8), (23, 7), (29, 6), (31, 5), (37, 5), (39, 1), (41, 5), (43, 3), (47, 3), (53, 2), (59, 3), (61, 2), (67, 3), (71, 2), (73, 2), (79, 3), (83, 2), (89, 2), (101, 2), (103, 3), (107, 1), (109, 2), (113, 3), (127, 1), (131, 2), (137, 2), (139, 1), (149, 1), (151, 1), (157, 2), (167, 1), (169, 1), (171, 1), (173, 1), (179, 1), (181, 1), (191, 1), (193, 1), (197, 2), (199, 2), (211, 1), (221, 1), (229, 1), (233, 1), (239, 1), (241, 1), (247, 1), (251, 1), (257, 2), (263, 2), (277, 1), (281, 1), (283, 1), (289, 1), (293, 1), (299, 1), (307, 1), (311, 1), (317, 1), (331, 1), (337, 1), (347, 1), (349, 1), (359, 1), (361, 2), (367, 1), (377, 1), (397, 1), (401, 1), (419, 1), (421, 1), (433, 1), (439, 1), (449, 1), (461, 1), (463, 1), (467, 1), (481, 1), (489, 1), (503, 1), (527, 1), (529, 1), (551, 1), (559, 1), (577, 1), (599, 1), (601, 1), (617, 1), (619, 1), (629, 1), (631, 1), (659, 1), (661, 1), (701, 1), (707, 1), (719, 1), (733, 1), (739, 1), (769, 1), (787, 1), (793, 1), (839, 1), (841, 1), (881, 1), (899, 1), (901, 1), (923, 1), (943, 1), (989, 1), (991, 1), (1007, 1), (1009, 1), (1027, 1), (1049, 1), (1051, 1), (1109, 1), (1201, 1), (1231, 1), (1237, 1), (1259, 1), (1261, 1), (1283, 1), (1319, 1), (1321, 1), (1387, 1), (1399, 1), (1541, 1), (1583, 1), (1649, 1), (1651, 1), (1679, 1), (1681, 1), (1711, 1), (1733, 1), (1801, 1), (1847, 1), (1849, 1), (1979, 1), (2053, 1), (2099, 1), (2201, 1), (2291, 1), (2309, 1), (2311, 1), (2521, 1), (2567, 1), (2641, 1), (2771, 1), (2773, 1), (2801, 1), (2887, 1), (3079, 1), (3149, 1), (3151, 1), (3299, 1), (3301, 1), (3599, 1), (3601, 1), (3697, 1), (3851, 1), (3959, 1), (3961, 1), (4199, 1), (4201, 1), (4331, 1), (4399, 1), (4619, 1), (4621, 1), (4951, 1), (5039, 1), (5041, 1), (5543, 1), (5657, 1), (6161, 1), (6299, 1), (6301, 1), (6599, 1), (6929, 1), (6931, 1), (7699, 1), (7919, 1), (7921, 1), (8399, 1), (8401, 1), (8663, 1), (9239, 1), (9241, 1), (9899, 1), (9901, 1), (10267, 1), (11087, 1), (11089, 1), (11549, 1), (11551, 1), (12599, 1), (12601, 1), (13199, 1), (13201, 1), (13859, 1), (13861, 1), (15401, 1), (18479, 1), (18481, 1), (19799, 1), (19801, 1), (23099, 1), (23101, 1), (25199, 1), (27719, 1), (27721, 1), (30799, 1), (34649, 1), (34651, 1), (39601, 1), (46199, 1), (46201, 1), (55439, 1), (55441, 1), (69299, 1), (69301, 1), (92399, 1), (92401, 1), (138599, 1), (138601, 1), (277199, 1), (277201, 1)]
private def hits17 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 20, 21, 24, 35, 44, 55, 99, 175]
private theorem primes17 : ∀ e∈factors17, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors17.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower17 : 0 < 277200 ∧ 21 ≤ oblongCount 277200 :=
  ⟨by decide, score_lower (by decide) hits17 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper17 : (existing 277200 (factorDivs factors17)).length ≤ 21 := by decide +kernel

private def factors18 : Table := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs18 : Table := [(2, 2), (3, 3), (4, 1), (5, 3), (7, 3), (8, 2), (11, 2), (13, 1), (16, 1), (17, 10), (19, 10), (23, 8), (25, 2), (29, 6), (31, 6), (34, 1), (37, 3), (41, 6), (43, 4), (47, 3), (49, 1), (53, 3), (59, 2), (61, 3), (62, 1), (67, 2), (71, 5), (73, 4), (79, 4), (81, 1), (83, 2), (89, 3), (97, 2), (101, 2), (103, 2), (107, 1), (109, 2), (113, 1), (127, 2), (131, 2), (137, 1), (139, 2), (149, 1), (157, 2), (159, 1), (167, 3), (171, 1), (173, 2), (179, 2), (181, 2), (185, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 2), (233, 1), (251, 1), (257, 1), (263, 1), (268, 1), (277, 1), (281, 1), (283, 1), (289, 1), (293, 1), (307, 1), (311, 1), (313, 1), (331, 2), (347, 1), (359, 1), (361, 1), (389, 1), (391, 1), (397, 1), (409, 1), (419, 1), (421, 1), (433, 1), (437, 1), (439, 1), (461, 1), (463, 1), (467, 1), (503, 1), (512, 1), (515, 1), (521, 1), (533, 1), (547, 1), (571, 1), (577, 1), (607, 1), (613, 1), (617, 1), (629, 1), (631, 1), (643, 1), (655, 1), (659, 1), (661, 1), (667, 1), (683, 1), (727, 1), (751, 1), (769, 1), (779, 1), (817, 1), (839, 1), (841, 1), (857, 1), (859, 1), (901, 1), (911, 1), (937, 1), (953, 1), (989, 1), (991, 1), (1073, 1), (1091, 1), (1093, 1), (1109, 1), (1126, 1), (1171, 1), (1201, 1), (1213, 1), (1259, 1), (1319, 1), (1321, 1), (1387, 1), (1429, 1), (1471, 1), (1489, 1), (1501, 1), (1541, 1), (1559, 1), (1609, 1), (1637, 1), (1717, 1), (1733, 1), (1819, 1), (1847, 1), (1849, 1), (1877, 1), (1907, 1), (1979, 1), (2003, 1), (2047, 1), (2059, 1), (2183, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2503, 1), (2521, 1), (2573, 1), (2669, 1), (2729, 1), (2731, 1), (2771, 1), (2773, 1), (2861, 1), (3079, 1), (3217, 1), (3277, 1), (3337, 1), (3431, 1), (3433, 1), (3677, 1), (3959, 1), (3961, 1), (4003, 1), (4289, 1), (4449, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4805, 1), (5147, 1), (5149, 1), (5459, 1), (5461, 1), (5543, 1), (6007, 1), (6551, 1), (6553, 1), (6673, 1), (6931, 1), (7207, 1), (7507, 1), (8009, 1), (8189, 1), (8191, 1), (8579, 1), (8581, 1), (9239, 1), (9241, 1), (10009, 1), (10919, 1), (10921, 1), (11261, 1), (12011, 1), (12013, 1), (12869, 1), (12871, 1), (13859, 1), (13861, 1), (16381, 1), (17159, 1), (17161, 1), (18017, 1), (18019, 1), (20021, 1), (22523, 1), (24023, 1), (25741, 1), (27719, 1), (27721, 1), (30029, 1), (30031, 1), (32759, 1), (32761, 1), (36037, 1), (40039, 1), (51479, 1), (51481, 1), (60059, 1), (60061, 1), (72071, 1), (72073, 1), (90089, 1), (90091, 1), (120119, 1), (120121, 1), (180179, 1), (180181, 1), (360359, 1), (360361, 1)]
private def hits18 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 35, 39, 44, 55, 65, 77, 90, 104]
private theorem primes18 : ∀ e∈factors18, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors18.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower18 : 0 < 360360 ∧ 24 ≤ oblongCount 360360 :=
  ⟨by decide, score_lower (by decide) hits18 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper18 : (existing 360360 (factorDivs factors18)).length ≤ 24 := by decide +kernel

private def factors19 : Table := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs19 : Table := [(2, 1), (3, 3), (4, 2), (5, 4), (7, 4), (8, 1), (9, 1), (11, 2), (13, 1), (17, 13), (19, 11), (23, 9), (25, 2), (29, 8), (31, 7), (37, 4), (41, 6), (43, 5), (47, 4), (49, 1), (53, 3), (59, 3), (61, 3), (67, 3), (71, 5), (73, 4), (79, 5), (81, 1), (83, 2), (89, 4), (97, 3), (101, 2), (103, 3), (107, 1), (109, 3), (113, 2), (125, 1), (127, 2), (131, 2), (134, 1), (137, 2), (139, 2), (149, 1), (157, 2), (159, 1), (167, 3), (171, 1), (173, 2), (179, 2), (181, 2), (185, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 2), (233, 1), (239, 1), (241, 1), (251, 1), (256, 1), (257, 1), (263, 1), (277, 1), (281, 1), (283, 1), (289, 1), (293, 2), (307, 1), (311, 1), (313, 1), (317, 1), (331, 2), (337, 1), (347, 2), (359, 1), (361, 1), (389, 1), (391, 1), (397, 2), (409, 1), (419, 1), (421, 1), (433, 1), (437, 1), (439, 1), (461, 1), (463, 1), (467, 1), (503, 1), (515, 1), (521, 1), (527, 1), (529, 1), (533, 1), (547, 1), (563, 1), (571, 1), (577, 1), (607, 1), (613, 1), (617, 1), (629, 1), (631, 1), (643, 1), (655, 1), (659, 1), (661, 1), (667, 1), (683, 1), (719, 1), (727, 1), (739, 1), (751, 1), (769, 1), (779, 1), (809, 1), (817, 1), (839, 1), (841, 1), (851, 1), (853, 1), (857, 1), (859, 1), (881, 1), (901, 1), (911, 1), (937, 1), (953, 1), (989, 1), (991, 1), (1007, 1), (1009, 1), (1039, 1), (1073, 1), (1091, 1), (1093, 1), (1109, 1), (1171, 1), (1201, 1), (1213, 1), (1231, 1), (1259, 1), (1271, 1), (1319, 1), (1321, 1), (1337, 1), (1373, 1), (1387, 1), (1429, 1), (1457, 1), (1471, 1), (1489, 1), (1501, 1), (1541, 1), (1559, 1), (1583, 1), (1609, 1), (1637, 1), (1679, 1), (1681, 1), (1717, 1), (1733, 1), (1819, 1), (1847, 1), (1849, 1), (1871, 1), (1873, 1), (1877, 1), (1907, 1), (1979, 1), (2003, 1), (2047, 1), (2053, 1), (2059, 1), (2183, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2503, 1), (2521, 1), (2573, 1), (2621, 1), (2641, 1), (2669, 1), (2729, 1), (2731, 1), (2771, 1), (2773, 1), (2861, 1), (3079, 1), (3119, 1), (3121, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3431, 1), (3433, 1), (3677, 1), (3697, 1), (3959, 1), (3961, 1), (4003, 1), (4289, 1), (4369, 1), (4449, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4805, 1), (4903, 1), (5039, 1), (5041, 1), (5147, 1), (5149, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (6007, 1), (6161, 1), (6551, 1), (6553, 1), (6673, 1), (6863, 1), (6931, 1), (7207, 1), (7279, 1), (7507, 1), (7919, 1), (7921, 1), (8009, 1), (8189, 1), (8191, 1), (8579, 1), (8581, 1), (9239, 1), (9241, 1), (10009, 1), (10919, 1), (10921, 1), (11087, 1), (11261, 1), (11441, 1), (12011, 1), (12013, 1), (12869, 1), (12871, 1), (13103, 1), (13859, 1), (13861, 1), (16381, 1), (17159, 1), (17161, 1), (18017, 1), (18019, 1), (18479, 1), (18481, 1), (20021, 1), (20591, 1), (20593, 1), (21839, 1), (21841, 1), (22523, 1), (24023, 1), (25741, 1), (26693, 1), (27719, 1), (27721, 1), (28829, 1), (30029, 1), (30031, 1), (32759, 1), (32761, 1), (34319, 1), (36037, 1), (40039, 1), (48047, 1), (48049, 1), (51479, 1), (51481, 1), (55439, 1), (55441, 1), (60059, 1), (60061, 1), (65519, 1), (65521, 1), (72071, 1), (72073, 1), (80081, 1), (90089, 1), (90091, 1), (102959, 1), (102961, 1), (120119, 1), (120121, 1), (144143, 1), (180179, 1), (180181, 1), (240239, 1), (240241, 1), (360359, 1), (360361, 1), (720719, 1), (720721, 1)]
private def hits19 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 35, 39, 44, 55, 65, 77, 90, 104, 143]
private theorem primes19 : ∀ e∈factors19, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors19.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower19 : 0 < 720720 ∧ 26 ≤ oblongCount 720720 :=
  ⟨by decide, score_lower (by decide) hits19 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper19 : (existing 720720 (factorDivs factors19)).length ≤ 26 := by decide +kernel

private def factors20 : Table := [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs20 : Table := [(2, 2), (4, 3), (5, 4), (7, 4), (8, 2), (11, 2), (13, 1), (16, 1), (17, 12), (19, 11), (23, 8), (25, 2), (27, 1), (29, 7), (31, 7), (34, 1), (37, 4), (41, 6), (43, 6), (47, 4), (49, 1), (53, 6), (57, 1), (59, 2), (61, 3), (62, 1), (67, 3), (71, 5), (73, 4), (79, 4), (83, 3), (89, 3), (97, 2), (101, 2), (103, 2), (107, 2), (109, 3), (113, 1), (118, 1), (127, 2), (131, 2), (137, 1), (139, 2), (149, 2), (151, 1), (157, 2), (167, 3), (173, 2), (179, 2), (181, 2), (185, 1), (191, 1), (193, 2), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 2), (233, 1), (251, 1), (257, 1), (263, 1), (268, 1), (269, 1), (271, 1), (277, 1), (281, 2), (283, 1), (289, 1), (293, 1), (307, 2), (311, 1), (313, 1), (319, 1), (331, 2), (347, 1), (359, 1), (361, 1), (379, 1), (389, 1), (391, 1), (397, 1), (401, 1), (409, 1), (419, 1), (421, 1), (433, 1), (437, 1), (439, 2), (457, 1), (461, 1), (463, 1), (467, 1), (475, 1), (503, 1), (512, 1), (515, 1), (521, 1), (533, 1), (541, 1), (547, 1), (571, 1), (577, 1), (593, 1), (607, 1), (613, 1), (617, 1), (629, 1), (631, 1), (643, 1), (655, 1), (659, 1), (661, 1), (667, 1), (683, 1), (701, 1), (703, 1), (727, 1), (743, 1), (751, 1), (757, 1), (769, 1), (779, 1), (817, 1), (839, 1), (841, 1), (857, 1), (859, 1), (877, 1), (901, 1), (911, 1), (937, 1), (953, 1), (983, 1), (989, 1), (991, 1), (1003, 1), (1039, 1), (1073, 1), (1081, 1), (1091, 1), (1093, 1), (1103, 1), (1109, 1), (1126, 1), (1171, 1), (1187, 1), (1189, 1), (1201, 1), (1213, 1), (1229, 1), (1259, 1), (1319, 1), (1321, 1), (1379, 1), (1387, 1), (1403, 1), (1429, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1513, 1), (1541, 1), (1559, 1), (1609, 1), (1637, 1), (1663, 1), (1697, 1), (1717, 1), (1733, 1), (1787, 1), (1819, 1), (1847, 1), (1849, 1), (1877, 1), (1889, 1), (1891, 1), (1907, 1), (1931, 1), (1979, 1), (2003, 1), (2047, 1), (2059, 1), (2183, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2377, 1), (2413, 1), (2503, 1), (2521, 1), (2573, 1), (2599, 1), (2669, 1), (2729, 1), (2731, 1), (2771, 1), (2773, 1), (2809, 1), (2861, 1), (2969, 1), (2971, 1), (3071, 1), (3079, 1), (3089, 1), (3217, 1), (3277, 1), (3337, 1), (3431, 1), (3433, 1), (3511, 1), (3677, 1), (3779, 1), (3781, 1), (3931, 1), (3959, 1), (3961, 1), (4003, 1), (4157, 1), (4159, 1), (4289, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4805, 1), (4913, 1), (5147, 1), (5149, 1), (5197, 1), (5459, 1), (5461, 1), (5543, 1), (5939, 1), (6007, 1), (6143, 1), (6397, 1), (6551, 1), (6553, 1), (6673, 1), (6757, 1), (6931, 1), (7019, 1), (7207, 1), (7507, 1), (7559, 1), (7561, 1), (7723, 1), (8009, 1), (8189, 1), (8191, 1), (8317, 1), (8579, 1), (8581, 1), (9239, 1), (9241, 1), (9827, 1), (9829, 1), (10009, 1), (10811, 1), (10919, 1), (10921, 1), (11261, 1), (11881, 1), (12011, 1), (12013, 1), (12869, 1), (12871, 1), (13513, 1), (13859, 1), (13861, 1), (14039, 1), (14041, 1), (15443, 1), (16381, 1), (16631, 1), (16633, 1), (16892, 1), (17159, 1), (17161, 1), (18017, 1), (18019, 1), (20021, 1), (20789, 1), (20791, 1), (22063, 1), (22523, 1), (24023, 1), (24569, 1), (24571, 1), (25741, 1), (27719, 1), (27721, 1), (30029, 1), (30031, 1), (30887, 1), (30889, 1), (32759, 1), (32761, 1), (36037, 1), (38609, 1), (38611, 1), (40039, 1), (41579, 1), (41581, 1), (43243, 1), (49139, 1), (49141, 1), (51479, 1), (51481, 1), (54053, 1), (60059, 1), (60061, 1), (67567, 1), (72071, 1), (72073, 1), (77219, 1), (77221, 1), (83159, 1), (90089, 1), (90091, 1), (98279, 1), (98281, 1), (108107, 1), (108109, 1), (120119, 1), (120121, 1), (154439, 1), (180179, 1), (180181, 1), (216217, 1), (270269, 1), (270271, 1), (360359, 1), (360361, 1), (540539, 1), (540541, 1), (1081079, 1), (1081081, 1)]
private def hits20 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 26, 27, 35, 39, 44, 54, 55, 65, 77, 90, 104]
private theorem primes20 : ∀ e∈factors20, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors20.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower20 : 0 < 1081080 ∧ 27 ≤ oblongCount 1081080 :=
  ⟨by decide, score_lower (by decide) hits20 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper20 : (existing 1081080 (factorDivs factors20)).length ≤ 27 := by decide +kernel

private def factors21 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs21 : Table := [(2, 3), (3, 1), (4, 2), (5, 5), (7, 5), (8, 1), (11, 2), (13, 1), (17, 15), (19, 12), (23, 9), (25, 2), (27, 1), (29, 9), (31, 8), (37, 5), (41, 6), (43, 7), (47, 5), (49, 1), (53, 6), (55, 1), (57, 1), (59, 4), (61, 3), (67, 4), (71, 5), (73, 4), (79, 5), (83, 3), (89, 4), (97, 3), (101, 2), (103, 3), (107, 2), (109, 4), (113, 2), (125, 1), (127, 2), (131, 2), (134, 1), (137, 2), (139, 2), (149, 2), (151, 1), (157, 2), (167, 3), (173, 2), (179, 2), (181, 2), (185, 1), (191, 1), (193, 2), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 2), (233, 1), (239, 1), (241, 1), (251, 1), (256, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 2), (283, 1), (289, 1), (293, 2), (307, 2), (311, 1), (313, 1), (317, 1), (319, 1), (331, 2), (337, 1), (347, 2), (359, 1), (361, 1), (379, 1), (389, 1), (391, 1), (397, 2), (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (433, 2), (437, 1), (439, 2), (457, 1), (461, 1), (463, 1), (467, 1), (475, 1), (503, 1), (515, 1), (521, 1), (527, 1), (529, 1), (533, 1), (541, 1), (547, 1), (563, 1), (571, 1), (577, 1), (593, 1), (607, 1), (613, 1), (617, 1), (629, 1), (631, 1), (643, 1), (655, 1), (659, 1), (661, 1), (667, 1), (679, 1), (683, 1), (701, 1), (703, 1), (719, 1), (727, 1), (739, 1), (743, 1), (751, 1), (757, 1), (769, 1), (779, 1), (809, 1), (817, 1), (839, 1), (841, 1), (851, 1), (853, 1), (857, 1), (859, 1), (877, 1), (881, 1), (901, 1), (911, 1), (937, 1), (953, 1), (983, 1), (989, 1), (991, 1), (1003, 1), (1007, 1), (1009, 1), (1039, 2), (1073, 1), (1081, 1), (1091, 1), (1093, 1), (1103, 1), (1109, 1), (1123, 1), (1163, 1), (1171, 1), (1187, 1), (1189, 1), (1201, 1), (1213, 1), (1229, 1), (1231, 1), (1259, 1), (1271, 1), (1319, 1), (1321, 1), (1337, 1), (1373, 1), (1379, 1), (1387, 1), (1403, 1), (1429, 1), (1457, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1513, 1), (1541, 1), (1559, 1), (1583, 1), (1609, 1), (1637, 1), (1663, 1), (1679, 1), (1681, 1), (1697, 1), (1717, 1), (1733, 1), (1765, 1), (1787, 1), (1819, 1), (1847, 1), (1849, 1), (1871, 1), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1907, 1), (1931, 1), (1979, 1), (2003, 1), (2047, 1), (2053, 1), (2059, 1), (2159, 1), (2161, 1), (2183, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2377, 1), (2413, 1), (2503, 1), (2521, 1), (2573, 1), (2599, 1), (2621, 1), (2641, 1), (2669, 1), (2729, 1), (2731, 1), (2771, 1), (2773, 1), (2809, 1), (2861, 1), (2969, 1), (2971, 1), (3023, 1), (3071, 1), (3079, 1), (3089, 1), (3119, 1), (3121, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3431, 1), (3433, 1), (3511, 1), (3677, 1), (3697, 1), (3779, 1), (3781, 1), (3931, 1), (3959, 1), (3961, 1), (4003, 1), (4157, 1), (4159, 1), (4289, 1), (4369, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4751, 1), (4805, 1), (4903, 1), (4913, 1), (5039, 1), (5041, 1), (5147, 1), (5149, 1), (5197, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5617, 1), (5939, 1), (6007, 1), (6143, 1), (6161, 1), (6397, 1), (6551, 1), (6553, 1), (6653, 1), (6673, 1), (6757, 1), (6863, 1), (6931, 1), (7019, 1), (7207, 1), (7279, 1), (7507, 1), (7559, 1), (7561, 1), (7723, 1), (7919, 1), (7921, 1), (8009, 1), (8189, 1), (8191, 1), (8317, 1), (8446, 1), (8579, 1), (8581, 1), (9239, 1), (9241, 1), (9827, 1), (9829, 1), (10009, 1), (10811, 1), (10919, 1), (10921, 1), (11087, 1), (11261, 1), (11441, 1), (11881, 1), (12011, 1), (12013, 1), (12869, 1), (12871, 1), (13103, 1), (13513, 1), (13859, 1), (13861, 1), (14039, 1), (14041, 1), (15121, 1), (15443, 1), (16381, 1), (16631, 1), (16633, 1), (17159, 1), (17161, 1), (17869, 1), (18017, 1), (18019, 1), (18479, 1), (18481, 1), (20021, 1), (20591, 1), (20593, 1), (20789, 1), (20791, 1), (21839, 1), (21841, 1), (22063, 1), (22523, 1), (23759, 1), (23761, 1), (24023, 1), (24569, 1), (24571, 1), (25741, 1), (26693, 1), (27719, 1), (27721, 1), (28079, 1), (28081, 1), (28829, 1), (30029, 1), (30031, 1), (30887, 1), (30889, 1), (32759, 1), (32761, 1), (33263, 1), (34319, 1), (36037, 1), (38609, 1), (38611, 1), (39311, 1), (39313, 1), (40039, 1), (41579, 1), (41581, 1), (43243, 1), (48047, 1), (48049, 1), (49139, 1), (49141, 1), (51479, 1), (51481, 1), (54053, 1), (55439, 1), (55441, 1), (60059, 1), (60061, 1), (61777, 1), (65519, 1), (65521, 1), (67567, 1), (72071, 1), (72073, 1), (77219, 1), (77221, 1), (80081, 1), (83159, 1), (90089, 1), (90091, 1), (98279, 1), (98281, 1), (102959, 1), (102961, 1), (108107, 1), (108109, 1), (120119, 1), (120121, 1), (144143, 1), (154439, 1), (166319, 1), (166321, 1), (180179, 1), (180181, 1), (196561, 1), (216217, 1), (240239, 1), (240241, 1), (270269, 1), (270271, 1), (308879, 1), (308881, 1), (360359, 1), (360361, 1), (432431, 1), (432433, 1), (540539, 1), (540541, 1), (720719, 1), (720721, 1), (1081079, 1), (1081081, 1)]
private def hits21 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 26, 27, 35, 39, 44, 54, 55, 65, 77, 90, 104, 143]
private theorem primes21 : ∀ e∈factors21, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors21.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower21 : 0 < 2162160 ∧ 29 ≤ oblongCount 2162160 :=
  ⟨by decide, score_lower (by decide) hits21 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper21 : (existing 2162160 (factorDivs factors21)).length ≤ 29 := by decide +kernel

private def factors22 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs22 : Table := [(2, 1), (3, 1), (4, 1), (5, 4), (7, 4), (8, 1), (11, 1), (13, 14), (16, 1), (17, 1), (19, 9), (23, 8), (25, 2), (26, 1), (29, 6), (31, 9), (35, 1), (37, 6), (41, 6), (43, 5), (47, 5), (53, 6), (55, 1), (57, 1), (59, 4), (61, 2), (67, 5), (71, 2), (73, 4), (79, 4), (83, 3), (89, 5), (95, 1), (97, 2), (101, 2), (103, 3), (107, 3), (109, 3), (113, 3), (127, 4), (131, 3), (137, 2), (139, 2), (149, 2), (151, 2), (157, 1), (163, 2), (167, 2), (169, 2), (173, 2), (179, 2), (181, 1), (185, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 2), (233, 1), (239, 2), (241, 1), (247, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 2), (277, 2), (281, 2), (283, 1), (293, 1), (299, 1), (307, 2), (317, 2), (331, 1), (337, 1), (347, 1), (349, 1), (359, 1), (361, 1), (367, 1), (373, 1), (377, 2), (379, 1), (383, 1), (397, 2), (409, 2), (419, 1), (421, 2), (431, 1), (433, 2), (437, 1), (439, 1), (449, 1), (461, 1), (463, 1), (467, 1), (475, 1), (481, 1), (491, 1), (499, 1), (503, 1), (505, 1), (509, 1), (526, 1), (529, 2), (541, 1), (559, 1), (571, 1), (577, 2), (589, 1), (593, 1), (601, 1), (611, 1), (613, 1), (617, 1), (631, 2), (641, 1), (649, 1), (659, 1), (661, 1), (673, 1), (679, 1), (701, 1), (713, 1), (719, 1), (739, 1), (743, 1), (757, 1), (769, 1), (779, 1), (793, 2), (817, 1), (839, 1), (841, 2), (857, 1), (881, 1), (893, 1), (919, 1), (923, 1), (953, 1), (989, 1), (991, 1), (997, 1), (1004, 1), (1007, 1), (1009, 1), (1019, 1), (1021, 1), (1027, 1), (1039, 1), (1049, 1), (1079, 1), (1081, 1), (1087, 1), (1091, 1), (1109, 1), (1121, 1), (1123, 1), (1147, 1), (1187, 1), (1189, 2), (1223, 2), (1231, 1), (1247, 1), (1259, 1), (1261, 1), (1285, 1), (1319, 1), (1321, 1), (1339, 1), (1361, 1), (1387, 1), (1403, 1), (1427, 1), (1429, 1), (1469, 1), (1511, 1), (1531, 1), (1541, 1), (1571, 1), (1583, 1), (1603, 1), (1607, 1), (1663, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1733, 1), (1795, 1), (1847, 1), (1849, 1), (1871, 1), (1889, 1), (1891, 1), (1963, 1), (1979, 1), (2039, 1), (2041, 1), (2053, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 1), (2209, 1), (2243, 1), (2309, 1), (2311, 1), (2327, 1), (2377, 1), (2381, 1), (2447, 1), (2449, 1), (2521, 1), (2599, 1), (2617, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2773, 1), (2857, 1), (2909, 1), (2921, 1), (2969, 1), (2971, 1), (2993, 1), (3023, 1), (3061, 1), (3079, 1), (3173, 1), (3427, 1), (3491, 1), (3569, 1), (3571, 1), (3671, 1), (3673, 1), (3697, 1), (3739, 1), (3779, 1), (3781, 1), (3847, 1), (3959, 1), (4079, 1), (4157, 1), (4159, 1), (4189, 1), (4283, 1), (4363, 1), (4489, 1), (4589, 1), (4591, 1), (4619, 1), (4621, 1), (4751, 1), (4759, 1), (4909, 1), (4987, 1), (5039, 1), (5041, 1), (5141, 1), (5197, 1), (5237, 1), (5543, 1), (5609, 1), (5611, 1), (5711, 1), (5713, 1), (5891, 1), (5939, 1), (5941, 1), (6119, 1), (6121, 1), (6161, 1), (6283, 1), (6311, 1), (6427, 1), (6653, 1), (6731, 1), (6733, 1), (6929, 1), (6931, 1), (7141, 1), (7213, 1), (7363, 1), (7481, 1), (7559, 1), (7561, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (8033, 1), (8317, 1), (8567, 1), (8977, 1), (9179, 1), (9181, 1), (9239, 1), (9241, 1), (9425, 1), (9521, 1), (9617, 1), (9817, 1), (10097, 1), (10099, 1), (10471, 1), (10709, 1), (10711, 1), (11087, 1), (11089, 1), (11219, 1), (11881, 1), (12239, 1), (12241, 1), (12623, 1), (12851, 1), (12853, 1), (13091, 1), (13463, 1), (13859, 1), (13861, 1), (14137, 1), (14279, 1), (14281, 1), (15119, 1), (15121, 1), (15707, 1), (15709, 1), (16157, 1), (16631, 1), (16633, 1), (16829, 1), (16831, 1), (17137, 1), (17453, 1), (17671, 1), (18481, 1), (20197, 1), (20789, 1), (21419, 1), (21421, 1), (22439, 1), (22441, 1), (23561, 1), (23563, 1), (23759, 1), (23761, 1), (25703, 1), (26179, 1), (26927, 1), (27719, 1), (27721, 1), (28559, 1), (28561, 1), (29453, 1), (31417, 1), (32129, 1), (33263, 1), (33659, 1), (33661, 1), (34907, 1), (36719, 1), (36721, 1), (37699, 1), (39269, 1), (39271, 1), (40391, 1), (40393, 1), (41579, 1), (41581, 1), (42839, 1), (42841, 1), (44179, 1), (44879, 1), (44881, 1), (47123, 1), (50489, 1), (51407, 1), (51409, 1), (52361, 1), (55439, 1), (55441, 1), (56549, 1), (57703, 1), (62831, 1), (62833, 1), (64259, 1), (64261, 1), (67321, 1), (70687, 1), (78539, 1), (78541, 1), (80783, 1), (83159, 1), (83161, 1), (85681, 1), (88357, 1), (94247, 1), (94249, 1), (100979, 1), (100981, 1), (104719, 1), (117809, 1), (117811, 1), (128519, 1), (128521, 1), (134639, 1), (134641, 1), (141371, 1), (141373, 1), (157079, 1), (157081, 1), (166319, 1), (166321, 1), (188497, 1), (201959, 1), (201961, 1), (235619, 1), (235621, 1), (257039, 1), (257041, 1), (282743, 1), (314159, 1), (314161, 1), (353429, 1), (353431, 1), (403919, 1), (471239, 1), (471241, 1), (565487, 1), (565489, 1), (706859, 1), (706861, 1), (942479, 1), (942481, 1)]
private def hits22 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 27, 33, 34, 35, 44, 54, 55, 84, 119, 135, 153, 560, 594]
private theorem primes22 : ∀ e∈factors22, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors22.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower22 : 0 < 2827440 ∧ 30 ≤ oblongCount 2827440 :=
  ⟨by decide, score_lower (by decide) hits22 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper22 : (existing 2827440 (factorDivs factors22)).length ≤ 30 := by decide +kernel

private def factors23 : Table := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs23 : Table := [(2, 2), (3, 1), (4, 1), (5, 6), (7, 5), (11, 2), (13, 1), (17, 15), (19, 13), (23, 10), (25, 2), (27, 1), (29, 9), (31, 10), (37, 6), (41, 7), (43, 7), (47, 5), (49, 1), (53, 7), (55, 1), (57, 1), (59, 4), (61, 4), (67, 5), (71, 5), (73, 4), (79, 5), (83, 4), (89, 4), (97, 4), (101, 2), (103, 3), (107, 3), (109, 4), (113, 2), (125, 1), (127, 2), (128, 1), (131, 3), (137, 2), (139, 3), (149, 2), (151, 2), (157, 2), (167, 3), (173, 3), (179, 2), (181, 2), (185, 1), (191, 1), (193, 2), (197, 1), (199, 1), (211, 2), (223, 2), (227, 1), (229, 2), (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 2), (283, 1), (289, 2), (293, 2), (305, 1), (307, 2), (311, 1), (313, 1), (317, 1), (319, 1), (331, 2), (337, 1), (347, 2), (353, 1), (359, 1), (361, 1), (373, 1), (379, 1), (389, 1), (391, 1), (397, 2), (401, 1), (409, 1), (419, 1), (421, 1), (431, 1), (433, 2), (437, 1), (439, 2), (457, 1), (461, 1), (463, 1), (467, 1), (475, 1), (479, 1), (493, 1), (503, 1), (515, 1), (521, 1), (527, 1), (529, 1), (533, 1), (541, 1), (547, 1), (563, 1), (571, 1), (577, 1), (587, 1), (593, 1), (607, 1), (613, 1), (617, 2), (629, 1), (631, 1), (643, 1), (655, 1), (659, 1), (661, 1), (667, 1), (673, 1), (679, 1), (683, 1), (701, 1), (703, 1), (719, 1), (727, 1), (731, 1), (739, 1), (743, 1), (751, 1), (757, 1), (769, 1), (779, 1), (809, 1), (817, 1), (821, 1), (839, 1), (841, 1), (851, 1), (853, 1), (857, 1), (859, 1), (863, 1), (877, 1), (881, 1), (901, 1), (911, 1), (937, 1), (953, 1), (971, 1), (983, 1), (989, 1), (991, 1), (1003, 1), (1007, 1), (1009, 1), (1021, 1), (1039, 2), (1073, 1), (1081, 1), (1091, 1), (1093, 1), (1103, 1), (1109, 1), (1121, 1), (1123, 1), (1163, 1), (1171, 1), (1187, 1), (1189, 1), (1201, 1), (1213, 1), (1229, 1), (1231, 1), (1247, 1), (1249, 1), (1259, 1), (1271, 1), (1319, 1), (1321, 1), (1337, 1), (1369, 1), (1373, 1), (1379, 1), (1387, 1), (1403, 1), (1429, 1), (1439, 1), (1457, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1513, 1), (1541, 1), (1559, 1), (1583, 1), (1609, 1), (1637, 1), (1663, 1), (1679, 1), (1681, 1), (1697, 1), (1717, 1), (1733, 1), (1747, 1), (1759, 1), (1765, 1), (1787, 1), (1819, 1), (1847, 1), (1849, 1), (1871, 1), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1901, 1), (1907, 1), (1931, 1), (1961, 1), (1979, 1), (2003, 1), (2017, 1), (2047, 1), (2053, 1), (2059, 1), (2081, 1), (2159, 1), (2161, 1), (2183, 1), (2263, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2377, 1), (2413, 1), (2503, 1), (2521, 1), (2573, 1), (2599, 1), (2621, 1), (2641, 1), (2669, 1), (2729, 1), (2731, 1), (2749, 1), (2771, 1), (2773, 1), (2809, 1), (2843, 1), (2861, 1), (2911, 1), (2969, 1), (2971, 1), (3023, 1), (3071, 1), (3079, 1), (3089, 1), (3119, 1), (3121, 1), (3167, 1), (3169, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3359, 1), (3361, 1), (3431, 1), (3433, 1), (3511, 1), (3559, 1), (3677, 1), (3697, 1), (3743, 1), (3779, 1), (3781, 1), (3931, 1), (3959, 1), (3961, 1), (3971, 1), (4003, 1), (4157, 1), (4159, 1), (4223, 1), (4289, 1), (4321, 1), (4369, 1), (4435, 1), (4577, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4751, 1), (4805, 1), (4853, 1), (4903, 1), (4913, 1), (5039, 1), (5041, 1), (5147, 1), (5149, 1), (5197, 1), (5279, 1), (5281, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5617, 1), (5939, 1), (6007, 1), (6047, 1), (6049, 1), (6143, 1), (6161, 1), (6239, 1), (6241, 1), (6397, 1), (6551, 1), (6553, 1), (6653, 1), (6673, 1), (6757, 1), (6863, 1), (6931, 1), (7019, 1), (7207, 1), (7279, 1), (7391, 1), (7393, 1), (7507, 1), (7559, 1), (7561, 1), (7627, 1), (7723, 1), (7919, 1), (7921, 1), (8009, 1), (8023, 1), (8189, 1), (8191, 1), (8237, 1), (8317, 1), (8579, 1), (8581, 1), (8737, 1), (9239, 1), (9241, 1), (9827, 1), (9829, 1), (10009, 1), (10079, 1), (10081, 1), (10811, 1), (10919, 1), (10921, 1), (11087, 1), (11233, 1), (11261, 1), (11441, 1), (11881, 1), (12011, 1), (12013, 1), (12319, 1), (12869, 1), (12871, 1), (13103, 1), (13513, 1), (13729, 1), (13859, 1), (13861, 1), (14039, 1), (14041, 1), (14561, 1), (15121, 1), (15443, 1), (15725, 1), (15839, 1), (16381, 1), (16631, 1), (16633, 1), (17159, 1), (17161, 1), (17869, 1), (18017, 1), (18019, 1), (18479, 1), (18481, 1), (18719, 1), (18721, 1), (19219, 1), (20021, 1), (20591, 1), (20593, 1), (20789, 1), (20791, 1), (21839, 1), (21841, 1), (22063, 1), (22177, 1), (22523, 1), (22879, 1), (23759, 1), (23761, 1), (24023, 1), (24569, 1), (24571, 1), (25741, 1), (26207, 1), (26209, 1), (26693, 1), (27719, 1), (27721, 1), (28079, 1), (28081, 1), (28829, 1), (29417, 1), (30029, 1), (30031, 1), (30241, 1), (30887, 1), (30889, 1), (32033, 1), (32759, 1), (32761, 1), (33263, 1), (34319, 1), (36037, 1), (36961, 1), (38609, 1), (38611, 1), (39311, 1), (39313, 1), (40039, 1), (41183, 1), (41579, 1), (41581, 1), (43243, 1), (43679, 1), (47519, 1), (47521, 1), (48047, 1), (48049, 1), (49139, 1), (49141, 1), (51479, 1), (51481, 1), (53387, 1), (54053, 1), (55439, 1), (55441, 1), (56159, 1), (60059, 1), (60061, 1), (61777, 1), (65519, 1), (65521, 1), (66527, 1), (66529, 1), (67567, 1), (68639, 1), (68641, 1), (72071, 1), (72073, 1), (77219, 1), (77221, 1), (78623, 1), (80081, 1), (83159, 1), (90089, 1), (90091, 1), (96097, 1), (98279, 1), (98281, 1), (102959, 1), (102961, 1), (108107, 1), (108109, 1), (110879, 1), (110881, 1), (120119, 1), (120121, 1), (123551, 1), (123553, 1), (131039, 1), (131041, 1), (144143, 1), (154439, 1), (160159, 1), (166319, 1), (166321, 1), (172973, 1), (180179, 1), (180181, 1), (196561, 1), (205921, 1), (216217, 1), (240239, 1), (240241, 1), (270269, 1), (270271, 1), (288287, 1), (288289, 1), (308879, 1), (308881, 1), (332639, 1), (332641, 1), (360359, 1), (360361, 1), (393119, 1), (393121, 1), (432431, 1), (432433, 1), (480479, 1), (480481, 1), (540539, 1), (540541, 1), (617759, 1), (617761, 1), (720719, 1), (720721, 1), (864863, 1)]
private def hits23 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 26, 27, 32, 35, 39, 44, 54, 55, 65, 77, 90, 104, 143, 351, 2079]
private theorem primes23 : ∀ e∈factors23, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors23.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower23 : 0 < 4324320 ∧ 32 ≤ oblongCount 4324320 :=
  ⟨by decide, score_lower (by decide) hits23 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper23 : (existing 4324320 (factorDivs factors23)).length ≤ 32 := by decide +kernel

private def factors24 : Table := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs24 : Table := [(2, 5), (3, 5), (4, 1), (5, 4), (7, 4), (8, 2), (11, 2), (13, 2), (16, 1), (17, 1), (19, 12), (23, 11), (25, 4), (27, 1), (29, 7), (31, 8), (32, 1), (35, 1), (37, 7), (41, 7), (43, 6), (46, 1), (47, 5), (49, 1), (53, 5), (59, 4), (61, 5), (62, 1), (67, 4), (71, 6), (73, 5), (79, 6), (81, 1), (83, 4), (89, 5), (95, 1), (97, 3), (101, 4), (103, 4), (107, 4), (109, 3), (113, 3), (116, 1), (127, 3), (131, 3), (134, 1), (137, 2), (139, 3), (149, 2), (151, 1), (157, 4), (159, 1), (163, 1), (167, 3), (171, 1), (173, 2), (179, 3), (181, 2), (185, 1), (191, 2), (193, 1), (197, 1), (199, 2), (211, 2), (223, 2), (227, 2), (229, 2), (233, 2), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (265, 1), (268, 1), (277, 1), (281, 2), (283, 1), (291, 1), (293, 1), (304, 1), (307, 2), (311, 1), (313, 1), (317, 1), (331, 3), (347, 1), (349, 1), (359, 1), (361, 1), (373, 1), (379, 1), (383, 1), (389, 1), (397, 2), (409, 2), (419, 1), (421, 3), (433, 1), (437, 2), (439, 1), (443, 1), (449, 1), (461, 1), (463, 2), (467, 2), (491, 2), (499, 1), (503, 1), (509, 1), (512, 1), (515, 1), (521, 2), (529, 1), (533, 1), (547, 2), (571, 2), (577, 1), (589, 2), (601, 1), (607, 1), (613, 2), (617, 1), (619, 1), (631, 1), (641, 1), (643, 1), (649, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 1), (683, 1), (701, 1), (709, 1), (713, 1), (725, 1), (727, 1), (751, 1), (757, 1), (769, 1), (773, 1), (779, 2), (817, 1), (818, 1), (829, 1), (831, 1), (839, 1), (841, 2), (857, 2), (859, 1), (863, 1), (883, 1), (893, 1), (911, 1), (937, 1), (947, 1), (953, 2), (967, 1), (989, 1), (991, 1), (1007, 1), (1013, 1), (1019, 1), (1021, 1), (1031, 1), (1052, 1), (1061, 1), (1073, 1), (1091, 2), (1093, 1), (1109, 1), (1121, 1), (1123, 1), (1126, 1), (1171, 1), (1189, 1), (1201, 1), (1213, 1), (1223, 1), (1247, 1), (1259, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1387, 1), (1403, 1), (1427, 1), (1429, 2), (1471, 1), (1489, 1), (1501, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1591, 1), (1603, 1), (1609, 1), (1621, 1), (1637, 1), (1657, 1), (1667, 1), (1719, 1), (1733, 1), (1769, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 1), (1877, 1), (1907, 1), (1927, 1), (1945, 1), (1979, 1), (2003, 1), (2039, 1), (2047, 1), (2059, 1), (2063, 1), (2141, 1), (2143, 1), (2161, 1), (2183, 1), (2209, 1), (2243, 1), (2269, 1), (2273, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2381, 1), (2411, 1), (2503, 1), (2521, 1), (2573, 1), (2617, 1), (2677, 1), (2693, 1), (2701, 1), (2729, 1), (2731, 1), (2773, 1), (2857, 1), (2861, 1), (2909, 1), (2917, 1), (3061, 1), (3079, 1), (3217, 1), (3277, 1), (3337, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3533, 1), (3569, 1), (3571, 1), (3677, 1), (3713, 1), (3739, 1), (3907, 1), (3959, 1), (3977, 1), (3979, 1), (4003, 1), (4219, 1), (4283, 1), (4289, 1), (4363, 1), (4421, 1), (4449, 1), (4489, 1), (4558, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4759, 1), (4805, 1), (4861, 1), (4909, 1), (4973, 1), (5063, 1), (5105, 1), (5147, 1), (5149, 1), (5237, 1), (5303, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5609, 1), (5611, 1), (5683, 1), (5801, 1), (5891, 1), (6007, 1), (6077, 1), (6119, 1), (6121, 1), (6187, 1), (6251, 1), (6283, 1), (6551, 1), (6553, 1), (6631, 1), (6673, 1), (6731, 1), (6733, 1), (6931, 1), (6961, 1), (7141, 1), (7207, 1), (7363, 1), (7481, 1), (7507, 1), (7563, 1), (7853, 1), (7957, 1), (8009, 1), (8189, 1), (8191, 1), (8509, 1), (8579, 1), (8581, 1), (8702, 1), (8839, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9617, 1), (9817, 1), (10009, 1), (10313, 1), (10471, 1), (10709, 1), (10711, 1), (10919, 1), (10921, 1), (10939, 1), (11261, 1), (11603, 1), (12011, 1), (12013, 1), (12083, 1), (12377, 1), (12763, 1), (12871, 1), (13259, 1), (13261, 1), (13463, 1), (13859, 1), (13861, 1), (14279, 1), (14281, 1), (14587, 1), (15469, 1), (15707, 1), (15709, 1), (15913, 1), (16207, 1), (16381, 1), (16829, 1), (16831, 1), (17159, 1), (17161, 1), (17453, 1), (17503, 1), (18017, 1), (18019, 1), (18233, 1), (18563, 1), (19144, 1), (19447, 1), (19889, 1), (19891, 1), (20021, 1), (20627, 1), (20837, 1), (21271, 1), (21419, 1), (21421, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (23561, 1), (23563, 1), (24023, 1), (25741, 1), (26179, 1), (26519, 1), (27227, 1), (27719, 1), (27721, 1), (27847, 1), (29171, 1), (29173, 1), (29453, 1), (30029, 1), (30031, 1), (30941, 1), (31417, 1), (31907, 1), (32413, 1), (32761, 1), (33659, 1), (33661, 1), (34033, 1), (34807, 1), (36037, 1), (37127, 1), (37129, 1), (39269, 1), (39271, 1), (39779, 1), (40039, 1), (40841, 1), (42839, 1), (42841, 1), (43759, 1), (45379, 1), (46411, 1), (47123, 1), (48619, 1), (50629, 1), (51479, 1), (51481, 1), (52361, 1), (54697, 1), (55691, 1), (56723, 1), (58343, 1), (60059, 1), (61261, 1), (61879, 1), (67321, 1), (68069, 1), (72071, 1), (72073, 1), (72929, 1), (72931, 1), (75631, 1), (76577, 1), (78539, 1), (78541, 1), (79559, 1), (79561, 1), (87517, 1), (90089, 1), (90091, 1), (92819, 1), (92821, 1), (94247, 1), (94249, 1), (97241, 1), (102101, 1), (102103, 1), (111383, 1), (113447, 1), (117809, 1), (117811, 1), (120119, 1), (120121, 1), (125023, 1), (127627, 1), (139229, 1), (139231, 1), (145861, 1), (157081, 1), (170171, 1), (175031, 1), (175033, 1), (180179, 1), (180181, 1), (185639, 1), (185641, 1), (191441, 1), (204203, 1), (218789, 1), (218791, 1), (235619, 1), (235621, 1), (245045, 1), (278459, 1), (278461, 1), (291719, 1), (291721, 1), (306307, 1), (340339, 1), (360359, 1), (360361, 1), (382883, 1), (408407, 1), (408409, 1), (437579, 1), (437581, 1), (471239, 1), (471241, 1), (510509, 1), (510511, 1), (556921, 1), (612611, 1), (612613, 1)]
private def hits24 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 33, 34, 35, 39, 44, 51, 55, 65, 77, 84, 90, 104, 119, 153, 220, 714, 935]
private theorem primes24 : ∀ e∈factors24, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors24.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower24 : 0 < 6126120 ∧ 34 ≤ oblongCount 6126120 :=
  ⟨by decide, score_lower (by decide) hits24 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper24 : (existing 6126120 (factorDivs factors24)).length ≤ 34 := by decide +kernel

private def factors25 : Table := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs25 : Table := [(2, 1), (3, 5), (4, 2), (5, 5), (7, 5), (8, 1), (9, 1), (11, 2), (13, 2), (16, 1), (17, 1), (19, 13), (23, 13), (25, 4), (27, 1), (29, 9), (31, 10), (35, 1), (37, 8), (41, 7), (43, 7), (47, 6), (49, 1), (53, 6), (58, 1), (59, 5), (61, 5), (67, 6), (71, 6), (73, 5), (79, 7), (81, 1), (83, 4), (89, 6), (95, 1), (97, 4), (101, 5), (103, 5), (107, 4), (109, 4), (113, 4), (125, 1), (127, 4), (131, 3), (134, 1), (137, 3), (139, 3), (149, 2), (151, 2), (152, 1), (157, 4), (159, 1), (163, 2), (167, 3), (171, 1), (173, 3), (179, 4), (181, 2), (185, 1), (191, 2), (193, 1), (197, 1), (199, 2), (211, 2), (223, 2), (227, 2), (229, 2), (233, 2), (239, 2), (241, 2), (251, 1), (256, 1), (257, 2), (263, 1), (265, 1), (271, 1), (277, 1), (281, 2), (283, 1), (291, 1), (293, 2), (307, 2), (311, 1), (313, 1), (317, 2), (331, 3), (337, 1), (347, 2), (349, 1), (359, 1), (361, 1), (373, 1), (379, 1), (383, 1), (389, 1), (393, 1), (397, 3), (409, 3), (419, 1), (421, 3), (433, 1), (437, 2), (439, 1), (443, 1), (449, 1), (461, 1), (463, 2), (467, 2), (491, 2), (499, 1), (503, 1), (509, 1), (515, 1), (521, 2), (526, 1), (529, 2), (533, 1), (547, 2), (563, 1), (571, 2), (577, 1), (589, 2), (601, 1), (607, 1), (613, 2), (617, 1), (619, 1), (631, 1), (641, 1), (643, 1), (649, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 2), (683, 1), (701, 1), (709, 1), (713, 1), (719, 1), (725, 1), (727, 1), (739, 1), (751, 1), (757, 1), (769, 1), (773, 1), (779, 2), (809, 1), (817, 2), (829, 1), (831, 1), (839, 1), (841, 2), (851, 1), (853, 1), (857, 2), (859, 1), (863, 1), (881, 1), (883, 1), (893, 1), (911, 1), (937, 1), (947, 1), (953, 2), (967, 1), (989, 1), (991, 1), (997, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 1), (1031, 1), (1039, 1), (1061, 1), (1073, 1), (1087, 1), (1091, 2), (1093, 1), (1109, 1), (1121, 1), (1123, 1), (1171, 1), (1189, 1), (1201, 1), (1213, 1), (1223, 1), (1231, 1), (1247, 1), (1259, 1), (1271, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1361, 1), (1373, 1), (1387, 1), (1403, 1), (1427, 1), (1429, 2), (1457, 1), (1471, 1), (1489, 1), (1501, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1609, 1), (1621, 1), (1637, 1), (1657, 1), (1667, 1), (1679, 1), (1681, 1), (1719, 1), (1733, 1), (1769, 1), (1795, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1907, 1), (1927, 1), (1945, 1), (1979, 1), (2003, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 1), (2183, 1), (2197, 1), (2209, 1), (2243, 1), (2269, 1), (2273, 1), (2279, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2381, 1), (2411, 1), (2447, 1), (2449, 1), (2503, 1), (2521, 1), (2573, 1), (2593, 1), (2617, 1), (2621, 1), (2641, 1), (2677, 1), (2693, 1), (2701, 1), (2729, 1), (2731, 1), (2773, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2917, 1), (2993, 1), (3061, 1), (3079, 1), (3087, 1), (3119, 1), (3121, 1), (3173, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3533, 1), (3569, 1), (3571, 1), (3677, 1), (3697, 1), (3713, 1), (3739, 1), (3847, 1), (3907, 1), (3959, 1), (3977, 1), (3979, 1), (4003, 1), (4079, 1), (4189, 1), (4219, 1), (4283, 1), (4289, 1), (4351, 1), (4363, 1), (4421, 1), (4449, 1), (4489, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4759, 1), (4805, 1), (4861, 1), (4903, 1), (4909, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5105, 1), (5147, 1), (5149, 1), (5237, 1), (5303, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5609, 1), (5611, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5891, 1), (5893, 1), (6007, 1), (6077, 1), (6119, 1), (6121, 1), (6161, 1), (6187, 1), (6251, 1), (6283, 1), (6365, 1), (6551, 1), (6553, 1), (6631, 1), (6673, 1), (6731, 1), (6733, 1), (6863, 1), (6931, 1), (6961, 1), (7141, 1), (7207, 1), (7279, 1), (7363, 1), (7481, 1), (7507, 1), (7563, 1), (7577, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (7957, 1), (8009, 1), (8189, 1), (8191, 1), (8251, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8839, 1), (8977, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9521, 1), (9572, 1), (9617, 1), (9817, 1), (10009, 1), (10313, 1), (10357, 1), (10471, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10919, 1), (10921, 1), (10939, 1), (11087, 1), (11251, 1), (11261, 1), (11603, 1), (12011, 1), (12013, 1), (12083, 1), (12239, 1), (12241, 1), (12377, 1), (12763, 1), (12871, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13751, 1), (13859, 1), (13861, 1), (14279, 1), (14281, 1), (14587, 1), (14851, 1), (15469, 1), (15707, 1), (15709, 1), (15913, 1), (16207, 1), (16381, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17453, 1), (17503, 1), (17681, 1), (18017, 1), (18019, 1), (18233, 1), (18481, 1), (18563, 1), (19447, 1), (19889, 1), (19891, 1), (20021, 1), (20591, 1), (20593, 1), (20627, 1), (20837, 1), (21271, 1), (21419, 1), (21421, 1), (21839, 1), (21841, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (23561, 1), (23563, 1), (24023, 1), (24751, 1), (25741, 1), (26179, 1), (26519, 1), (26693, 1), (26927, 1), (27227, 1), (27719, 1), (27721, 1), (27847, 1), (28559, 1), (28829, 1), (29171, 1), (29173, 1), (29453, 1), (30029, 1), (30031, 1), (30941, 1), (31417, 1), (31907, 1), (32413, 1), (32761, 1), (33659, 1), (33661, 1), (34033, 1), (34319, 1), (34807, 1), (34907, 1), (36037, 1), (37127, 1), (37129, 1), (37699, 1), (38897, 1), (39269, 1), (39271, 1), (39779, 1), (40039, 1), (40841, 1), (42839, 1), (42841, 1), (43759, 1), (44879, 1), (44881, 1), (45379, 1), (46411, 1), (47123, 1), (48047, 1), (48049, 1), (48619, 1), (50009, 1), (50629, 1), (51479, 1), (51481, 1), (52361, 1), (53041, 1), (54697, 1), (55439, 1), (55441, 1), (55691, 1), (56723, 1), (58343, 1), (60059, 1), (61261, 1), (61879, 1), (62831, 1), (62833, 1), (65519, 1), (65521, 1), (67321, 1), (68069, 1), (70013, 1), (72071, 1), (72073, 1), (72929, 1), (72931, 1), (74257, 1), (75631, 1), (76577, 1), (78539, 1), (78541, 1), (79559, 1), (79561, 1), (80081, 1), (85681, 1), (87517, 1), (90089, 1), (90091, 1), (90757, 1), (92819, 1), (92821, 1), (94247, 1), (94249, 1), (97241, 1), (102101, 1), (102103, 1), (102959, 1), (102961, 1), (104719, 1), (111383, 1), (113447, 1), (116687, 1), (116689, 1), (117809, 1), (117811, 1), (120119, 1), (120121, 1), (125023, 1), (127627, 1), (134639, 1), (139229, 1), (139231, 1), (145861, 1), (157081, 1), (159119, 1), (159121, 1), (163363, 1), (170171, 1), (175031, 1), (175033, 1), (180179, 1), (180181, 1), (185639, 1), (185641, 1), (188497, 1), (191441, 1), (194479, 1), (204203, 1), (218789, 1), (218791, 1), (222767, 1), (222769, 1), (235619, 1), (235621, 1), (240239, 1), (240241, 1), (245045, 1), (272273, 1), (278459, 1), (278461, 1), (291719, 1), (291721, 1), (306307, 1), (314159, 1), (314161, 1)]
private def hits25 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 33, 34, 35, 39, 44, 51, 55, 65, 77, 84, 90, 104, 119, 143, 153, 220, 272, 560, 714, 935]
private theorem primes25 : ∀ e∈factors25, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors25.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower25 : 0 < 12252240 ∧ 39 ≤ oblongCount 12252240 :=
  ⟨by decide, score_lower (by decide) hits25 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper25 : (existing 12252240 (factorDivs factors25)).length ≤ 39 := by decide +kernel

private def factors26 : Table := [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs26 : Table := [(2, 2), (3, 7), (4, 1), (5, 6), (7, 5), (8, 1), (9, 1), (11, 2), (13, 2), (17, 2), (19, 15), (23, 14), (25, 4), (27, 1), (29, 11), (31, 12), (35, 1), (37, 9), (41, 8), (43, 7), (47, 6), (49, 1), (53, 7), (59, 5), (61, 6), (67, 7), (71, 6), (73, 5), (76, 1), (79, 7), (81, 1), (83, 5), (89, 7), (95, 1), (97, 5), (101, 5), (103, 5), (107, 5), (109, 5), (113, 4), (125, 1), (127, 4), (128, 1), (131, 4), (137, 3), (139, 4), (149, 2), (151, 3), (157, 4), (159, 1), (163, 2), (167, 3), (171, 1), (173, 3), (179, 4), (181, 3), (185, 1), (191, 2), (193, 1), (197, 1), (199, 2), (211, 3), (223, 3), (227, 2), (229, 2), (233, 3), (239, 2), (241, 2), (251, 1), (257, 2), (263, 2), (265, 1), (269, 1), (271, 1), (277, 1), (281, 2), (283, 1), (291, 1), (293, 3), (305, 1), (307, 2), (311, 1), (313, 1), (317, 2), (331, 3), (337, 1), (347, 2), (349, 1), (353, 1), (359, 1), (361, 1), (367, 1), (373, 2), (379, 1), (383, 1), (389, 1), (393, 1), (397, 3), (409, 3), (419, 1), (421, 3), (423, 1), (433, 1), (437, 2), (439, 1), (443, 1), (449, 1), (461, 1), (463, 2), (467, 2), (479, 1), (491, 2), (499, 1), (503, 1), (509, 1), (515, 1), (521, 2), (529, 2), (533, 1), (547, 2), (563, 1), (571, 2), (577, 2), (587, 1), (589, 2), (593, 1), (601, 1), (607, 1), (613, 2), (617, 1), (619, 1), (631, 1), (641, 1), (643, 2), (649, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 3), (683, 1), (701, 1), (709, 1), (713, 1), (719, 1), (725, 1), (727, 1), (739, 1), (751, 1), (757, 1), (769, 1), (773, 1), (779, 2), (809, 1), (817, 2), (821, 1), (829, 1), (831, 1), (839, 1), (841, 2), (851, 1), (853, 1), (857, 2), (859, 1), (863, 1), (881, 1), (883, 1), (893, 1), (907, 1), (911, 1), (937, 1), (947, 1), (953, 2), (967, 1), (971, 1), (989, 1), (991, 1), (997, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 1), (1031, 1), (1039, 1), (1061, 1), (1073, 1), (1087, 1), (1091, 2), (1093, 1), (1109, 1), (1121, 2), (1123, 1), (1171, 1), (1189, 1), (1201, 1), (1213, 1), (1223, 1), (1231, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1361, 1), (1369, 1), (1373, 1), (1381, 1), (1387, 1), (1403, 1), (1427, 1), (1429, 2), (1439, 1), (1457, 1), (1471, 1), (1489, 1), (1501, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1609, 1), (1621, 1), (1633, 1), (1637, 1), (1657, 1), (1667, 1), (1679, 1), (1681, 1), (1719, 1), (1733, 1), (1747, 1), (1759, 1), (1769, 1), (1795, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1907, 1), (1927, 1), (1945, 1), (1961, 1), (1979, 1), (2003, 1), (2017, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2081, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 1), (2183, 1), (2197, 1), (2209, 1), (2243, 1), (2263, 1), (2269, 1), (2273, 1), (2279, 1), (2285, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2357, 1), (2381, 1), (2411, 1), (2447, 1), (2449, 1), (2503, 1), (2521, 1), (2573, 1), (2593, 1), (2617, 1), (2621, 1), (2641, 1), (2677, 1), (2693, 1), (2701, 1), (2719, 1), (2729, 1), (2731, 1), (2773, 1), (2843, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2993, 1), (3031, 1), (3061, 1), (3079, 1), (3087, 1), (3119, 1), (3121, 1), (3167, 1), (3169, 1), (3173, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3359, 1), (3361, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3533, 1), (3559, 1), (3569, 1), (3571, 1), (3677, 1), (3697, 1), (3713, 1), (3739, 1), (3743, 1), (3847, 1), (3907, 1), (3929, 1), (3959, 1), (3971, 1), (3977, 1), (3979, 1), (4003, 1), (4079, 1), (4133, 1), (4189, 1), (4219, 1), (4243, 1), (4283, 1), (4289, 1), (4351, 1), (4363, 1), (4421, 1), (4435, 1), (4449, 1), (4489, 1), (4577, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4759, 1), (4786, 1), (4805, 1), (4853, 1), (4861, 1), (4897, 1), (4903, 1), (4909, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5105, 1), (5147, 1), (5149, 1), (5237, 1), (5279, 1), (5281, 1), (5303, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5609, 1), (5611, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5891, 1), (5893, 1), (5983, 1), (6007, 1), (6077, 1), (6119, 1), (6121, 1), (6161, 1), (6187, 1), (6241, 1), (6251, 1), (6283, 1), (6365, 1), (6551, 1), (6553, 1), (6631, 1), (6673, 1), (6731, 1), (6733, 1), (6863, 1), (6931, 1), (6961, 1), (7141, 1), (7207, 1), (7279, 1), (7363, 1), (7391, 1), (7393, 1), (7481, 1), (7507, 1), (7563, 1), (7577, 1), (7627, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (7957, 1), (8009, 1), (8159, 1), (8161, 1), (8189, 1), (8191, 1), (8237, 1), (8251, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8737, 1), (8839, 1), (8977, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9521, 1), (9617, 1), (9817, 1), (9901, 1), (9973, 1), (10009, 1), (10079, 1), (10313, 1), (10357, 1), (10471, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10771, 1), (10919, 1), (10921, 1), (10939, 1), (11087, 1), (11113, 1), (11251, 1), (11261, 1), (11423, 1), (11603, 1), (12011, 1), (12013, 1), (12083, 1), (12101, 1), (12113, 1), (12239, 1), (12241, 1), (12319, 1), (12377, 1), (12763, 1), (12823, 1), (12871, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13501, 1), (13729, 1), (13751, 1), (13859, 1), (13861, 1), (13963, 1), (14279, 1), (14281, 1), (14561, 1), (14587, 1), (14851, 1), (15469, 1), (15707, 1), (15709, 1), (15839, 1), (15913, 1), (16207, 1), (16381, 1), (16501, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17453, 1), (17503, 1), (17681, 1), (17951, 1), (18017, 1), (18019, 1), (18233, 1), (18481, 1), (18563, 1), (18719, 1), (18721, 1), (19039, 1), (19219, 1), (19447, 1), (19889, 1), (19891, 1), (20021, 1), (20591, 1), (20593, 1), (20627, 1), (20837, 1), (21271, 1), (21419, 1), (21421, 1), (21839, 1), (21841, 1), (22177, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (22879, 1), (23271, 1), (23561, 1), (23563, 1), (24023, 1), (24481, 1), (24751, 1), (25133, 1), (25741, 1), (25931, 1), (26179, 1), (26207, 1), (26209, 1), (26519, 1), (26693, 1), (26927, 1), (27227, 1), (27719, 1), (27721, 1), (27847, 1), (28559, 1), (28829, 1), (29171, 1), (29173, 1), (29417, 1), (29453, 1), (29921, 1), (30029, 1), (30031, 1), (30941, 1), (31417, 1), (31907, 1), (32033, 1), (32413, 1), (32761, 1), (33659, 1), (33661, 1), (34033, 1), (34271, 1), (34273, 1), (34319, 1), (34807, 1), (34907, 1), (35359, 1), (36037, 1), (36961, 1), (37127, 1), (37129, 1), (37699, 1), (38897, 1), (39269, 1), (39271, 1), (39779, 1), (40039, 1), (40841, 1), (41183, 1), (41887, 1), (42839, 1), (42841, 1), (43679, 1), (43759, 1), (44879, 1), (44881, 1), (45379, 1), (46411, 1), (46675, 1), (47123, 1), (48047, 1), (48049, 1), (48619, 1), (50009, 1), (50629, 1), (51479, 1), (51481, 1), (52361, 1), (53041, 1), (53387, 1), (53857, 1), (54697, 1), (55439, 1), (55441, 1), (55691, 1), (56723, 1), (57119, 1), (57121, 1), (58343, 1), (60059, 1), (61261, 1), (61879, 1), (62831, 1), (62833, 1), (63647, 1), (63649, 1), (65519, 1), (65521, 1), (67321, 1), (68069, 1), (68639, 1), (68641, 1), (70013, 1), (72071, 1), (72073, 1), (72929, 1), (72931, 1), (74257, 1), (75631, 1), (76577, 1), (78539, 1), (78541, 1), (79559, 1), (79561, 1), (80081, 1), (82507, 1), (85681, 1), (87517, 1), (89107, 1), (89759, 1), (90089, 1), (90091, 1), (90757, 1), (92819, 1), (92821, 1), (94247, 1), (94249, 1), (96097, 1), (97241, 1), (102101, 1), (102103, 1), (102959, 1), (102961, 1), (104719, 1), (106079, 1), (106081, 1), (110879, 1), (110881, 1), (111383, 1), (113447, 1), (116687, 1), (116689, 1), (117809, 1), (117811, 1), (120119, 1), (120121, 1), (125023, 1), (125663, 1), (127627, 1), (129653, 1), (131039, 1), (131041, 1), (134639, 1), (139229, 1), (139231, 1), (144997, 1), (145861, 1), (148513, 1), (157081, 1), (159119, 1), (159121, 1), (160159, 1)]
private def hits26 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 32, 33, 34, 35, 39, 44, 51, 55, 65, 77, 84, 90, 104, 119, 143, 153, 220, 272, 560, 714, 935]
private theorem primes26 : ∀ e∈factors26, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors26.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower26 : 0 < 24504480 ∧ 40 ≤ oblongCount 24504480 :=
  ⟨by decide, score_lower (by decide) hits26 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper26 : (existing 24504480 (factorDivs factors26)).length ≤ 40 := by decide +kernel

private def factors27 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs27 : Table := [(2, 3), (3, 1), (4, 2), (5, 6), (7, 6), (8, 1), (9, 1), (11, 2), (13, 2), (16, 1), (17, 1), (19, 14), (23, 14), (25, 4), (27, 1), (29, 10), (31, 12), (35, 1), (37, 9), (41, 8), (43, 9), (47, 7), (49, 1), (53, 9), (55, 1), (57, 1), (58, 1), (59, 7), (61, 5), (67, 7), (71, 6), (73, 6), (79, 7), (83, 5), (89, 7), (95, 1), (97, 5), (101, 5), (103, 5), (107, 5), (109, 5), (113, 5), (125, 1), (127, 5), (131, 5), (134, 1), (137, 3), (139, 3), (149, 3), (151, 3), (152, 1), (157, 4), (163, 2), (167, 4), (173, 3), (179, 4), (181, 2), (185, 1), (191, 2), (193, 2), (197, 1), (199, 2), (211, 2), (223, 2), (227, 2), (229, 3), (233, 2), (239, 2), (241, 2), (251, 1), (256, 1), (257, 2), (263, 1), (265, 1), (269, 1), (271, 2), (277, 2), (281, 3), (283, 1), (289, 1), (293, 2), (307, 3), (311, 1), (313, 1), (317, 2), (319, 1), (331, 3), (337, 1), (347, 2), (349, 1), (353, 1), (359, 1), (361, 1), (367, 1), (373, 2), (379, 2), (383, 1), (389, 1), (397, 3), (401, 1), (409, 3), (419, 1), (421, 3), (431, 1), (433, 2), (437, 2), (439, 2), (443, 1), (449, 1), (457, 1), (461, 1), (463, 2), (467, 2), (475, 1), (491, 2), (499, 1), (503, 1), (505, 1), (509, 1), (515, 1), (521, 2), (526, 1), (529, 2), (533, 1), (541, 1), (547, 2), (563, 1), (571, 2), (573, 1), (577, 2), (589, 2), (593, 1), (601, 1), (607, 1), (613, 2), (617, 1), (619, 1), (631, 2), (641, 1), (643, 1), (649, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 2), (679, 1), (683, 1), (701, 2), (703, 1), (709, 1), (713, 1), (719, 1), (725, 1), (727, 1), (739, 1), (743, 1), (751, 1), (757, 2), (769, 1), (773, 1), (779, 2), (809, 1), (817, 2), (829, 1), (839, 1), (841, 2), (851, 1), (853, 1), (857, 2), (859, 1), (863, 1), (877, 1), (881, 1), (883, 1), (893, 1), (911, 1), (919, 1), (937, 1), (947, 1), (953, 2), (967, 1), (971, 1), (983, 1), (989, 1), (991, 1), (997, 1), (1004, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 1), (1029, 1), (1031, 1), (1039, 2), (1049, 1), (1061, 1), (1073, 1), (1081, 1), (1087, 1), (1091, 2), (1093, 1), (1103, 1), (1109, 1), (1121, 1), (1123, 2), (1147, 1), (1163, 1), (1171, 1), (1187, 1), (1189, 2), (1201, 1), (1213, 1), (1223, 2), (1229, 1), (1231, 1), (1247, 1), (1259, 1), (1271, 1), (1285, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1361, 1), (1373, 1), (1379, 1), (1387, 1), (1403, 2), (1427, 1), (1429, 2), (1457, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 1), (1637, 1), (1657, 1), (1663, 1), (1667, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1733, 1), (1765, 1), (1769, 1), (1787, 1), (1795, 1), (1817, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1907, 1), (1927, 1), (1931, 1), (1945, 1), (1979, 1), (2003, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 2), (2183, 1), (2197, 1), (2209, 2), (2243, 1), (2269, 1), (2273, 1), (2279, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2377, 1), (2381, 1), (2411, 1), (2413, 1), (2447, 1), (2449, 1), (2503, 1), (2521, 2), (2573, 1), (2593, 1), (2599, 1), (2617, 1), (2621, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2701, 1), (2729, 1), (2731, 1), (2773, 1), (2809, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2917, 1), (2921, 1), (2969, 1), (2971, 1), (2983, 1), (2993, 1), (3023, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3119, 1), (3121, 1), (3173, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3511, 1), (3533, 1), (3569, 1), (3571, 1), (3671, 1), (3673, 1), (3677, 1), (3697, 1), (3713, 1), (3739, 1), (3779, 1), (3781, 1), (3847, 1), (3907, 1), (3931, 1), (3959, 1), (3977, 1), (3979, 1), (4003, 1), (4079, 1), (4157, 1), (4159, 1), (4177, 1), (4189, 1), (4219, 1), (4283, 1), (4289, 1), (4351, 1), (4363, 1), (4421, 1), (4489, 1), (4591, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4751, 1), (4759, 1), (4805, 1), (4861, 1), (4903, 1), (4909, 1), (4943, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5105, 1), (5141, 1), (5147, 1), (5149, 1), (5197, 1), (5221, 1), (5237, 1), (5303, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5609, 1), (5611, 1), (5617, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5891, 1), (5893, 1), (5939, 1), (6007, 1), (6077, 1), (6119, 1), (6121, 1), (6143, 1), (6161, 1), (6187, 1), (6251, 1), (6283, 1), (6311, 1), (6365, 1), (6397, 1), (6427, 1), (6551, 1), (6553, 1), (6631, 1), (6653, 1), (6673, 1), (6731, 1), (6733, 1), (6757, 1), (6863, 1), (6931, 1), (6961, 1), (7019, 1), (7141, 1), (7207, 1), (7213, 1), (7279, 1), (7363, 1), (7459, 1), (7481, 1), (7507, 1), (7559, 1), (7561, 1), (7577, 1), (7723, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (7957, 1), (8009, 1), (8033, 1), (8189, 1), (8191, 1), (8251, 1), (8317, 1), (8446, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8839, 1), (8977, 1), (9179, 1), (9181, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9493, 1), (9521, 1), (9547, 1), (9572, 1), (9617, 1), (9817, 1), (9827, 1), (9829, 1), (10009, 1), (10097, 1), (10099, 1), (10313, 1), (10357, 1), (10471, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10811, 1), (10849, 1), (10919, 1), (10921, 1), (10939, 1), (11087, 1), (11251, 1), (11261, 1), (11603, 1), (11881, 1), (11933, 1), (12011, 1), (12013, 1), (12083, 1), (12151, 1), (12239, 1), (12241, 1), (12377, 1), (12763, 1), (12851, 1), (12853, 1), (12871, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13513, 1), (13639, 1), (13751, 1), (13859, 1), (13861, 1), (14039, 1), (14041, 1), (14137, 1), (14279, 1), (14281, 1), (14587, 1), (14851, 1), (15121, 1), (15443, 1), (15469, 1), (15707, 1), (15709, 1), (15913, 1), (16157, 1), (16207, 1), (16381, 1), (16409, 1), (16631, 1), (16633, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17453, 1), (17503, 1), (17671, 1), (17681, 1), (17869, 1), (18017, 1), (18019, 1), (18233, 1), (18481, 1), (18563, 1), (19447, 1), (19889, 1), (19891, 1), (20021, 1), (20197, 1), (20591, 1), (20593, 1), (20627, 1), (20789, 1), (20837, 1), (21271, 1), (21419, 1), (21421, 1), (21839, 1), (21841, 1), (22063, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (22973, 1), (23561, 1), (23563, 1), (23759, 1), (23761, 1), (23867, 1), (23869, 1), (24023, 1), (24569, 1), (24571, 1), (24751, 1), (25703, 1), (25741, 1), (26179, 1), (26255, 1), (26519, 1), (26693, 1), (26927, 1), (27187, 1), (27227, 1), (27719, 1), (27721, 1), (27847, 1), (28079, 1), (28081, 1), (28559, 1), (28829, 1), (29171, 1), (29173, 1), (29453, 1), (30029, 1), (30031, 1), (30887, 1), (30941, 1), (31417, 1), (31907, 1), (32129, 1), (32413, 1), (32761, 1), (32819, 1), (33263, 1), (33415, 1), (33659, 1), (33661, 1), (34033, 1), (34097, 1), (34319, 1), (34807, 1), (34907, 1), (36037, 1), (36719, 1), (36721, 1), (37127, 1), (37129, 1), (37507, 1), (37699, 1), (38609, 1), (38611, 1), (38897, 1), (39269, 1), (39271, 1), (39311, 1), (39313, 1), (39779, 1), (40039, 1), (40393, 1), (40841, 1), (41023, 1), (41579, 1), (41581, 1), (42839, 1), (42841, 1), (43243, 1), (43499, 1), (43759, 1), (44179, 1), (44879, 1), (44881, 1), (45379, 1), (46411, 1), (47123, 1), (47737, 1), (48047, 1), (48049, 1), (48619, 1), (49139, 1), (49141, 1), (50009, 1), (50489, 1), (50629, 1), (51407, 1), (51409, 1), (51479, 1), (51481, 1), (52211, 1), (52361, 1), (53041, 1), (54053, 1), (54697, 1), (55439, 1), (55441, 1), (55691, 1), (56549, 1), (56723, 1), (57703, 1), (58343, 1), (59669, 1), (59671, 1), (60059, 1), (61261, 1), (61777, 1), (61879, 1), (62831, 1), (62833, 1), (63593, 1), (64261, 1), (65519, 1), (65521, 1), (67321, 1), (67567, 1), (68069, 1), (70013, 1), (70687, 1), (72071, 1), (72073, 1), (72929, 1), (72931, 1), (74257, 1), (75631, 1), (76577, 1), (77219, 1), (77221, 1), (78539, 1), (78541, 1), (79559, 1), (79561, 1), (80081, 1), (80783, 1), (83159, 1), (83537, 1), (83539, 1), (85681, 1), (87517, 1), (88357, 1), (90089, 1), (90091, 1), (90757, 1), (92819, 1), (92821, 1), (93767, 1), (94247, 1), (94249, 1), (95471, 1), (97241, 1), (98279, 1), (98281, 1), (100979, 1), (100981, 1), (102101, 1), (102103, 1), (102959, 1), (102961, 1), (104719, 1), (105019, 1), (108107, 1), (108109, 1)]
private def hits27 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 26, 27, 33, 34, 35, 39, 44, 51, 54, 55, 65, 77, 84, 90, 104, 119, 135, 143, 153, 220, 272, 560, 594, 714, 935]
private theorem primes27 : ∀ e∈factors27, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors27.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower27 : 0 < 36756720 ∧ 44 ≤ oblongCount 36756720 :=
  ⟨by decide, score_lower (by decide) hits27 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper27 : (existing 36756720 (factorDivs factors27)).length ≤ 44 := by decide +kernel

private def factors28 : Table := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs28 : Table := [(2, 2), (3, 1), (4, 1), (5, 7), (7, 6), (8, 1), (9, 1), (11, 2), (13, 2), (17, 2), (19, 16), (23, 15), (25, 4), (27, 1), (29, 12), (31, 14), (35, 1), (37, 10), (41, 9), (43, 10), (47, 7), (49, 1), (53, 10), (55, 1), (57, 1), (59, 7), (61, 6), (67, 8), (71, 6), (73, 6), (76, 1), (79, 7), (83, 6), (89, 8), (95, 1), (97, 6), (101, 5), (103, 5), (107, 6), (109, 6), (113, 5), (125, 1), (127, 5), (128, 1), (131, 6), (137, 3), (139, 4), (141, 1), (149, 3), (151, 4), (157, 4), (163, 2), (167, 4), (173, 4), (179, 4), (181, 3), (185, 1), (191, 2), (193, 2), (197, 1), (199, 2), (211, 3), (223, 3), (227, 2), (229, 3), (233, 3), (239, 2), (241, 2), (251, 1), (257, 2), (263, 2), (265, 1), (269, 2), (271, 2), (277, 2), (281, 3), (283, 1), (289, 1), (293, 3), (305, 1), (307, 3), (311, 1), (313, 1), (317, 2), (319, 1), (331, 3), (337, 1), (347, 2), (349, 1), (353, 2), (359, 1), (361, 1), (367, 2), (373, 3), (379, 2), (383, 1), (389, 1), (397, 3), (401, 1), (409, 3), (419, 1), (421, 3), (431, 1), (433, 2), (437, 2), (439, 2), (443, 1), (449, 1), (457, 1), (461, 1), (463, 2), (467, 2), (475, 1), (479, 1), (491, 2), (499, 1), (502, 1), (503, 1), (505, 1), (509, 1), (515, 1), (521, 2), (529, 2), (533, 1), (541, 1), (547, 2), (563, 1), (571, 2), (573, 1), (577, 3), (587, 1), (589, 2), (593, 2), (601, 1), (607, 1), (613, 2), (617, 2), (619, 1), (631, 2), (641, 1), (643, 2), (649, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 3), (679, 1), (683, 1), (701, 2), (703, 1), (709, 1), (713, 1), (719, 2), (725, 1), (727, 1), (739, 1), (743, 1), (751, 1), (757, 2), (769, 1), (773, 1), (779, 2), (809, 1), (817, 2), (821, 1), (829, 1), (839, 1), (841, 2), (851, 1), (853, 1), (857, 2), (859, 1), (863, 2), (877, 1), (881, 1), (883, 1), (893, 1), (907, 1), (911, 1), (919, 1), (925, 1), (937, 1), (947, 1), (953, 2), (967, 1), (971, 2), (983, 1), (989, 1), (991, 1), (997, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 2), (1029, 1), (1031, 1), (1039, 2), (1049, 1), (1061, 1), (1073, 1), (1081, 1), (1087, 1), (1091, 2), (1093, 1), (1103, 1), (1109, 1), (1121, 2), (1123, 2), (1147, 1), (1163, 1), (1171, 1), (1187, 1), (1189, 2), (1201, 1), (1213, 1), (1223, 2), (1229, 1), (1231, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1285, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1361, 1), (1369, 1), (1373, 1), (1379, 1), (1381, 1), (1387, 1), (1403, 2), (1427, 1), (1429, 2), (1439, 1), (1457, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 1), (1633, 1), (1637, 1), (1657, 1), (1663, 1), (1667, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1733, 1), (1747, 1), (1759, 1), (1765, 1), (1769, 1), (1787, 1), (1795, 1), (1817, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1901, 1), (1907, 1), (1927, 1), (1931, 1), (1945, 1), (1961, 1), (1979, 1), (2003, 1), (2017, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2081, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 2), (2183, 1), (2197, 1), (2209, 2), (2243, 1), (2263, 1), (2269, 1), (2273, 1), (2279, 1), (2285, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2357, 1), (2377, 1), (2381, 1), (2411, 1), (2413, 1), (2447, 1), (2449, 1), (2503, 1), (2521, 2), (2573, 1), (2593, 1), (2599, 1), (2617, 1), (2621, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2701, 1), (2719, 1), (2729, 1), (2731, 1), (2749, 1), (2773, 1), (2809, 1), (2843, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2921, 1), (2969, 1), (2971, 1), (2983, 1), (2993, 1), (3023, 1), (3031, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3119, 1), (3121, 1), (3167, 1), (3169, 1), (3173, 1), (3203, 1), (3217, 1), (3277, 1), (3337, 1), (3359, 1), (3361, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3511, 1), (3533, 1), (3559, 1), (3569, 1), (3571, 1), (3671, 1), (3673, 1), (3677, 1), (3697, 1), (3713, 1), (3739, 1), (3743, 1), (3779, 1), (3781, 1), (3847, 1), (3907, 1), (3929, 1), (3931, 1), (3959, 1), (3971, 1), (3977, 1), (3979, 1), (4003, 1), (4079, 1), (4133, 1), (4157, 1), (4159, 1), (4177, 1), (4189, 1), (4219, 1), (4223, 1), (4243, 1), (4283, 1), (4289, 1), (4321, 1), (4351, 1), (4363, 1), (4421, 1), (4435, 1), (4489, 1), (4577, 1), (4591, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4751, 1), (4759, 1), (4786, 1), (4805, 1), (4853, 1), (4861, 1), (4897, 1), (4903, 1), (4909, 1), (4943, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5105, 1), (5141, 1), (5147, 1), (5149, 1), (5197, 1), (5221, 1), (5237, 1), (5279, 1), (5281, 1), (5303, 1), (5339, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5609, 1), (5611, 1), (5617, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5891, 1), (5893, 1), (5939, 1), (5983, 1), (6007, 1), (6047, 1), (6049, 1), (6077, 1), (6119, 1), (6121, 1), (6143, 1), (6161, 1), (6187, 1), (6241, 1), (6251, 1), (6283, 1), (6311, 1), (6365, 1), (6397, 1), (6427, 1), (6551, 1), (6553, 1), (6631, 1), (6653, 1), (6673, 1), (6731, 1), (6733, 1), (6757, 1), (6863, 1), (6931, 1), (6961, 1), (7019, 1), (7141, 1), (7207, 1), (7213, 1), (7279, 1), (7363, 1), (7391, 1), (7393, 1), (7459, 1), (7481, 1), (7507, 1), (7559, 1), (7561, 1), (7577, 1), (7627, 1), (7723, 1), (7757, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (7957, 1), (8009, 1), (8023, 1), (8033, 1), (8159, 1), (8161, 1), (8189, 1), (8191, 1), (8237, 1), (8251, 1), (8317, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8737, 1), (8839, 1), (8977, 1), (9179, 1), (9181, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9493, 1), (9521, 1), (9547, 1), (9617, 1), (9817, 1), (9827, 1), (9829, 1), (9901, 1), (9973, 1), (10009, 1), (10079, 1), (10097, 1), (10099, 1), (10313, 1), (10357, 1), (10471, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10771, 1), (10811, 1), (10849, 1), (10919, 1), (10921, 1), (10939, 1), (11087, 1), (11113, 1), (11233, 1), (11251, 1), (11261, 1), (11423, 1), (11603, 1), (11881, 1), (11933, 1), (12011, 1), (12013, 1), (12083, 1), (12101, 1), (12113, 1), (12151, 1), (12239, 1), (12241, 1), (12319, 1), (12377, 1), (12763, 1), (12823, 1), (12851, 1), (12853, 1), (12871, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13501, 1), (13513, 1), (13639, 1), (13729, 1), (13751, 1), (13859, 1), (13861, 1), (13963, 1), (14039, 1), (14041, 1), (14137, 1), (14279, 1), (14281, 1), (14561, 1), (14587, 1), (14687, 1), (14689, 1), (14851, 1), (15121, 1), (15443, 1), (15469, 1), (15707, 1), (15709, 1), (15839, 1), (15913, 1), (16157, 1), (16207, 1), (16381, 1), (16409, 1), (16501, 1), (16631, 1), (16633, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17453, 1), (17503, 1), (17671, 1), (17681, 1), (17869, 1), (17951, 1), (18017, 1), (18019, 1), (18233, 1), (18481, 1), (18563, 1), (18719, 1), (18721, 1), (19039, 1), (19219, 1), (19447, 1), (19567, 1), (19889, 1), (19891, 1), (20021, 1), (20197, 1), (20563, 1), (20591, 1), (20593, 1), (20627, 1), (20789, 1), (20837, 1), (21271, 1), (21419, 1), (21421, 1), (21839, 1), (21841, 1), (22063, 1), (22177, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (22879, 1), (22973, 1), (23081, 1), (23561, 1), (23563, 1), (23759, 1), (23761, 1), (23867, 1), (23869, 1), (24023, 1), (24481, 1), (24569, 1), (24571, 1), (24751, 1), (25133, 1), (25703, 1), (25741, 1), (25931, 1), (26179, 1), (26207, 1), (26209, 1), (26255, 1), (26519, 1), (26693, 1), (26927, 1), (27187, 1), (27227, 1), (27719, 1), (27721, 1), (27847, 1), (28079, 1), (28081, 1), (28559, 1), (28829, 1), (29171, 1), (29173, 1), (29417, 1), (29453, 1), (29921, 1), (30029, 1), (30031, 1), (30241, 1), (30887, 1), (30941, 1), (31417, 1), (31907, 1), (32033, 1), (32129, 1), (32413, 1), (32761, 1), (32819, 1), (33263, 1), (33415, 1), (33659, 1), (33661, 1), (34033, 1), (34097, 1), (34271, 1), (34273, 1), (34319, 1), (34807, 1), (34907, 1), (35359, 1), (36037, 1), (36719, 1), (36721, 1), (36961, 1), (37127, 1), (37129, 1), (37507, 1), (37699, 1), (38189, 1), (38609, 1), (38611, 1), (38897, 1), (39269, 1), (39271, 1), (39311, 1), (39313, 1), (39779, 1), (40039, 1), (40393, 1), (40841, 1), (41023, 1), (41183, 1), (41579, 1), (41581, 1), (41887, 1), (42839, 1), (42841, 1), (43243, 1), (43499, 1), (43679, 1), (43759, 1), (44179, 1), (44879, 1), (44881, 1), (45379, 1), (46411, 1), (46675, 1), (47123, 1), (47519, 1), (47521, 1), (47737, 1), (48047, 1), (48049, 1), (48619, 1), (49139, 1), (49141, 1), (50009, 1), (50489, 1), (50629, 1), (51407, 1), (51409, 1), (51479, 1), (51481, 1), (52211, 1), (52361, 1), (53041, 1), (53387, 1), (53857, 1), (54053, 1)]
private def hits28 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 26, 27, 32, 33, 34, 35, 39, 44, 51, 54, 55, 65, 77, 84, 90, 104, 119, 135, 143, 153, 220, 272, 351, 560, 594, 714, 935, 2079]
private theorem primes28 : ∀ e∈factors28, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors28.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower28 : 0 < 73513440 ∧ 47 ≤ oblongCount 73513440 :=
  ⟨by decide, score_lower (by decide) hits28 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper28 : (existing 73513440 (factorDivs factors28)).length ≤ 47 := by decide +kernel

private def factors29 : Table := [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs29 : Table := [(2, 1), (3, 1), (4, 1), (5, 7), (7, 7), (9, 1), (11, 3), (13, 2), (17, 2), (19, 17), (23, 16), (25, 4), (27, 1), (29, 13), (31, 14), (35, 1), (37, 10), (38, 1), (41, 9), (43, 10), (47, 9), (49, 1), (53, 10), (55, 1), (57, 1), (59, 7), (61, 6), (64, 1), (67, 8), (71, 6), (73, 6), (79, 8), (83, 7), (89, 8), (95, 1), (97, 6), (101, 5), (103, 5), (107, 7), (109, 6), (113, 5), (115, 1), (125, 1), (127, 5), (131, 6), (137, 4), (139, 4), (141, 1), (149, 4), (151, 4), (157, 5), (163, 2), (167, 4), (173, 4), (179, 4), (181, 4), (185, 1), (191, 3), (193, 3), (197, 1), (199, 2), (211, 3), (223, 3), (227, 3), (229, 3), (233, 3), (239, 2), (241, 2), (251, 3), (257, 2), (259, 1), (263, 2), (265, 1), (269, 3), (271, 2), (277, 3), (281, 3), (283, 1), (289, 1), (293, 3), (305, 1), (307, 3), (311, 1), (313, 1), (317, 2), (319, 1), (323, 1), (331, 3), (337, 1), (339, 1), (347, 2), (349, 1), (353, 2), (359, 1), (361, 1), (367, 2), (373, 3), (379, 3), (383, 1), (389, 1), (397, 3), (401, 1), (409, 3), (419, 1), (421, 3), (431, 1), (433, 2), (437, 2), (439, 2), (443, 1), (449, 2), (457, 1), (461, 1), (463, 2), (467, 2), (475, 1), (479, 1), (491, 2), (499, 2), (503, 2), (505, 1), (509, 1), (515, 1), (521, 2), (529, 2), (533, 1), (541, 1), (547, 2), (563, 1), (571, 3), (573, 1), (577, 4), (587, 1), (589, 2), (593, 2), (601, 1), (607, 1), (613, 2), (617, 2), (619, 1), (631, 2), (641, 1), (643, 2), (647, 1), (649, 1), (653, 1), (655, 1), (659, 2), (661, 1), (667, 1), (673, 3), (679, 1), (683, 1), (701, 2), (703, 2), (709, 1), (713, 1), (719, 2), (725, 1), (727, 1), (739, 1), (743, 1), (751, 1), (757, 2), (769, 1), (773, 1), (779, 2), (809, 1), (817, 2), (821, 1), (829, 1), (839, 1), (841, 2), (851, 1), (853, 1), (857, 2), (859, 1), (863, 2), (877, 1), (881, 1), (883, 1), (893, 1), (907, 1), (911, 1), (919, 1), (925, 1), (937, 1), (943, 1), (947, 1), (953, 3), (961, 1), (967, 1), (971, 2), (983, 1), (989, 1), (991, 1), (997, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 2), (1029, 1), (1031, 1), (1039, 2), (1049, 1), (1061, 1), (1073, 1), (1081, 1), (1087, 2), (1091, 2), (1093, 1), (1103, 1), (1109, 1), (1121, 2), (1123, 2), (1147, 1), (1163, 1), (1165, 1), (1171, 1), (1187, 1), (1189, 2), (1201, 1), (1213, 1), (1223, 2), (1229, 1), (1231, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1285, 1), (1289, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1361, 1), (1369, 1), (1373, 1), (1379, 1), (1381, 1), (1387, 2), (1399, 1), (1403, 2), (1427, 1), (1429, 2), (1439, 1), (1457, 1), (1471, 1), (1483, 1), (1489, 1), (1501, 1), (1511, 1), (1523, 1), (1531, 1), (1541, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 1), (1633, 1), (1637, 1), (1643, 1), (1657, 1), (1663, 1), (1667, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1733, 1), (1747, 1), (1759, 1), (1765, 1), (1769, 1), (1783, 1), (1787, 1), (1795, 1), (1817, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1901, 1), (1907, 1), (1927, 1), (1931, 1), (1945, 1), (1961, 1), (1979, 1), (2003, 1), (2017, 1), (2039, 1), (2047, 2), (2053, 1), (2059, 1), (2063, 1), (2077, 1), (2081, 1), (2111, 1), (2113, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 2), (2161, 2), (2179, 1), (2183, 1), (2197, 1), (2209, 2), (2239, 1), (2243, 1), (2263, 1), (2269, 1), (2273, 1), (2279, 1), (2285, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2357, 1), (2377, 1), (2381, 1), (2393, 1), (2411, 1), (2413, 1), (2419, 1), (2437, 1), (2447, 1), (2449, 1), (2503, 1), (2521, 2), (2539, 1), (2573, 1), (2593, 1), (2599, 1), (2609, 1), (2617, 1), (2621, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2701, 1), (2719, 1), (2729, 1), (2731, 1), (2749, 1), (2773, 1), (2809, 1), (2843, 1), (2857, 1), (2861, 1), (2879, 1), (2881, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2921, 1), (2957, 1), (2969, 1), (2971, 1), (2983, 1), (2993, 1), (3023, 1), (3031, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3119, 1), (3121, 1), (3167, 1), (3169, 1), (3173, 1), (3203, 1), (3209, 1), (3217, 1), (3277, 1), (3337, 1), (3359, 1), (3361, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3511, 1), (3533, 1), (3559, 1), (3569, 1), (3571, 1), (3637, 1), (3667, 1), (3671, 1), (3673, 1), (3677, 1), (3697, 1), (3713, 1), (3739, 1), (3743, 1), (3779, 1), (3781, 1), (3847, 1), (3907, 1), (3929, 1), (3931, 1), (3959, 1), (3971, 1), (3977, 1), (3979, 1), (3989, 1), (4003, 1), (4031, 1), (4033, 1), (4079, 1), (4133, 1), (4157, 1), (4159, 2), (4177, 1), (4189, 1), (4219, 1), (4223, 1), (4231, 1), (4243, 1), (4271, 1), (4283, 1), (4289, 1), (4321, 1), (4351, 1), (4363, 1), (4421, 1), (4435, 1), (4451, 1), (4489, 1), (4493, 1), (4577, 1), (4591, 1), (4603, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4751, 1), (4759, 1), (4805, 1), (4853, 1), (4861, 1), (4897, 1), (4903, 1), (4909, 1), (4943, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5105, 1), (5129, 1), (5141, 1), (5147, 1), (5149, 1), (5197, 1), (5221, 1), (5237, 1), (5279, 1), (5281, 1), (5303, 1), (5339, 1), (5441, 1), (5459, 1), (5461, 1), (5543, 1), (5569, 1), (5585, 1), (5609, 1), (5611, 1), (5617, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5875, 1), (5891, 1), (5893, 1), (5939, 1), (5983, 1), (6007, 1), (6047, 1), (6049, 1), (6077, 1), (6119, 1), (6121, 1), (6143, 1), (6161, 1), (6187, 1), (6241, 1), (6251, 1), (6283, 1), (6311, 1), (6337, 1), (6365, 1), (6397, 1), (6427, 1), (6551, 1), (6553, 1), (6607, 1), (6631, 1), (6649, 1), (6653, 1), (6673, 1), (6719, 1), (6731, 1), (6733, 1), (6757, 1), (6863, 1), (6931, 1), (6961, 1), (7019, 1), (7141, 1), (7181, 1), (7207, 1), (7213, 1), (7279, 1), (7363, 1), (7391, 1), (7393, 1), (7459, 1), (7481, 1), (7487, 1), (7489, 1), (7507, 1), (7559, 1), (7561, 1), (7577, 1), (7627, 1), (7723, 1), (7757, 1), (7789, 1), (7853, 1), (7919, 1), (7921, 1), (7957, 1), (8009, 1), (8023, 1), (8033, 1), (8159, 1), (8161, 1), (8189, 1), (8191, 1), (8213, 1), (8237, 1), (8251, 1), (8317, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8639, 1), (8641, 1), (8737, 1), (8839, 1), (8977, 1), (9151, 1), (9179, 1), (9181, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9493, 1), (9521, 1), (9547, 1), (9617, 1), (9791, 1), (9817, 1), (9827, 1), (9829, 1), (9901, 1), (9973, 1), (10009, 1), (10079, 1), (10097, 1), (10099, 1), (10103, 1), (10211, 1), (10313, 1), (10357, 1), (10471, 1), (10559, 1), (10561, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10771, 1), (10811, 1), (10849, 1), (10919, 1), (10921, 1), (10939, 1), (11087, 1), (11113, 1), (11233, 1), (11251, 1), (11261, 1), (11423, 1), (11603, 1), (11767, 1), (11881, 1), (11933, 1), (11969, 1), (12011, 1), (12013, 1), (12083, 1), (12097, 1), (12101, 1), (12113, 1), (12151, 1), (12239, 1), (12241, 1), (12319, 1), (12377, 1), (12479, 1), (12763, 1), (12823, 1), (12851, 1), (12853, 1), (12871, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13501, 1), (13513, 1), (13577, 1), (13639, 1), (13709, 1), (13729, 1), (13751, 1), (13859, 1), (13861, 1), (13963, 1), (14039, 1), (14041, 1), (14137, 1), (14143, 1), (14279, 1), (14281, 1), (14561, 1), (14587, 1), (14687, 1), (14689, 1), (14783, 1), (14851, 1), (15121, 1), (15443, 1), (15469, 1), (15707, 1), (15709, 1), (15839, 1), (15913, 1), (16157, 1), (16207, 1), (16319, 1), (16321, 1), (16381, 1), (16409, 1), (16501, 1), (16631, 1), (16633, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17287, 1), (17453, 1), (17471, 1), (17473, 1), (17503, 1), (17671, 1), (17681, 1), (17869, 1), (17951, 1), (18017, 1), (18019, 1), (18233, 1), (18481, 1), (18563, 1), (18719, 1), (18721, 1), (19007, 1), (19009, 1), (19039, 1), (19219, 1), (19333, 1), (19447, 1), (19567, 1), (19889, 1), (19891, 1), (20021, 1), (20159, 1), (20161, 1), (20197, 1), (20563, 1), (20591, 1), (20593, 1), (20627, 1), (20789, 1), (20837, 1), (20983, 1), (21271, 1), (21419, 1), (21421, 1), (21839, 1), (21841, 1), (22063, 1), (22177, 1), (22277, 1), (22439, 1), (22441, 1), (22523, 1), (22849, 1), (22879, 1), (22973, 1), (23081, 1), (23561, 1), (23563, 1), (23759, 1), (23761, 1), (23867, 1), (23869, 1), (24023, 1), (24481, 1), (24569, 1), (24571, 1), (24641, 1), (24751, 1), (25133, 1), (25703, 1), (25741, 1), (25931, 1), (26179, 1), (26207, 1), (26209, 1), (26255, 1), (26363, 1), (26519, 1), (26693, 1), (26927, 1)]
private def hits29 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 26, 27, 32, 33, 34, 35, 39, 44, 51, 54, 55, 63, 64, 65, 77, 84, 90, 104, 119, 135, 143, 153, 220, 272, 351, 560, 594, 714, 935, 2079]
private theorem primes29 : ∀ e∈factors29, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors29.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower29 : 0 < 147026880 ∧ 49 ≤ oblongCount 147026880 :=
  ⟨by decide, score_lower (by decide) hits29 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper29 : (existing 147026880 (factorDivs factors29)).length ≤ 49 := by decide +kernel

private def factors30 : Table := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs30 : Table := [(2, 4), (3, 2), (4, 2), (5, 4), (7, 9), (8, 1), (9, 2), (11, 3), (13, 3), (16, 1), (17, 2), (19, 19), (23, 16), (25, 1), (27, 1), (29, 12), (31, 13), (37, 12), (41, 9), (43, 11), (47, 7), (49, 1), (53, 12), (57, 1), (58, 1), (59, 9), (61, 7), (62, 1), (67, 8), (71, 7), (73, 7), (79, 7), (83, 5), (89, 7), (92, 1), (95, 1), (97, 6), (101, 7), (103, 8), (107, 7), (109, 6), (113, 6), (127, 6), (131, 7), (134, 1), (137, 5), (139, 4), (145, 1), (148, 1), (149, 5), (151, 5), (152, 1), (157, 5), (163, 4), (167, 5), (173, 3), (179, 4), (181, 2), (191, 3), (193, 3), (197, 2), (199, 3), (211, 2), (223, 2), (227, 3), (229, 3), (233, 3), (239, 3), (241, 2), (251, 1), (256, 1), (257, 4), (263, 2), (269, 1), (271, 2), (277, 3), (281, 3), (283, 2), (287, 1), (289, 1), (293, 3), (303, 1), (307, 4), (311, 2), (313, 1), (317, 2), (319, 1), (331, 3), (337, 3), (347, 2), (349, 3), (353, 2), (359, 2), (361, 2), (367, 2), (373, 2), (379, 3), (383, 2), (389, 2), (397, 3), (401, 2), (409, 3), (419, 1), (421, 3), (431, 1), (433, 3), (437, 2), (439, 2), (443, 1), (449, 2), (457, 1), (461, 1), (463, 2), (464, 1), (467, 3), (472, 1), (487, 1), (491, 3), (499, 1), (503, 1), (509, 1), (521, 2), (523, 1), (526, 1), (529, 2), (533, 1), (541, 2), (547, 2), (551, 1), (557, 1), (563, 1), (569, 1), (571, 2), (573, 1), (577, 2), (589, 2), (593, 1), (599, 1), (601, 2), (607, 1), (613, 2), (617, 1), (619, 2), (631, 2), (641, 1), (643, 1), (649, 1), (659, 2), (661, 2), (667, 1), (673, 2), (679, 1), (683, 1), (701, 3), (703, 1), (707, 1), (709, 2), (713, 1), (719, 1), (721, 1), (727, 2), (733, 1), (739, 1), (743, 2), (751, 1), (757, 2), (769, 1), (773, 1), (779, 3), (787, 1), (809, 1), (817, 2), (829, 1), (839, 1), (841, 2), (851, 2), (853, 2), (857, 2), (859, 2), (863, 1), (877, 1), (881, 1), (883, 1), (893, 1), (899, 1), (911, 1), (919, 1), (937, 1), (943, 1), (947, 1), (953, 2), (961, 1), (967, 1), (971, 1), (983, 1), (989, 1), (991, 1), (997, 1), (1004, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 2), (1029, 1), (1031, 1), (1039, 3), (1049, 2), (1051, 1), (1061, 1), (1073, 1), (1081, 1), (1087, 1), (1091, 2), (1093, 2), (1097, 1), (1103, 2), (1109, 1), (1121, 1), (1123, 2), (1127, 1), (1147, 1), (1163, 1), (1171, 1), (1181, 1), (1187, 1), (1189, 2), (1201, 2), (1213, 1), (1217, 1), (1223, 2), (1229, 1), (1231, 1), (1237, 1), (1247, 1), (1259, 1), (1271, 1), (1273, 1), (1283, 1), (1289, 1), (1301, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1349, 1), (1361, 1), (1373, 2), (1379, 1), (1381, 1), (1387, 1), (1399, 1), (1403, 2), (1427, 1), (1429, 2), (1447, 1), (1457, 2), (1471, 1), (1483, 1), (1487, 1), (1489, 1), (1501, 1), (1511, 1), (1517, 1), (1523, 1), (1531, 1), (1541, 1), (1543, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 1), (1637, 2), (1657, 1), (1663, 1), (1667, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1699, 1), (1711, 1), (1733, 2), (1747, 1), (1753, 1), (1763, 1), (1769, 1), (1777, 1), (1787, 2), (1801, 1), (1817, 1), (1823, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1907, 1), (1913, 1), (1927, 1), (1931, 1), (1949, 1), (1951, 1), (1979, 1), (1999, 1), (2003, 1), (2011, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2099, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 2), (2183, 1), (2197, 1), (2201, 1), (2209, 2), (2231, 1), (2243, 1), (2267, 1), (2269, 1), (2273, 1), (2279, 1), (2287, 1), (2291, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2377, 1), (2381, 1), (2383, 1), (2411, 1), (2413, 1), (2447, 1), (2449, 1), (2503, 1), (2507, 1), (2521, 2), (2549, 1), (2551, 1), (2573, 1), (2593, 1), (2599, 2), (2617, 2), (2621, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2699, 1), (2701, 2), (2729, 1), (2731, 1), (2753, 1), (2773, 1), (2801, 1), (2809, 1), (2839, 1), (2857, 1), (2861, 1), (2869, 1), (2887, 1), (2893, 1), (2909, 1), (2917, 1), (2921, 1), (2969, 1), (2971, 1), (2983, 1), (2993, 1), (3023, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3119, 1), (3121, 1), (3149, 1), (3151, 1), (3173, 1), (3191, 1), (3203, 1), (3217, 1), (3277, 1), (3299, 1), (3301, 1), (3337, 1), (3343, 1), (3347, 1), (3401, 1), (3413, 1), (3427, 1), (3431, 1), (3433, 1), (3473, 1), (3481, 1), (3491, 1), (3511, 1), (3533, 1), (3569, 1), (3571, 1), (3599, 1), (3671, 1), (3673, 1), (3677, 1), (3683, 1), (3697, 1), (3713, 2), (3739, 1), (3779, 1), (3781, 1), (3847, 1), (3851, 1), (3901, 1), (3907, 1), (3931, 1), (3959, 1), (3967, 1), (3977, 1), (3979, 1), (4003, 1), (4007, 1), (4079, 1), (4157, 1), (4159, 1), (4171, 1), (4177, 1), (4189, 1), (4201, 1), (4219, 1), (4243, 1), (4283, 1), (4289, 1), (4331, 1), (4351, 1), (4363, 1), (4387, 1), (4399, 1), (4421, 1), (4447, 1), (4463, 1), (4489, 1), (4549, 1), (4591, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4751, 1), (4759, 1), (4861, 1), (4903, 1), (4909, 1), (4943, 1), (4951, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5099, 1), (5101, 1), (5119, 1), (5141, 1), (5147, 1), (5149, 1), (5197, 1), (5221, 1), (5237, 1), (5251, 1), (5303, 1), (5339, 1), (5363, 1), (5399, 1), (5459, 1), (5461, 1), (5543, 1), (5561, 1), (5569, 1), (5609, 1), (5611, 1), (5617, 1), (5657, 1), (5683, 1), (5711, 1), (5713, 1), (5737, 1), (5801, 1), (5849, 1), (5851, 1), (5891, 1), (5893, 1), (5939, 1), (6007, 1), (6067, 1), (6077, 1), (6119, 1), (6121, 1), (6143, 1), (6161, 1), (6187, 1), (6233, 1), (6251, 1), (6283, 1), (6299, 1), (6301, 1), (6311, 1), (6397, 1), (6427, 1), (6473, 1), (6491, 1), (6497, 1), (6551, 1), (6553, 1), (6557, 1), (6599, 1), (6631, 1), (6653, 1), (6673, 1), (6683, 1), (6731, 1), (6733, 1), (6757, 1), (6863, 1), (6931, 1), (6961, 1), (7013, 1), (7019, 1), (7141, 1), (7151, 1), (7207, 1), (7213, 1), (7279, 1), (7363, 1), (7367, 1), (7459, 1), (7481, 1), (7507, 1), (7559, 1), (7561, 1), (7577, 1), (7597, 1), (7649, 1), (7699, 1), (7723, 1), (7789, 1), (7801, 1), (7853, 1), (7919, 1), (7921, 1), (7933, 1), (7957, 1), (8009, 1), (8033, 1), (8153, 1), (8189, 1), (8191, 1), (8251, 1), (8287, 1), (8311, 1), (8317, 1), (8399, 1), (8401, 1), (8446, 1), (8479, 1), (8509, 1), (8579, 1), (8581, 1), (8663, 1), (8743, 1), (8839, 1), (8863, 1), (8977, 1), (9041, 1), (9101, 1), (9179, 1), (9181, 1), (9193, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9349, 1), (9493, 1), (9521, 1), (9533, 1), (9547, 1), (9572, 1), (9617, 1), (9817, 1), (9827, 1), (9829, 1), (9899, 1), (9901, 1), (10009, 1), (10097, 1), (10099, 1), (10201, 1), (10237, 1), (10267, 1), (10313, 1), (10357, 1), (10471, 1), (10519, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10799, 1), (10811, 1), (10849, 1), (10919, 1), (10921, 1), (10939, 1), (11051, 1), (11087, 1), (11251, 1), (11261, 1), (11549, 1), (11551, 1), (11603, 1), (11699, 1), (11701, 1), (11881, 1), (11899, 1), (11933, 1), (12011, 1), (12013, 1), (12083, 1), (12151, 1), (12239, 1), (12241, 1), (12377, 1), (12431, 1), (12599, 1), (12601, 1), (12763, 1), (12851, 1), (12853, 1), (12871, 1), (13103, 1), (13199, 1), (13201, 1), (13259, 1), (13261, 1), (13463, 1), (13513, 1), (13639, 1), (13649, 1), (13751, 1), (13859, 1), (13861, 1), (14039, 1), (14041, 1), (14123, 1), (14137, 1), (14207, 1), (14279, 1), (14281, 1), (14299, 1), (14453, 1), (14503, 1), (14587, 1), (14849, 1), (14851, 2), (14891, 1), (15121, 1), (15299, 1), (15401, 1), (15443, 1), (15469, 1), (15599, 1), (15601, 1), (15707, 1), (15709, 1), (15913, 1), (16087, 1), (16157, 1), (16207, 1), (16363, 1), (16381, 1), (16409, 1), (16477, 1), (16631, 1), (16633, 1), (16691, 1), (16829, 1), (16831, 1), (17137, 1), (17159, 1), (17161, 1), (17189, 1), (17453, 1), (17503, 1), (17551, 1), (17671, 1), (17681, 1), (17851, 1), (17869, 1), (18017, 1), (18019, 1), (18199, 1), (18233, 1), (18481, 1), (18563, 1), (18647, 1), (18701, 1), (18769, 1), (18899, 1), (18901, 1), (18943, 1), (19067, 1), (19337, 1), (19447, 1), (19801, 1), (19889, 1), (19891, 1), (20021, 1), (20057, 1), (20081, 1), (20197, 1), (20399, 1), (20401, 1), (20591, 1), (20593, 1), (20627, 1), (20789, 1), (20837, 1), (21037, 1), (21271, 1), (21323, 1), (21419, 1), (21421, 1), (21449, 1), (21451, 1)]
private def hits30 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 26, 27, 33, 34, 35, 39, 44, 50, 51, 54, 55, 65, 77, 84, 90, 99, 104, 119, 135, 143, 153, 175, 220, 272, 350, 560, 594, 714, 935]
private theorem primes30 : ∀ e∈factors30, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors30.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower30 : 0 < 183783600 ∧ 50 ≤ oblongCount 183783600 :=
  ⟨by decide, score_lower (by decide) hits30 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper30 : (existing 183783600 (factorDivs factors30)).length ≤ 50 := by decide +kernel

private def factors31 : Table := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs31 : Table := [(2, 3), (3, 6), (4, 2), (5, 10), (7, 5), (8, 2), (9, 3), (11, 3), (12, 1), (13, 3), (16, 1), (17, 1), (19, 1), (23, 20), (25, 4), (27, 1), (28, 1), (29, 14), (31, 14), (35, 1), (37, 11), (41, 14), (43, 12), (47, 12), (49, 2), (53, 10), (58, 1), (59, 8), (61, 8), (67, 8), (69, 1), (71, 9), (73, 6), (74, 1), (77, 1), (79, 8), (81, 1), (83, 6), (89, 7), (93, 1), (97, 6), (101, 8), (103, 6), (107, 5), (109, 5), (113, 7), (121, 1), (125, 1), (127, 6), (131, 4), (134, 1), (137, 6), (139, 6), (141, 1), (149, 3), (151, 5), (153, 1), (157, 6), (159, 1), (163, 3), (167, 6), (173, 5), (179, 5), (181, 2), (185, 2), (191, 3), (193, 2), (197, 1), (199, 4), (201, 1), (203, 1), (211, 3), (215, 1), (217, 1), (223, 3), (227, 3), (229, 4), (233, 2), (239, 3), (241, 2), (251, 2), (256, 1), (257, 2), (261, 1), (263, 2), (265, 1), (269, 1), (271, 2), (277, 2), (281, 3), (283, 2), (291, 1), (293, 2), (307, 3), (311, 2), (313, 3), (317, 4), (329, 1), (331, 3), (335, 1), (337, 1), (347, 2), (349, 2), (353, 1), (359, 2), (373, 1), (379, 2), (383, 1), (389, 2), (393, 1), (395, 1), (397, 4), (409, 4), (419, 2), (421, 3), (424, 1), (431, 2), (433, 1), (439, 3), (443, 3), (449, 2), (457, 1), (461, 2), (463, 4), (467, 2), (479, 1), (491, 3), (499, 2), (503, 2), (509, 2), (515, 1), (521, 2), (523, 2), (526, 1), (529, 2), (533, 1), (547, 3), (549, 1), (557, 1), (559, 1), (563, 1), (569, 1), (571, 4), (577, 1), (591, 1), (593, 1), (599, 1), (601, 1), (607, 1), (613, 2), (617, 2), (619, 1), (631, 1), (641, 1), (643, 2), (647, 1), (649, 1), (655, 1), (659, 3), (661, 1), (667, 1), (673, 2), (683, 2), (701, 1), (709, 2), (713, 1), (719, 1), (725, 1), (727, 2), (739, 1), (751, 1), (757, 1), (761, 1), (769, 1), (773, 2), (775, 1), (797, 1), (809, 1), (815, 1), (823, 2), (829, 2), (831, 1), (839, 1), (841, 2), (851, 1), (853, 2), (857, 2), (859, 1), (863, 1), (881, 2), (883, 1), (887, 1), (895, 1), (899, 1), (911, 3), (929, 1), (933, 1), (937, 1), (941, 2), (943, 1), (947, 1), (953, 2), (967, 1), (977, 2), (989, 2), (991, 1), (997, 2), (1009, 1), (1013, 1), (1019, 2), (1021, 1), (1031, 1), (1039, 1), (1061, 1), (1063, 1), (1073, 1), (1087, 2), (1091, 2), (1093, 1), (1097, 1), (1109, 1), (1123, 1), (1153, 1), (1163, 1), (1171, 1), (1181, 1), (1189, 1), (1201, 1), (1213, 1), (1219, 1), (1223, 1), (1231, 1), (1247, 1), (1259, 1), (1271, 1), (1277, 1), (1283, 1), (1289, 1), (1291, 1), (1297, 1), (1319, 1), (1321, 1), (1327, 1), (1333, 1), (1337, 1), (1361, 1), (1367, 1), (1369, 1), (1373, 1), (1403, 1), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1447, 1), (1451, 1), (1453, 1), (1457, 1), (1459, 1), (1471, 1), (1481, 1), (1483, 1), (1489, 1), (1493, 1), (1531, 1), (1537, 1), (1541, 1), (1549, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1609, 1), (1621, 2), (1633, 1), (1637, 1), (1657, 1), (1667, 1), (1679, 1), (1681, 1), (1709, 1), (1711, 1), (1719, 1), (1723, 1), (1733, 1), (1741, 1), (1769, 1), (1777, 1), (1789, 1), (1795, 1), (1811, 1), (1817, 1), (1823, 1), (1829, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1895, 1), (1907, 1), (1915, 1), (1927, 1), (1945, 1), (1951, 1), (1979, 1), (2003, 1), (2021, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2062, 1), (2063, 1), (2075, 1), (2087, 1), (2089, 1), (2099, 1), (2117, 1), (2129, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2153, 1), (2161, 2), (2183, 1), (2197, 1), (2209, 1), (2213, 1), (2243, 1), (2269, 1), (2273, 1), (2279, 2), (2281, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 2), (2351, 1), (2362, 1), (2369, 1), (2371, 1), (2381, 1), (2393, 1), (2411, 1), (2423, 1), (2441, 1), (2447, 1), (2449, 1), (2503, 1), (2507, 1), (2521, 1), (2573, 1), (2593, 2), (2617, 1), (2621, 1), (2659, 1), (2677, 1), (2687, 1), (2693, 1), (2701, 2), (2707, 1), (2713, 1), (2729, 1), (2731, 1), (2773, 1), (2798, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2927, 1), (2963, 1), (2969, 1), (2993, 2), (3001, 1), (3019, 1), (3061, 1), (3079, 1), (3087, 1), (3109, 1), (3119, 1), (3121, 1), (3149, 1), (3161, 1), (3191, 1), (3193, 1), (3203, 1), (3217, 1), (3229, 1), (3251, 1), (3277, 1), (3293, 1), (3307, 1), (3331, 1), (3337, 1), (3343, 1), (3359, 1), (3391, 1), (3427, 1), (3431, 1), (3433, 1), (3457, 1), (3473, 1), (3481, 1), (3491, 1), (3499, 1), (3511, 1), (3533, 1), (3547, 1), (3557, 1), (3566, 1), (3569, 1), (3571, 1), (3583, 1), (3599, 1), (3623, 1), (3677, 1), (3683, 1), (3697, 1), (3713, 1), (3739, 1), (3761, 1), (3763, 1), (3779, 1), (3847, 1), (3877, 1), (3901, 1), (3907, 1), (3919, 1), (3953, 1), (3959, 1), (3977, 1), (3979, 1), (3989, 1), (4003, 1), (4079, 1), (4111, 1), (4153, 1), (4181, 1), (4189, 1), (4219, 1), (4283, 1), (4289, 1), (4307, 1), (4319, 1), (4363, 1), (4373, 1), (4399, 1), (4409, 1), (4421, 1), (4441, 1), (4447, 1), (4449, 1), (4489, 1), (4523, 1), (4559, 1), (4561, 1), (4619, 2), (4621, 1), (4651, 1), (4679, 1), (4681, 1), (4703, 1), (4727, 1), (4759, 1), (4787, 1), (4789, 1), (4799, 1), (4805, 1), (4861, 1), (4877, 1), (4903, 1), (4909, 1), (4933, 1), (4973, 1), (4987, 1), (5009, 1), (5017, 1), (5039, 2), (5041, 1), (5063, 1), (5081, 1), (5087, 1), (5105, 1), (5147, 1), (5167, 1), (5237, 1), (5249, 1), (5267, 1), (5283, 1), (5303, 1), (5329, 1), (5419, 1), (5459, 1), (5461, 1), (5527, 1), (5537, 1), (5543, 1), (5557, 1), (5569, 1), (5573, 1), (5609, 1), (5611, 1), (5633, 1), (5653, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5813, 1), (5851, 1), (5891, 1), (5893, 1), (5927, 1), (5963, 1), (6007, 1), (6029, 1), (6077, 1), (6091, 1), (6113, 1), (6119, 1), (6121, 1), (6161, 1), (6187, 1), (6269, 1), (6271, 1), (6283, 1), (6299, 1), (6359, 1), (6413, 1), (6521, 1), (6551, 1), (6553, 1), (6583, 1), (6673, 1), (6731, 1), (6733, 1), (6793, 1), (6841, 1), (6863, 1), (6871, 1), (6917, 1), (6931, 1), (6961, 1), (7141, 1), (7207, 1), (7235, 1), (7279, 1), (7309, 1), (7363, 1), (7409, 1), (7411, 1), (7481, 1), (7507, 1), (7523, 1), (7537, 1), (7563, 1), (7577, 1), (7751, 1), (7753, 1), (7763, 1), (7781, 1), (7789, 1), (7853, 1), (7873, 1), (7919, 1), (7921, 1), (7957, 1), (7979, 1), (7981, 1), (8009, 1), (8191, 1), (8251, 1), (8299, 1), (8399, 1), (8453, 1), (8479, 2), (8509, 1), (8527, 1), (8579, 1), (8581, 1), (8777, 1), (8779, 1), (8839, 1), (8843, 1), (8893, 1), (8977, 1), (9043, 1), (9221, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9431, 1), (9509, 1), (9521, 1), (9572, 1), (9577, 1), (9617, 1), (9689, 1), (9781, 1), (9817, 1), (9839, 1), (9881, 1), (10009, 1), (10033, 1), (10189, 1), (10313, 1), (10327, 1), (10357, 1), (10363, 1), (10471, 1), (10571, 1), (10607, 1), (10609, 1), (10639, 1), (10709, 1), (10711, 1), (10853, 1), (10867, 1), (10919, 1), (10921, 1), (10939, 1), (10973, 1), (11087, 1), (11197, 1), (11251, 1), (11261, 1), (11317, 1), (11479, 1), (11527, 1), (11603, 1), (11629, 1), (11857, 1), (11887, 1), (11969, 1), (11971, 1), (12011, 1), (12013, 1), (12059, 1), (12083, 1), (12227, 1), (12239, 1), (12241, 1), (12247, 1), (12317, 1), (12377, 1), (12401, 1), (12449, 1), (12539, 1), (12541, 1), (12679, 1), (12703, 1), (12763, 1), (12791, 1), (12871, 1), (12919, 1), (12967, 1), (13103, 1), (13259, 1), (13261, 1), (13463, 1), (13567, 1), (13679, 1), (13681, 1), (13751, 1), (13831, 1), (13859, 1), (13861, 1), (13973, 1), (13997, 1), (14045, 1), (14213, 1), (14279, 1), (14281, 1), (14491, 1), (14587, 1), (14629, 1), (14821, 1), (14851, 1), (15047, 1), (15049, 1), (15073, 1), (15227, 1), (15269, 1), (15369, 1), (15469, 1), (15503, 1), (15707, 1), (15709, 1), (15791, 1), (15913, 1), (15959, 1), (15989, 1), (16279, 1), (16301, 1), (16381, 1), (16439, 1), (16459, 1), (16721, 1), (16829, 1), (16831, 1), (16957, 1)]
private def hits31 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 33, 34, 35, 38, 39, 44, 51, 55, 56, 65, 76, 77, 84, 90, 104, 119, 132, 143, 152, 153, 170, 208, 209, 220, 272, 285, 455, 494, 560, 714, 935]
private theorem primes31 : ∀ e∈factors31, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors31.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower31 : 0 < 232792560 ∧ 52 ≤ oblongCount 232792560 :=
  ⟨by decide, score_lower (by decide) hits31 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper31 : (existing 232792560 (factorDivs factors31)).length ≤ 52 := by decide +kernel

private def factors32 : Table := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs32 : Table := [(2, 2), (3, 2), (4, 1), (5, 4), (7, 9), (8, 1), (9, 2), (11, 3), (13, 3), (17, 3), (19, 21), (23, 17), (25, 1), (27, 1), (29, 14), (31, 16), (37, 13), (41, 10), (43, 12), (46, 1), (47, 8), (49, 1), (53, 13), (57, 1), (59, 9), (61, 9), (67, 9), (71, 7), (73, 7), (74, 1), (76, 1), (79, 7), (83, 6), (89, 9), (95, 1), (97, 7), (101, 7), (103, 8), (107, 8), (109, 7), (113, 6), (127, 6), (128, 1), (131, 8), (137, 5), (139, 5), (141, 1), (145, 1), (149, 5), (151, 6), (157, 5), (163, 4), (167, 5), (173, 4), (179, 4), (181, 3), (185, 1), (191, 3), (193, 3), (197, 2), (199, 3), (211, 3), (223, 3), (227, 3), (229, 3), (232, 1), (233, 4), (236, 1), (239, 3), (241, 2), (251, 1), (257, 4), (263, 3), (269, 2), (271, 2), (277, 3), (281, 3), (283, 2), (287, 1), (289, 1), (293, 4), (303, 1), (307, 4), (311, 2), (313, 1), (317, 2), (319, 1), (331, 3), (337, 3), (343, 1), (347, 2), (349, 3), (353, 3), (359, 2), (361, 2), (367, 3), (373, 3), (379, 3), (383, 2), (389, 2), (397, 3), (401, 2), (409, 3), (419, 2), (421, 3), (431, 1), (433, 3), (437, 2), (439, 2), (443, 1), (449, 2), (457, 2), (461, 1), (463, 2), (467, 3), (479, 1), (487, 1), (491, 3), (499, 1), (502, 1), (503, 1), (509, 2), (521, 2), (523, 1), (529, 2), (533, 1), (541, 2), (547, 2), (551, 1), (557, 1), (563, 1), (569, 1), (571, 2), (573, 1), (577, 3), (587, 1), (589, 2), (593, 2), (599, 1), (601, 2), (607, 1), (613, 2), (617, 2), (619, 2), (631, 2), (641, 1), (643, 2), (649, 1), (659, 2), (661, 2), (667, 1), (673, 3), (677, 1), (679, 1), (683, 1), (701, 3), (703, 1), (707, 1), (709, 2), (713, 1), (719, 2), (721, 1), (727, 2), (733, 1), (739, 1), (743, 2), (751, 1), (757, 2), (769, 1), (773, 1), (779, 3), (787, 1), (809, 1), (817, 2), (821, 1), (829, 1), (839, 1), (841, 2), (851, 2), (853, 2), (857, 2), (859, 2), (863, 2), (877, 1), (881, 1), (883, 1), (887, 1), (893, 1), (899, 1), (907, 1), (911, 1), (919, 1), (937, 1), (943, 1), (947, 1), (953, 2), (961, 1), (967, 1), (971, 2), (983, 1), (989, 1), (991, 1), (997, 1), (1007, 2), (1009, 1), (1013, 1), (1019, 1), (1021, 3), (1029, 1), (1031, 1), (1039, 3), (1049, 2), (1051, 1), (1061, 1), (1073, 1), (1081, 1), (1087, 1), (1091, 2), (1093, 2), (1097, 1), (1103, 2), (1109, 1), (1121, 2), (1123, 2), (1127, 1), (1147, 1), (1163, 1), (1171, 1), (1181, 1), (1187, 1), (1189, 2), (1201, 2), (1213, 1), (1217, 1), (1223, 2), (1229, 1), (1231, 1), (1237, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1273, 1), (1283, 1), (1289, 1), (1301, 1), (1319, 1), (1321, 1), (1327, 1), (1337, 1), (1349, 1), (1361, 1), (1369, 1), (1373, 2), (1379, 1), (1381, 2), (1387, 1), (1399, 1), (1403, 2), (1427, 1), (1429, 2), (1439, 1), (1447, 1), (1457, 2), (1471, 1), (1483, 1), (1487, 1), (1489, 1), (1501, 1), (1511, 2), (1517, 1), (1523, 1), (1531, 1), (1541, 1), (1543, 1), (1553, 1), (1559, 1), (1571, 1), (1583, 1), (1591, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 1), (1633, 1), (1637, 2), (1657, 1), (1663, 1), (1667, 1), (1669, 1), (1679, 1), (1681, 1), (1697, 1), (1699, 1), (1711, 1), (1733, 2), (1747, 2), (1753, 1), (1759, 1), (1763, 1), (1769, 1), (1777, 1), (1787, 2), (1801, 1), (1817, 1), (1823, 1), (1847, 1), (1849, 1), (1867, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1901, 1), (1907, 1), (1913, 1), (1927, 1), (1931, 1), (1943, 1), (1949, 1), (1951, 1), (1961, 1), (1979, 1), (1999, 1), (2003, 1), (2011, 1), (2017, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2081, 1), (2099, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2161, 2), (2183, 1), (2197, 1), (2201, 1), (2209, 2), (2231, 1), (2243, 1), (2263, 1), (2267, 1), (2269, 1), (2273, 1), (2279, 1), (2287, 1), (2291, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 1), (2357, 1), (2377, 1), (2381, 1), (2383, 1), (2399, 1), (2411, 1), (2413, 1), (2441, 1), (2447, 1), (2449, 1), (2503, 1), (2507, 1), (2521, 2), (2549, 1), (2551, 1), (2573, 1), (2593, 1), (2599, 2), (2611, 1), (2617, 2), (2621, 1), (2623, 1), (2641, 1), (2677, 1), (2693, 1), (2699, 1), (2701, 2), (2719, 1), (2729, 1), (2731, 1), (2749, 1), (2753, 1), (2773, 1), (2801, 1), (2809, 1), (2839, 1), (2843, 1), (2857, 1), (2861, 1), (2869, 1), (2887, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2921, 1), (2969, 1), (2971, 1), (2983, 1), (2993, 1), (3023, 1), (3031, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3119, 1), (3121, 1), (3149, 1), (3151, 1), (3167, 1), (3169, 1), (3173, 1), (3191, 1), (3203, 1), (3217, 1), (3277, 1), (3299, 1), (3301, 1), (3337, 1), (3343, 1), (3347, 1), (3359, 1), (3361, 1), (3401, 1), (3413, 1), (3427, 1), (3431, 1), (3433, 1), (3467, 1), (3473, 1), (3481, 1), (3491, 1), (3511, 1), (3533, 1), (3559, 1), (3569, 1), (3571, 1), (3599, 1), (3671, 1), (3673, 1), (3677, 1), (3683, 1), (3697, 1), (3709, 1), (3713, 2), (3739, 1), (3743, 1), (3779, 1), (3781, 1), (3847, 1), (3851, 1), (3877, 1), (3901, 1), (3907, 1), (3929, 1), (3931, 1), (3959, 1), (3967, 1), (3971, 1), (3977, 1), (3979, 1), (4003, 1), (4007, 1), (4079, 1), (4133, 1), (4157, 1), (4159, 1), (4167, 1), (4171, 1), (4177, 1), (4189, 1), (4201, 1), (4219, 1), (4223, 1), (4237, 1), (4243, 2), (4283, 1), (4289, 1), (4321, 1), (4331, 1), (4351, 1), (4363, 1), (4387, 1), (4399, 1), (4421, 1), (4447, 1), (4457, 1), (4463, 1), (4489, 1), (4549, 1), (4577, 1), (4591, 1), (4619, 1), (4621, 1), (4679, 1), (4681, 1), (4727, 1), (4751, 1), (4759, 1), (4786, 1), (4853, 1), (4861, 1), (4897, 1), (4903, 1), (4909, 1), (4943, 1), (4951, 1), (4973, 1), (4987, 1), (5039, 1), (5041, 1), (5063, 1), (5099, 1), (5101, 1), (5119, 1), (5141, 1), (5147, 1), (5149, 1), (5197, 1), (5221, 1), (5237, 1), (5251, 1), (5279, 1), (5281, 1), (5303, 1), (5339, 1), (5363, 1), (5399, 1), (5459, 1), (5461, 1), (5543, 1), (5561, 1), (5569, 1), (5609, 1), (5611, 1), (5617, 1), (5657, 1), (5683, 1), (5711, 1), (5713, 1), (5737, 1), (5801, 1), (5849, 1), (5851, 1), (5891, 1), (5893, 1), (5939, 1), (5983, 1), (6007, 1), (6047, 1), (6049, 1), (6067, 1), (6077, 1), (6119, 1), (6121, 1), (6143, 1), (6161, 1), (6187, 1), (6233, 1), (6241, 1), (6251, 1), (6283, 1), (6299, 1), (6301, 1), (6311, 1), (6397, 1), (6427, 1), (6473, 1), (6491, 1), (6497, 1), (6551, 1), (6553, 1), (6557, 1), (6599, 1), (6631, 1), (6653, 1), (6673, 1), (6683, 1), (6731, 1), (6733, 1), (6757, 1), (6863, 1), (6931, 1), (6961, 1), (7013, 1), (7019, 1), (7141, 1), (7151, 1), (7199, 1), (7201, 1), (7207, 1), (7213, 1), (7279, 1), (7363, 1), (7367, 1), (7391, 1), (7393, 1), (7459, 1), (7481, 1), (7507, 1), (7559, 1), (7561, 1), (7577, 1), (7597, 1), (7627, 1), (7649, 1), (7699, 1), (7723, 1), (7757, 1), (7789, 1), (7801, 1), (7853, 1), (7919, 1), (7921, 1), (7933, 1), (7957, 1), (8009, 1), (8023, 1), (8033, 1), (8089, 1), (8153, 1), (8159, 1), (8161, 1), (8189, 1), (8191, 1), (8237, 1), (8251, 1), (8287, 1), (8311, 1), (8317, 1), (8399, 1), (8401, 1), (8419, 1), (8479, 1), (8509, 2), (8579, 1), (8581, 1), (8663, 1), (8737, 1), (8743, 1), (8839, 1), (8863, 1), (8977, 1), (9041, 1), (9101, 1), (9179, 1), (9181, 1), (9193, 1), (9239, 1), (9241, 1), (9281, 1), (9283, 1), (9335, 1), (9349, 1), (9493, 1), (9521, 1), (9533, 1), (9547, 1), (9617, 1), (9817, 1), (9827, 1), (9829, 1), (9899, 1), (9901, 2), (9973, 1), (10009, 1), (10079, 1), (10097, 1), (10099, 1), (10201, 1), (10237, 1), (10267, 1), (10313, 1), (10357, 1), (10399, 1), (10471, 1), (10519, 1), (10607, 1), (10609, 1), (10709, 1), (10711, 1), (10771, 1), (10799, 1), (10811, 1)]
private def hits32 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 26, 27, 32, 33, 34, 35, 39, 44, 50, 51, 54, 55, 65, 77, 84, 90, 99, 104, 119, 135, 143, 153, 175, 220, 224, 272, 350, 351, 560, 594, 714, 935, 2079]
private theorem primes32 : ∀ e∈factors32, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors32.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower32 : 0 < 367567200 ∧ 54 ≤ oblongCount 367567200 :=
  ⟨by decide, score_lower (by decide) hits32 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper32 : (existing 367567200 (factorDivs factors32)).length ≤ 54 := by decide +kernel

private def factors33 : Table := [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs33 : Table := [(2, 2), (3, 8), (4, 2), (5, 11), (6, 1), (7, 5), (8, 1), (9, 3), (11, 3), (13, 3), (14, 1), (17, 2), (19, 1), (23, 21), (25, 4), (27, 1), (29, 17), (31, 17), (35, 1), (37, 13), (41, 15), (43, 13), (47, 12), (49, 2), (53, 12), (59, 9), (61, 9), (67, 9), (69, 1), (71, 9), (73, 6), (77, 1), (79, 8), (81, 1), (83, 7), (89, 8), (93, 1), (97, 7), (101, 8), (103, 6), (107, 6), (109, 6), (113, 7), (121, 1), (125, 1), (127, 6), (128, 1), (131, 5), (137, 6), (139, 7), (141, 1), (149, 3), (151, 6), (153, 1), (157, 6), (159, 1), (163, 3), (167, 6), (173, 5), (179, 5), (181, 3), (185, 2), (191, 3), (193, 2), (197, 2), (199, 4), (201, 1), (203, 1), (209, 1), (211, 4), (212, 1), (215, 1), (217, 1), (223, 4), (227, 3), (229, 4), (233, 3), (239, 3), (241, 2), (251, 2), (257, 2), (261, 1), (263, 3), (265, 1), (269, 2), (271, 2), (277, 2), (281, 4), (283, 2), (291, 1), (293, 3), (305, 1), (307, 3), (311, 2), (313, 3), (317, 4), (329, 1), (331, 3), (335, 1), (337, 1), (347, 2), (349, 2), (353, 2), (359, 2), (365, 1), (367, 1), (373, 2), (379, 2), (383, 1), (389, 3), (393, 1), (395, 1), (397, 4), (409, 4), (419, 2), (421, 4), (423, 1), (431, 2), (433, 1), (439, 3), (443, 3), (449, 2), (457, 1), (461, 2), (463, 4), (467, 2), (479, 2), (491, 3), (499, 2), (503, 2), (509, 2), (515, 1), (521, 2), (523, 2), (529, 2), (533, 1), (547, 3), (549, 1), (557, 1), (559, 1), (563, 1), (569, 1), (571, 4), (577, 2), (587, 1), (591, 1), (593, 2), (599, 1), (601, 1), (607, 2), (613, 2), (617, 2), (619, 1), (631, 1), (641, 1), (643, 3), (647, 1), (649, 1), (655, 1), (659, 3), (661, 1), (667, 1), (673, 3), (683, 2), (701, 1), (709, 2), (713, 1), (719, 1), (725, 1), (727, 2), (739, 1), (743, 1), (751, 2), (757, 1), (761, 1), (769, 1), (773, 2), (775, 1), (797, 1), (809, 1), (815, 1), (821, 1), (823, 2), (829, 3), (831, 1), (839, 1), (841, 2), (851, 2), (853, 2), (857, 2), (859, 1), (863, 1), (881, 2), (883, 1), (887, 1), (895, 1), (899, 1), (907, 1), (911, 3), (929, 1), (933, 1), (937, 1), (941, 2), (943, 1), (947, 1), (953, 2), (967, 1), (971, 1), (977, 2), (989, 2), (991, 1), (997, 2), (1009, 1), (1013, 2), (1019, 2), (1021, 1), (1031, 2), (1039, 1), (1061, 1), (1063, 1), (1073, 1), (1087, 2), (1091, 2), (1093, 1), (1097, 1), (1109, 1), (1123, 1), (1129, 1), (1153, 1), (1163, 1), (1171, 1), (1181, 2), (1189, 1), (1201, 1), (1213, 1), (1219, 1), (1223, 1), (1231, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1277, 1), (1283, 1), (1289, 1), (1291, 1), (1297, 1), (1303, 1), (1319, 1), (1321, 1), (1327, 1), (1333, 1), (1337, 1), (1361, 1), (1367, 1), (1369, 2), (1373, 1), (1381, 1), (1399, 1), (1403, 1), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1439, 1), (1447, 1), (1451, 1), (1453, 1), (1457, 1), (1459, 1), (1471, 1), (1481, 1), (1483, 1), (1489, 1), (1493, 1), (1531, 1), (1537, 1), (1541, 1), (1549, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1609, 1), (1621, 2), (1633, 2), (1637, 2), (1657, 1), (1667, 1), (1679, 1), (1681, 1), (1709, 1), (1711, 1), (1719, 1), (1723, 1), (1733, 1), (1741, 1), (1747, 1), (1759, 1), (1769, 1), (1777, 1), (1783, 1), (1789, 1), (1795, 1), (1811, 1), (1817, 1), (1823, 2), (1829, 1), (1847, 1), (1849, 1), (1861, 1), (1871, 2), (1873, 1), (1877, 1), (1895, 1), (1907, 1), (1915, 1), (1927, 1), (1945, 1), (1951, 1), (1961, 1), (1979, 1), (2003, 1), (2017, 1), (2021, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2063, 1), (2075, 1), (2081, 1), (2087, 1), (2089, 1), (2099, 1), (2117, 1), (2129, 1), (2131, 1), (2137, 1), (2141, 1), (2143, 1), (2153, 1), (2161, 2), (2183, 1), (2197, 1), (2209, 1), (2213, 1), (2243, 1), (2263, 1), (2269, 1), (2273, 1), (2279, 2), (2281, 1), (2285, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 2), (2351, 1), (2357, 1), (2369, 1), (2371, 1), (2381, 1), (2393, 1), (2411, 1), (2423, 1), (2441, 1), (2447, 1), (2449, 1), (2461, 1), (2503, 1), (2507, 1), (2521, 1), (2573, 1), (2593, 2), (2617, 1), (2621, 1), (2659, 1), (2677, 1), (2687, 1), (2693, 1), (2701, 2), (2707, 1), (2713, 1), (2719, 1), (2729, 1), (2731, 1), (2773, 1), (2819, 1), (2843, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2911, 2), (2917, 1), (2927, 1), (2963, 1), (2969, 1), (2993, 2), (3001, 1), (3019, 1), (3031, 1), (3041, 1), (3061, 1), (3079, 1), (3087, 1), (3109, 1), (3119, 1), (3121, 2), (3149, 1), (3161, 1), (3167, 1), (3169, 1), (3191, 1), (3193, 1), (3203, 1), (3217, 1), (3229, 1), (3251, 1), (3277, 1), (3293, 1), (3307, 1), (3331, 1), (3337, 1), (3343, 1), (3359, 2), (3361, 1), (3391, 1), (3427, 1), (3431, 1), (3433, 1), (3457, 1), (3473, 1), (3481, 1), (3491, 1), (3499, 1), (3511, 1), (3533, 1), (3547, 1), (3557, 1), (3559, 1), (3569, 1), (3571, 1), (3583, 1), (3599, 1), (3623, 1), (3677, 1), (3683, 1), (3697, 1), (3713, 1), (3739, 1), (3761, 1), (3763, 1), (3779, 1), (3847, 1), (3877, 1), (3901, 1), (3907, 1), (3919, 1), (3929, 1), (3953, 1), (3959, 1), (3977, 1), (3979, 1), (3989, 1), (4003, 1), (4013, 1), (4079, 1), (4111, 1), (4133, 1), (4153, 1), (4181, 1), (4189, 1), (4219, 1), (4243, 1), (4283, 1), (4289, 1), (4307, 1), (4319, 1), (4363, 1), (4373, 1), (4391, 1), (4399, 1), (4409, 1), (4421, 1), (4435, 1), (4441, 1), (4447, 1), (4449, 1), (4489, 1), (4523, 1), (4559, 1), (4561, 1), (4577, 1), (4619, 2), (4621, 1), (4651, 1), (4679, 1), (4681, 1), (4703, 1), (4727, 1), (4759, 1), (4786, 1), (4787, 1), (4789, 1), (4799, 1), (4805, 1), (4853, 1), (4861, 1), (4877, 1), (4897, 1), (4903, 1), (4909, 1), (4933, 1), (4957, 1), (4973, 1), (4987, 1), (5009, 1), (5017, 1), (5039, 2), (5041, 1), (5063, 1), (5081, 1), (5087, 1), (5105, 1), (5147, 1), (5167, 1), (5237, 1), (5249, 1), (5267, 1), (5279, 1), (5281, 1), (5283, 1), (5303, 1), (5329, 1), (5419, 1), (5459, 1), (5461, 1), (5471, 1), (5527, 1), (5537, 1), (5543, 1), (5557, 1), (5569, 1), (5573, 1), (5609, 1), (5611, 1), (5633, 1), (5653, 1), (5683, 1), (5711, 1), (5713, 1), (5801, 1), (5813, 1), (5851, 1), (5891, 1), (5893, 1), (5927, 1), (5963, 1), (5983, 1), (6007, 1), (6029, 1), (6077, 1), (6091, 1), (6113, 1), (6119, 1), (6121, 1), (6161, 1), (6187, 1), (6241, 1), (6269, 1), (6271, 1), (6283, 1), (6299, 1), (6359, 1), (6413, 1), (6467, 1), (6521, 1), (6551, 1), (6553, 1), (6583, 1), (6673, 1), (6689, 1), (6731, 1), (6733, 1), (6793, 1), (6841, 1), (6863, 1), (6871, 1), (6917, 1), (6931, 1), (6961, 1), (7093, 1), (7141, 1), (7207, 1), (7235, 1), (7279, 1), (7309, 1), (7363, 1), (7393, 1), (7409, 1), (7411, 1), (7481, 1), (7507, 1), (7523, 1), (7537, 1), (7563, 1), (7577, 1), (7627, 1), (7661, 1), (7717, 1), (7751, 1), (7753, 1), (7763, 1), (7781, 1), (7789, 1), (7853, 1), (7873, 1), (7919, 1), (7921, 1), (7957, 1), (7979, 1), (7981, 1), (8009, 1), (8039, 1), (8159, 1), (8161, 1), (8191, 1), (8237, 1), (8251, 1), (8299, 1), (8383, 1), (8399, 1), (8453, 1), (8479, 2), (8509, 1), (8527, 1)]
private def hits33 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 38, 39, 44, 51, 55, 56, 65, 76, 77, 84, 90, 95, 104, 119, 132, 143, 152, 153, 170, 208, 209, 220, 272, 285, 455, 494, 560, 714, 935, 5984]
private theorem primes33 : ∀ e∈factors33, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors33.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower33 : 0 < 465585120 ∧ 55 ≤ oblongCount 465585120 :=
  ⟨by decide, score_lower (by decide) hits33 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper33 : (existing 465585120 (factorDivs factors33)).length ≤ 55 := by decide +kernel

private def factors34 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs34 : Table := [(2, 5), (3, 3), (4, 3), (5, 11), (7, 6), (8, 2), (9, 1), (11, 3), (13, 4), (16, 1), (17, 1), (19, 1), (23, 22), (25, 5), (27, 1), (28, 1), (29, 15), (31, 18), (32, 1), (35, 1), (37, 13), (41, 16), (43, 14), (47, 14), (49, 2), (51, 1), (53, 13), (55, 1), (58, 1), (59, 10), (61, 8), (67, 10), (71, 9), (73, 7), (74, 1), (77, 1), (79, 9), (83, 8), (87, 1), (89, 8), (97, 7), (101, 8), (103, 6), (107, 6), (109, 7), (113, 8), (121, 1), (125, 1), (127, 8), (131, 7), (134, 1), (137, 6), (139, 6), (149, 4), (151, 6), (157, 7), (163, 3), (167, 7), (173, 5), (179, 5), (181, 2), (183, 1), (185, 2), (191, 3), (193, 3), (197, 2), (199, 5), (203, 1), (205, 1), (211, 3), (215, 1), (217, 1), (223, 3), (227, 3), (229, 5), (233, 2), (239, 3), (241, 2), (251, 2), (256, 1), (257, 3), (263, 2), (265, 1), (269, 2), (271, 3), (277, 3), (281, 4), (283, 2), (289, 1), (293, 3), (307, 4), (311, 3), (313, 3), (317, 4), (319, 1), (329, 1), (331, 3), (335, 1), (337, 1), (347, 2), (349, 2), (353, 2), (359, 3), (367, 1), (373, 3), (379, 3), (383, 1), (389, 2), (395, 1), (397, 4), (401, 1), (409, 4), (419, 2), (421, 3), (424, 1), (431, 3), (433, 2), (439, 4), (443, 3), (449, 3), (457, 2), (461, 2), (463, 4), (467, 2), (479, 1), (485, 1), (491, 3), (499, 2), (503, 2), (505, 1), (509, 2), (515, 1), (521, 2), (523, 2), (526, 1), (529, 2), (533, 1), (541, 1), (547, 3), (557, 1), (559, 1), (563, 1), (569, 2), (571, 5), (573, 1), (577, 2), (587, 1), (593, 2), (599, 1), (601, 1), (607, 1), (613, 2), (617, 2), (619, 1), (623, 1), (631, 2), (641, 2), (643, 2), (647, 1), (649, 1), (653, 1), (655, 1), (659, 3), (661, 1), (667, 2), (673, 2), (679, 1), (683, 2), (701, 2), (709, 2), (713, 1), (719, 1), (725, 1), (727, 2), (733, 1), (739, 2), (743, 1), (751, 1), (757, 2), (761, 1), (769, 1), (773, 2), (775, 1), (797, 1), (809, 1), (815, 1), (821, 1), (823, 2), (829, 2), (839, 1), (841, 2), (851, 1), (853, 2), (857, 2), (859, 1), (863, 1), (877, 1), (881, 2), (883, 1), (887, 1), (895, 1), (899, 1), (911, 3), (919, 1), (929, 1), (937, 1), (941, 2), (943, 1), (947, 1), (953, 2), (967, 1), (971, 1), (977, 2), (983, 1), (989, 2), (991, 2), (997, 2), (1004, 1), (1009, 1), (1013, 1), (1019, 2), (1021, 1), (1029, 1), (1031, 1), (1039, 2), (1049, 1), (1061, 2), (1063, 2), (1073, 1), (1081, 1), (1087, 2), (1091, 2), (1093, 1), (1097, 1), (1103, 1), (1109, 1), (1123, 2), (1147, 1), (1153, 1), (1163, 2), (1171, 1), (1181, 1), (1187, 1), (1189, 2), (1201, 1), (1207, 1), (1213, 1), (1219, 1), (1223, 2), (1229, 1), (1231, 1), (1247, 1), (1259, 1), (1271, 1), (1277, 1), (1283, 2), (1285, 1), (1289, 1), (1291, 1), (1297, 1), (1319, 1), (1321, 1), (1327, 1), (1333, 1), (1337, 1), (1361, 1), (1367, 1), (1369, 1), (1373, 2), (1379, 1), (1403, 2), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1447, 1), (1451, 1), (1453, 1), (1457, 1), (1459, 1), (1471, 1), (1481, 1), (1483, 2), (1489, 1), (1493, 1), (1511, 1), (1531, 1), (1537, 1), (1541, 1), (1549, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 2), (1633, 1), (1637, 1), (1657, 1), (1663, 1), (1667, 2), (1669, 1), (1679, 1), (1681, 1), (1691, 1), (1697, 1), (1709, 1), (1711, 1), (1723, 1), (1733, 1), (1741, 1), (1761, 1), (1765, 1), (1769, 1), (1777, 1), (1787, 1), (1789, 1), (1795, 1), (1811, 1), (1817, 2), (1823, 1), (1829, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1895, 1), (1907, 1), (1915, 1), (1927, 1), (1931, 1), (1945, 1), (1951, 1), (1975, 1), (1979, 1), (2003, 1), (2021, 1), (2039, 1), (2047, 1), (2053, 2), (2059, 1), (2062, 1), (2063, 1), (2069, 1), (2075, 1), (2084, 1), (2087, 1), (2089, 1), (2099, 1), (2117, 1), (2129, 1), (2131, 2), (2137, 1), (2141, 1), (2143, 1), (2153, 1), (2161, 3), (2183, 1), (2197, 1), (2209, 2), (2213, 1), (2243, 1), (2257, 1), (2269, 1), (2273, 1), (2279, 2), (2281, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 2), (2351, 1), (2362, 1), (2369, 1), (2371, 1), (2377, 1), (2381, 1), (2393, 1), (2411, 1), (2423, 1), (2441, 1), (2447, 1), (2449, 1), (2503, 1), (2507, 1), (2521, 2), (2537, 1), (2573, 1), (2593, 2), (2599, 1), (2617, 1), (2621, 1), (2623, 1), (2659, 1), (2677, 1), (2687, 1), (2693, 1), (2701, 2), (2707, 1), (2713, 1), (2729, 1), (2731, 1), (2773, 1), (2798, 1), (2809, 1), (2857, 1), (2861, 1), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2921, 1), (2927, 1), (2963, 1), (2969, 2), (2971, 1), (2993, 2), (3001, 1), (3019, 1), (3023, 1), (3037, 1), (3061, 1), (3071, 1), (3079, 1), (3089, 1), (3107, 1), (3109, 1), (3119, 1), (3121, 1), (3149, 1), (3161, 1), (3191, 1), (3193, 1), (3203, 1), (3217, 1), (3229, 1), (3251, 1), (3277, 1), (3293, 1), (3307, 1), (3331, 1), (3337, 1), (3343, 1), (3347, 1), (3359, 1), (3391, 1), (3427, 1), (3431, 1), (3433, 1), (3457, 1), (3473, 1), (3481, 1), (3491, 1), (3499, 1), (3511, 2), (3527, 1), (3533, 1), (3547, 1), (3557, 1), (3566, 1), (3569, 1), (3571, 1), (3583, 1), (3599, 1), (3623, 1), (3671, 1), (3673, 1), (3677, 1), (3683, 1), (3697, 1), (3713, 1), (3739, 1), (3761, 1), (3763, 1), (3779, 2), (3811, 1), (3847, 1), (3877, 1), (3901, 1), (3907, 1), (3919, 1), (3923, 1), (3931, 1), (3953, 1), (3959, 1), (3977, 1), (3979, 1), (3989, 1), (4003, 1), (4049, 1), (4079, 1), (4111, 1), (4153, 1), (4157, 1), (4159, 1), (4177, 1), (4181, 1), (4189, 1), (4219, 1), (4283, 1), (4289, 1), (4307, 1), (4319, 1), (4363, 1), (4373, 1), (4399, 1), (4409, 1), (4421, 1), (4441, 1), (4447, 1), (4489, 2), (4523, 1), (4559, 1), (4561, 1), (4591, 1), (4619, 2), (4621, 1), (4651, 1), (4679, 1), (4681, 1), (4703, 1), (4727, 1), (4751, 1), (4759, 1), (4787, 1), (4789, 1), (4799, 1), (4805, 1), (4861, 1), (4877, 1), (4903, 1), (4909, 1), (4933, 1), (4943, 1), (4973, 1), (4987, 1), (5009, 1), (5017, 1), (5039, 2), (5041, 1), (5063, 1), (5081, 1), (5087, 1), (5105, 1), (5123, 1), (5129, 1), (5141, 1), (5147, 1), (5167, 1), (5197, 1), (5221, 1), (5237, 1), (5249, 1), (5267, 1), (5303, 1), (5311, 1), (5329, 1), (5419, 1), (5459, 1), (5461, 1), (5527, 1), (5537, 1), (5543, 1), (5557, 1), (5569, 1), (5573, 1), (5609, 1), (5611, 1), (5617, 1), (5633, 1), (5653, 1), (5683, 1)]
private def hits34 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 33, 34, 35, 38, 39, 44, 51, 54, 55, 56, 65, 76, 77, 84, 90, 104, 119, 132, 135, 143, 152, 153, 170, 189, 208, 209, 220, 272, 285, 455, 494, 560, 594, 714, 935]
private theorem primes34 : ∀ e∈factors34, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors34.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower34 : 0 < 698377680 ∧ 58 ≤ oblongCount 698377680 :=
  ⟨by decide, score_lower (by decide) hits34 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper34 : (existing 698377680 (factorDivs factors34)).length ≤ 58 := by decide +kernel

private def factors35 : Table := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs35 : Table := [(2, 4), (3, 7), (4, 2), (5, 4), (7, 8), (8, 2), (9, 4), (11, 3), (12, 1), (13, 3), (16, 1), (17, 2), (19, 2), (23, 22), (25, 1), (27, 2), (28, 1), (29, 17), (31, 16), (37, 16), (41, 16), (43, 15), (47, 12), (49, 3), (53, 13), (58, 1), (59, 10), (61, 10), (62, 1), (67, 11), (69, 1), (71, 10), (73, 8), (74, 1), (77, 1), (79, 10), (81, 1), (83, 6), (89, 8), (92, 1), (93, 1), (97, 7), (101, 9), (103, 9), (107, 7), (109, 6), (113, 8), (121, 1), (127, 7), (131, 6), (134, 1), (137, 8), (139, 6), (141, 1), (145, 1), (148, 1), (149, 6), (151, 7), (153, 1), (155, 1), (157, 7), (159, 1), (163, 5), (167, 7), (173, 5), (179, 7), (181, 3), (191, 4), (193, 2), (197, 2), (199, 5), (201, 1), (203, 1), (211, 4), (217, 1), (223, 3), (227, 4), (229, 4), (233, 3), (239, 4), (241, 2), (251, 2), (254, 1), (256, 1), (257, 3), (261, 1), (263, 3), (269, 1), (271, 2), (277, 4), (281, 3), (283, 3), (287, 1), (291, 1), (293, 3), (307, 4), (311, 3), (313, 3), (317, 5), (329, 1), (331, 4), (337, 1), (347, 2), (349, 3), (353, 1), (359, 3), (367, 2), (373, 1), (379, 4), (383, 3), (386, 1), (389, 3), (393, 1), (397, 4), (401, 1), (409, 4), (415, 1), (419, 2), (421, 4), (424, 1), (431, 2), (433, 2), (439, 3), (443, 3), (449, 3), (457, 1), (461, 3), (463, 4), (467, 3), (472, 1), (479, 2), (487, 1), (489, 1), (491, 3), (499, 3), (503, 3), (509, 2), (521, 3), (523, 3), (526, 1), (529, 2), (533, 1), (541, 1), (547, 3), (549, 1), (557, 2), (559, 1), (563, 1), (569, 2), (571, 4), (577, 1), (591, 1), (593, 1), (599, 2), (601, 2), (607, 1), (613, 2), (617, 2), (619, 2), (631, 1), (641, 1), (643, 2), (647, 1), (649, 1), (653, 1), (659, 3), (661, 2), (667, 1), (673, 3), (683, 2), (689, 1), (691, 1), (701, 2), (707, 1), (709, 3), (713, 2), (719, 1), (721, 1), (727, 2), (729, 1), (733, 1), (739, 2), (743, 1), (751, 1), (757, 1), (761, 1), (769, 2), (773, 2), (787, 1), (797, 1), (809, 1), (821, 1), (823, 2), (829, 2), (831, 1), (839, 1), (841, 2), (851, 2), (853, 3), (857, 2), (859, 1), (863, 1), (877, 1), (881, 2), (883, 1), (887, 1), (899, 2), (909, 1), (911, 3), (929, 1), (933, 1), (937, 1), (941, 2), (943, 2), (947, 1), (953, 2), (961, 1), (967, 1), (977, 2), (989, 2), (991, 1), (997, 3), (1009, 1), (1011, 1), (1013, 1), (1019, 2), (1021, 2), (1031, 1), (1039, 2), (1049, 1), (1051, 1), (1061, 1), (1063, 1), (1069, 1), (1073, 1), (1087, 3), (1091, 2), (1093, 2), (1097, 1), (1103, 1), (1109, 1), (1123, 1), (1129, 1), (1151, 1), (1153, 1), (1161, 1), (1163, 1), (1171, 1), (1181, 1), (1189, 1), (1201, 2), (1213, 1), (1217, 1), (1219, 1), (1223, 1), (1231, 1), (1237, 1), (1247, 2), (1259, 1), (1271, 1), (1277, 1), (1283, 2), (1289, 1), (1291, 1), (1297, 1), (1301, 1), (1319, 1), (1321, 1), (1327, 2), (1333, 1), (1337, 1), (1357, 1), (1361, 1), (1367, 1), (1369, 1), (1373, 2), (1381, 1), (1399, 1), (1403, 1), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1447, 3), (1451, 1), (1453, 2), (1457, 2), (1459, 1), (1471, 1), (1481, 1), (1483, 1), (1487, 1), (1489, 1), (1493, 2), (1514, 1), (1517, 1), (1523, 1), (1531, 2), (1537, 1), (1541, 1), (1549, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1609, 1), (1621, 3), (1633, 1), (1637, 1), (1657, 1), (1663, 1), (1667, 1), (1679, 1), (1681, 1), (1699, 1), (1709, 1), (1711, 2), (1719, 1), (1723, 1), (1733, 2), (1741, 1), (1753, 1), (1769, 1), (1777, 2), (1787, 1), (1789, 1), (1801, 2), (1811, 1), (1817, 1), (1823, 1), (1829, 1), (1847, 1), (1849, 1), (1871, 2), (1873, 1), (1877, 1), (1879, 1), (1901, 1), (1907, 2), (1913, 1), (1927, 2), (1949, 1), (1951, 2), (1979, 1), (2003, 1), (2011, 1), (2021, 1), (2039, 1), (2047, 1), (2053, 1), (2059, 1), (2062, 1), (2063, 1), (2087, 1), (2089, 1), (2099, 2), (2117, 1), (2129, 1), (2131, 1), (2137, 2), (2141, 1), (2143, 1), (2153, 1), (2161, 2), (2183, 1), (2197, 1), (2201, 1), (2209, 1), (2213, 1), (2231, 1), (2243, 1), (2267, 1), (2269, 1), (2273, 1), (2279, 2), (2281, 1), (2287, 1), (2291, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 2), (2347, 1), (2351, 1), (2362, 1), (2369, 1), (2371, 1), (2381, 1), (2383, 1), (2393, 1), (2399, 1), (2411, 1), (2423, 1), (2441, 1), (2443, 1), (2447, 1), (2449, 1), (2503, 1), (2507, 1), (2521, 1), (2549, 1), (2551, 1), (2573, 1), (2593, 2), (2599, 1), (2617, 2), (2621, 1), (2659, 1), (2677, 1), (2687, 1), (2693, 1), (2701, 2), (2707, 1), (2713, 1), (2729, 1), (2731, 1), (2753, 1), (2773, 1), (2798, 1), (2801, 1), (2809, 1), (2851, 1), (2857, 1), (2861, 1), (2887, 2), (2893, 1), (2909, 1), (2911, 1), (2917, 1), (2927, 1), (2939, 1), (2963, 1), (2969, 1), (2993, 2), (3001, 1), (3019, 1), (3061, 1), (3079, 1), (3087, 1), (3109, 2), (3119, 1), (3121, 1), (3149, 2), (3151, 1), (3161, 1), (3191, 1), (3193, 1), (3203, 1), (3217, 1), (3221, 1), (3229, 1), (3251, 1), (3257, 1), (3277, 1), (3293, 1), (3299, 1), (3301, 1), (3307, 1), (3331, 1), (3337, 1), (3343, 2), (3347, 1), (3359, 2), (3391, 1), (3413, 1)]
private def hits35 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 33, 34, 35, 38, 39, 44, 50, 51, 55, 56, 65, 75, 76, 77, 84, 90, 99, 104, 119, 132, 143, 152, 153, 170, 175, 208, 209, 220, 272, 285, 399, 455, 475, 494, 560, 714, 935, 2925, 4199]
private theorem primes35 : ∀ e∈factors35, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors35.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower35 : 0 < 1163962800 ∧ 62 ≤ oblongCount 1163962800 :=
  ⟨by decide, score_lower (by decide) hits35 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper35 : (existing 1163962800 (factorDivs factors35)).length ≤ 62 := by decide +kernel

private def factors36 : Table := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs36 : Table := [(2, 3), (3, 3), (4, 2), (5, 12), (7, 6), (8, 1), (9, 1), (11, 3), (13, 4), (14, 1), (16, 1), (17, 2), (19, 1), (23, 23), (25, 5), (27, 1), (29, 18), (31, 21), (35, 1), (37, 15), (41, 17), (43, 16), (47, 14), (49, 2), (51, 1), (53, 15), (55, 1), (59, 11), (61, 9), (67, 11), (71, 9), (73, 7), (77, 1), (79, 9), (83, 9), (87, 1), (89, 9), (97, 8), (101, 8), (103, 6), (107, 7), (109, 8), (113, 8), (121, 1), (125, 1), (127, 8), (128, 1), (131, 8), (137, 6), (139, 7), (141, 1), (149, 4), (151, 7), (157, 7), (163, 3), (167, 7), (173, 6), (179, 5), (181, 3), (183, 1), (185, 2), (191, 3), (193, 3), (197, 3), (199, 5), (203, 1), (205, 1), (209, 1), (211, 4), (212, 1), (215, 1), (217, 1), (223, 4), (227, 3), (229, 5), (233, 3), (239, 3), (241, 2), (251, 2), (257, 3), (263, 3), (265, 1), (269, 3), (271, 3), (277, 3), (281, 5), (283, 2), (289, 1), (293, 4), (305, 1), (307, 4), (311, 3), (313, 3), (317, 4), (319, 1), (329, 1), (331, 3), (335, 1), (337, 1), (347, 2), (349, 2), (353, 3), (359, 3), (365, 1), (367, 2), (373, 4), (379, 3), (383, 1), (389, 3), (395, 1), (397, 4), (401, 1), (409, 4), (419, 2), (421, 4), (431, 3), (433, 2), (439, 4), (443, 3), (449, 3), (457, 2), (461, 2), (463, 4), (467, 2), (469, 1), (479, 2), (485, 1), (491, 3), (499, 2), (502, 1), (503, 2), (505, 1), (509, 2), (515, 1), (521, 2), (523, 2), (529, 2), (533, 1), (541, 1), (547, 3), (557, 1), (559, 1), (563, 1), (569, 2), (571, 5), (573, 1), (577, 3), (587, 2), (593, 3), (599, 1), (601, 1), (607, 2), (613, 2), (617, 3), (619, 1), (623, 1), (631, 2), (641, 2), (643, 3), (647, 1), (649, 1), (653, 1), (655, 1), (659, 3), (661, 1), (667, 2), (673, 3), (679, 1), (683, 2), (701, 2), (709, 2), (713, 1), (719, 2), (725, 1), (727, 2), (733, 1), (739, 2), (743, 2), (751, 2), (757, 2), (761, 1), (769, 1), (773, 3), (775, 1), (797, 1), (809, 1), (815, 1), (821, 2), (823, 2), (829, 3), (839, 1), (841, 2), (851, 2), (853, 2), (857, 2), (859, 1), (863, 2), (877, 1), (881, 2), (883, 1), (887, 1), (895, 1), (899, 1), (907, 1), (911, 3), (919, 1), (925, 1), (929, 1), (937, 1), (941, 2), (943, 1), (947, 1), (953, 2), (967, 1), (971, 2), (977, 2), (983, 1), (989, 2), (991, 2), (997, 2), (1009, 1), (1013, 2), (1019, 2), (1021, 2), (1029, 1), (1031, 2), (1039, 2), (1042, 1), (1049, 1), (1061, 2), (1063, 2), (1073, 1), (1081, 1), (1087, 2), (1091, 2), (1093, 1), (1097, 1), (1103, 1), (1109, 1), (1123, 2), (1129, 1), (1147, 1), (1153, 1), (1163, 2), (1171, 1), (1181, 2), (1187, 1), (1189, 2), (1201, 1), (1207, 1), (1213, 1), (1219, 1), (1223, 2), (1229, 1), (1231, 1), (1247, 2), (1249, 1), (1259, 1), (1271, 1), (1277, 1), (1283, 2), (1285, 1), (1289, 1), (1291, 1), (1297, 1), (1303, 1), (1319, 1), (1321, 1), (1327, 1), (1333, 1), (1337, 1), (1361, 1), (1367, 1), (1369, 2), (1373, 2), (1379, 1), (1381, 1), (1399, 1), (1403, 2), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1439, 1), (1447, 1), (1451, 1), (1453, 1), (1457, 1), (1459, 1), (1471, 1), (1481, 1), (1483, 2), (1489, 1), (1493, 1), (1511, 1), (1531, 1), (1537, 1), (1541, 1), (1549, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1607, 1), (1609, 1), (1621, 2), (1633, 2), (1637, 2), (1657, 1), (1663, 1), (1667, 2), (1669, 1), (1679, 1), (1681, 1), (1691, 1), (1697, 1), (1709, 1), (1711, 1), (1723, 1), (1733, 1), (1741, 1), (1747, 1), (1759, 1), (1761, 1), (1765, 1), (1769, 1), (1777, 1), (1783, 1), (1787, 1), (1789, 1), (1795, 1), (1811, 1), (1817, 2), (1823, 2), (1829, 1), (1847, 1), (1849, 1), (1861, 1), (1871, 2), (1873, 1), (1877, 1), (1889, 1), (1891, 1), (1895, 1), (1901, 1), (1907, 1), (1915, 1), (1927, 1), (1931, 1), (1945, 1), (1951, 1), (1961, 1), (1975, 1), (1979, 1), (2003, 1), (2017, 1), (2021, 1), (2039, 1), (2047, 1), (2053, 2), (2059, 1), (2063, 1), (2069, 1), (2075, 1), (2081, 1), (2087, 1), (2089, 1), (2099, 1), (2117, 1), (2129, 1), (2131, 2), (2137, 1), (2141, 1), (2143, 1), (2153, 1), (2161, 3), (2183, 1), (2197, 1), (2209, 2), (2213, 1), (2243, 1), (2257, 1), (2263, 1), (2269, 1), (2273, 1), (2279, 2), (2281, 1), (2285, 1), (2287, 1), (2309, 1), (2311, 1), (2339, 1), (2341, 2), (2351, 1), (2357, 1), (2369, 1), (2371, 1), (2377, 1), (2381, 1), (2393, 1), (2411, 1), (2423, 1), (2441, 1), (2447, 1), (2449, 1), (2461, 1), (2501, 1), (2503, 1), (2507, 1), (2521, 2), (2537, 1), (2573, 1), (2593, 2), (2599, 1), (2617, 1), (2621, 1), (2623, 1), (2659, 1), (2677, 1), (2687, 1), (2693, 1), (2701, 2), (2707, 1), (2713, 1), (2719, 1), (2729, 1), (2731, 1), (2749, 1), (2773, 1), (2809, 1), (2819, 1), (2843, 1)]
private def hits36 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 32, 33, 34, 35, 38, 39, 44, 51, 54, 55, 56, 65, 76, 77, 84, 90, 95, 104, 119, 132, 135, 143, 152, 153, 170, 189, 208, 209, 220, 272, 285, 351, 455, 494, 560, 594, 714, 935, 2079, 5984]
private theorem primes36 : ∀ e∈factors36, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors36.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower36 : 0 < 1396755360 ∧ 63 ≤ oblongCount 1396755360 :=
  ⟨by decide, score_lower (by decide) hits36 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper36 : (existing 1396755360 (factorDivs factors36)).length ≤ 63 := by decide +kernel

private def factors37 : Table := [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs37 : Table := [(2, 2), (3, 9), (4, 2), (5, 4), (6, 1), (7, 8), (8, 1), (9, 4), (11, 3), (13, 3), (14, 1), (17, 3), (19, 2), (23, 23), (25, 1), (27, 2), (29, 20), (31, 20), (37, 18), (41, 17), (43, 16), (46, 1), (47, 13), (49, 3), (53, 15), (59, 11), (61, 12), (67, 12), (69, 1), (71, 10), (73, 9), (74, 1), (77, 1), (79, 10), (81, 1), (83, 7), (89, 10), (93, 1), (97, 8), (101, 9), (103, 9), (107, 8), (109, 7), (113, 8), (121, 1), (127, 8), (128, 1), (131, 7), (137, 8), (139, 7), (141, 1), (145, 1), (149, 6), (151, 8), (153, 1), (155, 1), (157, 7), (159, 1), (163, 5), (167, 7), (173, 5), (179, 7), (181, 4), (191, 4), (193, 3), (197, 3), (199, 5), (201, 1), (203, 1), (209, 1), (211, 5), (212, 1), (217, 1), (223, 4), (227, 4), (229, 4), (233, 4), (236, 1), (239, 4), (241, 2), (251, 2), (257, 3), (261, 1), (263, 4), (269, 2), (271, 2), (277, 4), (281, 4), (283, 3), (287, 1), (291, 1), (293, 4), (307, 4), (311, 3), (313, 3), (317, 5), (329, 1), (331, 4), (337, 1), (343, 1), (347, 2), (349, 3), (353, 2), (359, 3), (367, 3), (373, 2), (379, 5), (383, 3), (389, 4), (393, 1), (397, 4), (401, 1), (409, 4), (415, 1), (419, 3), (421, 5), (423, 1), (431, 2), (433, 2), (439, 3), (443, 3), (449, 3), (457, 2), (461, 3), (463, 4), (467, 3), (479, 3), (487, 1), (489, 1), (491, 3), (499, 3), (503, 3), (509, 3), (521, 3), (523, 3), (529, 2), (533, 1), (541, 1), (547, 3), (549, 1), (557, 2), (559, 1), (563, 1), (569, 2), (571, 4), (577, 2), (587, 1), (591, 1), (593, 2), (599, 2), (601, 2), (607, 2), (613, 2), (617, 2), (619, 3), (631, 1), (641, 1), (643, 3), (647, 1), (649, 1), (653, 1), (659, 3), (661, 2), (667, 1), (669, 1), (673, 4), (677, 1), (683, 2), (689, 1), (691, 1), (701, 2), (707, 1), (709, 3), (713, 2), (719, 1), (721, 1), (727, 2), (729, 1), (733, 1), (739, 2), (743, 2), (751, 2), (757, 2), (761, 1), (769, 2), (773, 2), (787, 1), (797, 1), (809, 1), (821, 2), (823, 2), (829, 3), (831, 1), (839, 1), (841, 2), (851, 3), (853, 3), (857, 2), (859, 1), (863, 1), (877, 1), (881, 2), (883, 1), (887, 2), (899, 2), (907, 1), (909, 1), (911, 3), (929, 1), (933, 1), (937, 1), (941, 2), (943, 2), (947, 1), (953, 2), (961, 1), (967, 1), (971, 1), (977, 2), (989, 2), (991, 1), (997, 3), (1009, 1), (1011, 1), (1013, 2), (1019, 2), (1021, 2), (1031, 2), (1039, 2), (1049, 1), (1051, 1), (1061, 1), (1063, 1), (1069, 1), (1073, 1), (1087, 3), (1091, 2), (1093, 2), (1097, 1), (1103, 1), (1109, 1), (1123, 1), (1129, 2), (1151, 1), (1153, 1), (1161, 1), (1163, 1), (1171, 1), (1181, 2), (1189, 1), (1201, 2), (1213, 1), (1217, 1), (1219, 1), (1223, 1), (1231, 1), (1237, 1), (1247, 3), (1249, 1), (1259, 1), (1271, 1), (1277, 1), (1283, 2), (1289, 1), (1291, 1), (1297, 1), (1301, 1), (1303, 1), (1319, 1), (1321, 1), (1327, 2), (1333, 1), (1337, 1), (1357, 1), (1361, 1), (1367, 1), (1369, 2), (1373, 2), (1381, 2), (1399, 2), (1403, 1), (1423, 1), (1427, 1), (1429, 2), (1433, 2), (1439, 1), (1447, 3), (1451, 1), (1453, 2), (1457, 2), (1459, 1), (1471, 1), (1481, 1), (1483, 1), (1487, 1), (1489, 1), (1493, 2), (1511, 1), (1517, 1), (1523, 1), (1531, 2), (1537, 1), (1541, 1), (1549, 1), (1553, 1), (1559, 1), (1567, 1), (1571, 1), (1579, 1), (1583, 1), (1591, 1), (1597, 1), (1603, 1), (1609, 1), (1621, 3), (1633, 2), (1637, 2), (1657, 1), (1663, 1), (1667, 1), (1679, 1), (1681, 1), (1689, 1), (1699, 1), (1709, 1), (1711, 2)]
private def hits37 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 32, 33, 34, 35, 38, 39, 44, 50, 51, 55, 56, 65, 75, 76, 77, 84, 90, 95, 99, 104, 119, 132, 143, 152, 153, 170, 175, 208, 209, 220, 224, 272, 285, 399, 455, 475, 494, 560, 714, 935, 2925, 4199, 5984]
private theorem primes37 : ∀ e∈factors37, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors37.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower37 : 0 < 2327925600 ∧ 66 ≤ oblongCount 2327925600 :=
  ⟨by decide, score_lower (by decide) hits37 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper37 : (existing 2327925600 (factorDivs factors37)).length ≤ 66 := by decide +kernel

private def factors38 : Table := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs38 : Table := [(2, 6), (3, 4), (4, 3), (5, 5), (7, 9), (8, 2), (9, 2), (11, 4), (13, 5), (16, 1), (17, 2), (19, 2), (23, 24), (25, 1), (27, 1), (28, 1), (29, 18), (31, 20), (32, 1), (37, 18), (41, 19), (43, 17), (47, 14), (49, 3), (51, 1), (53, 16), (58, 1), (59, 12), (61, 10), (62, 1), (67, 13), (71, 11), (73, 9), (74, 1), (77, 1), (79, 11), (83, 8), (87, 1), (89, 9), (92, 1), (97, 9), (101, 10), (103, 9), (107, 8), (109, 8), (113, 9), (121, 1), (127, 9), (131, 9), (134, 1), (137, 8), (139, 7), (145, 1), (148, 1), (149, 7), (151, 9), (155, 1), (157, 8), (163, 6), (167, 8), (173, 5), (179, 7), (181, 3), (183, 1), (191, 4), (193, 4), (197, 3), (199, 6), (203, 1), (211, 4), (217, 1), (223, 3), (227, 4), (229, 6), (233, 3), (239, 4), (241, 2), (243, 1), (251, 2), (254, 1), (256, 1), (257, 5), (263, 3), (269, 2), (271, 3), (277, 5), (281, 4), (283, 3), (287, 1), (289, 1), (293, 4), (303, 1), (307, 5), (311, 4), (313, 3), (317, 5), (319, 1), (329, 1), (331, 4), (337, 3), (347, 2), (349, 4), (353, 3), (359, 4), (367, 3), (373, 3), (379, 5), (383, 3), (386, 1), (387, 1), (389, 3), (395, 1), (397, 4), (401, 2), (409, 4), (415, 1), (419, 2), (421, 4), (424, 1), (431, 3), (433, 3), (439, 4), (443, 3), (449, 4), (457, 2), (461, 3), (463, 4), (464, 1), (467, 3), (472, 1), (479, 2), (487, 1), (491, 4), (499, 3), (503, 3), (509, 2), (521, 3), (523, 3), (526, 1), (529, 2), (533, 1), (541, 2), (547, 3), (557, 2), (559, 1), (563, 1), (569, 3), (571, 5), (573, 1), (577, 2), (583, 1), (587, 1), (593, 2), (599, 2), (601, 2), (607, 1), (613, 2), (617, 2), (619, 2), (623, 1), (631, 2), (641, 2), (643, 2), (647, 1), (649, 1), (653, 2), (659, 3), (661, 2), (667, 2), (673, 3), (679, 1), (683, 2), (689, 1), (691, 1), (701, 3), (707, 1), (709, 3), (713, 2), (719, 1), (721, 1), (727, 3), (733, 2), (739, 3), (743, 2), (751, 1), (757, 2), (761, 1), (769, 2), (773, 2), (787, 1), (797, 1), (809, 1), (821, 2), (823, 2), (829, 2), (839, 1), (841, 2), (851, 2), (853, 3), (857, 2), (859, 2), (863, 1), (877, 2), (881, 2), (883, 1), (887, 1), (899, 2), (911, 3), (919, 1), (929, 1), (937, 1), (941, 2), (943, 2), (947, 1), (953, 2), (961, 1), (967, 1), (971, 1), (977, 2), (983, 1), (989, 2), (991, 2), (997, 3), (1004, 1), (1009, 1), (1013, 1), (1019, 2), (1021, 2), (1029, 1), (1031, 1), (1039, 3), (1049, 2), (1051, 1), (1061, 2), (1063, 2), (1069, 1), (1073, 1), (1081, 1), (1087, 3), (1091, 2), (1093, 2), (1097, 2), (1103, 2), (1109, 1), (1123, 2), (1127, 1), (1129, 1)]
private def hits38 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 33, 34, 35, 38, 39, 44, 50, 51, 54, 55, 56, 65, 75, 76, 77, 84, 90, 99, 104, 119, 132, 135, 143, 152, 153, 170, 175, 189, 208, 209, 220, 272, 285, 350, 399, 455, 475, 494, 560, 594, 714, 935, 2925, 4199]
private theorem primes38 : ∀ e∈factors38, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors38.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower38 : 0 < 3491888400 ∧ 69 ≤ oblongCount 3491888400 :=
  ⟨by decide, score_lower (by decide) hits38 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper38 : (existing 3491888400 (factorDivs factors38)).length ≤ 69 := by decide +kernel

private def factors39 : Table := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs39 : Table := [(2, 4), (3, 8), (4, 3), (5, 12), (7, 6), (8, 3), (9, 4), (11, 6), (12, 1), (13, 4), (16, 1), (17, 2), (19, 2), (23, 2), (25, 5), (27, 1), (28, 1), (29, 19), (31, 18), (35, 1), (37, 14), (41, 16), (43, 18), (45, 1), (47, 16), (49, 2), (53, 13), (58, 1), (59, 11), (61, 11), (64, 1), (67, 13), (71, 14), (73, 9), (74, 1), (77, 1), (79, 12), (81, 1), (82, 1), (83, 9), (87, 1), (89, 8), (91, 1), (93, 2), (97, 7), (101, 9), (103, 10), (107, 7), (109, 9), (111, 1), (113, 8), (121, 1), (123, 1), (125, 2), (127, 8), (131, 5), (134, 1), (137, 8), (139, 9), (141, 1), (145, 1), (149, 7), (151, 8), (153, 1), (157, 7), (159, 1), (163, 5), (167, 6), (173, 8), (179, 6), (181, 3), (185, 2), (191, 3), (193, 4), (197, 3), (199, 7), (201, 1), (203, 1), (205, 1), (208, 1), (211, 5), (215, 2), (217, 2), (218, 1), (223, 4), (227, 5), (229, 6), (233, 5), (239, 5), (241, 5), (251, 4), (256, 1), (257, 3), (261, 1), (263, 3), (265, 1), (267, 1), (269, 4), (271, 3), (277, 4), (281, 5), (283, 3), (291, 1), (293, 4), (307, 4), (309, 1), (311, 3), (313, 4), (317, 4), (329, 1), (331, 4), (332, 1), (335, 1), (337, 3), (347, 4), (349, 3), (353, 3), (355, 1), (359, 3), (365, 1), (367, 1), (370, 1), (373, 2), (379, 3), (383, 1), (389, 2), (393, 1), (395, 1), (397, 5), (401, 2), (409, 4), (419, 3), (421, 4), (424, 1), (427, 1), (431, 2), (433, 1), (439, 4), (443, 5), (449, 6), (457, 2), (461, 3), (463, 6), (467, 3), (479, 1), (487, 1), (491, 3), (499, 2), (503, 2), (505, 1), (509, 2), (515, 2), (521, 3), (523, 3), (526, 1), (533, 1), (541, 1), (547, 3), (549, 1), (553, 1), (557, 1), (559, 1), (563, 1), (569, 2), (571, 4), (577, 2), (587, 1), (591, 1), (593, 2), (599, 2), (601, 2), (607, 2), (613, 4), (617, 3), (619, 2), (631, 1), (641, 2), (643, 3), (647, 1), (649, 1), (655, 1), (659, 3), (661, 3), (673, 3), (683, 3), (685, 1), (691, 1), (701, 2), (709, 2), (719, 2), (725, 1), (727, 3), (733, 1), (739, 1), (743, 2)]
private def hits39 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 33, 34, 35, 38, 39, 44, 45, 51, 55, 56, 65, 68, 69, 76, 77, 84, 90, 91, 104, 114, 119, 132, 143, 152, 153, 170, 207, 208, 209, 220, 230, 252, 272, 285, 322, 390, 455, 494, 560, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 3059]
private theorem primes39 : ∀ e∈factors39, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors39.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower39 : 0 < 5354228880 ∧ 72 ≤ oblongCount 5354228880 :=
  ⟨by decide, score_lower (by decide) hits39 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper39 : (existing 5354228880 (factorDivs factors39)).length ≤ 72 := by decide +kernel

private def factors40 : Table := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs40 : Table := [(2, 3), (3, 4), (4, 2), (5, 5), (7, 9), (8, 1), (9, 2), (11, 4), (13, 5), (14, 1), (16, 1), (17, 3), (19, 2), (23, 25), (25, 1), (27, 1), (29, 21), (31, 24), (37, 20), (41, 20), (43, 19), (46, 1), (47, 15), (49, 3), (51, 1), (53, 18), (59, 13), (61, 12), (67, 14), (71, 11), (73, 10), (74, 1), (77, 1), (79, 11), (83, 9), (87, 1), (89, 11), (97, 10), (101, 10), (103, 9), (107, 9), (109, 9), (113, 9), (121, 1), (127, 10), (128, 1), (131, 10), (137, 8), (139, 8), (141, 1), (145, 1), (149, 7), (151, 10), (155, 1), (157, 8), (163, 6), (167, 8), (173, 6), (179, 7), (181, 4), (183, 1), (185, 1), (191, 4), (193, 5), (197, 4), (199, 6), (203, 1), (209, 1), (211, 5), (212, 1), (217, 1), (223, 5), (227, 4), (229, 6), (232, 1), (233, 4), (236, 1), (239, 4), (241, 2), (243, 1), (251, 2), (257, 5), (263, 4), (269, 3), (271, 3), (277, 5), (281, 5), (283, 3), (287, 1), (289, 1), (293, 5), (303, 1), (307, 5), (311, 4), (313, 3), (317, 5), (319, 1), (329, 1), (331, 4), (337, 3), (343, 1), (347, 2), (349, 4), (353, 4), (359, 4), (367, 4), (373, 4), (379, 6), (383, 3), (387, 1), (389, 4), (395, 1), (397, 4), (401, 2), (409, 4), (415, 1), (419, 3), (421, 5), (431, 3), (433, 3), (439, 4), (443, 3), (449, 4), (457, 3), (461, 3), (463, 4), (467, 3), (469, 1), (479, 3), (487, 1), (491, 4), (499, 3), (502, 1), (503, 3), (509, 3), (521, 3), (523, 3), (529, 2), (533, 1), (541, 2), (547, 3), (557, 2), (559, 1), (563, 2), (569, 3)]
private def hits40 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 50, 51, 54, 55, 56, 65, 75, 76, 77, 84, 90, 95, 99, 104, 119, 132, 135, 143, 152, 153, 170, 175, 189, 208, 209, 220, 224, 272, 285, 350, 351, 399, 455, 475, 494, 560, 594, 714, 935, 2079, 2925, 4199, 5984]
private theorem primes40 : ∀ e∈factors40, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors40.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower40 : 0 < 6983776800 ∧ 75 ≤ oblongCount 6983776800 :=
  ⟨by decide, score_lower (by decide) hits40 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper40 : (existing 6983776800 (factorDivs factors40)).length ≤ 75 := by decide +kernel

private def factors41 : Table := [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs41 : Table := [(2, 3), (3, 10), (4, 3), (5, 13), (6, 1), (7, 7), (8, 1), (9, 4), (11, 6), (13, 4), (14, 1), (17, 3), (19, 2), (23, 2), (25, 5), (27, 1), (29, 22), (31, 21), (32, 1), (35, 1), (37, 17), (41, 18), (43, 19), (45, 1), (47, 16), (49, 2), (53, 15), (59, 13), (61, 12), (67, 15), (71, 15), (73, 9), (77, 1), (79, 12), (81, 1), (83, 11), (87, 1), (89, 9), (91, 1), (93, 2), (97, 8), (101, 10), (103, 10), (104, 1), (107, 9), (109, 11), (111, 1), (113, 8), (121, 1), (123, 1), (125, 2), (127, 8), (128, 1), (131, 6), (137, 8), (139, 10), (141, 1), (145, 1), (149, 7), (151, 9), (153, 1), (157, 7), (159, 1), (163, 5), (166, 1), (167, 6), (173, 8), (179, 6), (181, 4), (185, 3), (191, 3), (193, 4), (197, 4), (199, 8), (201, 1), (203, 1), (205, 1), (209, 1), (211, 7), (212, 1), (215, 2), (217, 2), (223, 5), (227, 5), (229, 6), (233, 6), (235, 1), (239, 5), (241, 5), (251, 4), (257, 3), (261, 1), (263, 4), (265, 1), (267, 1), (269, 5), (271, 3), (277, 4), (281, 7), (283, 4), (291, 1), (293, 5), (305, 1), (307, 4), (309, 1), (311, 3), (313, 4), (317, 4), (329, 1), (331, 4), (335, 1), (337, 3), (347, 4), (349, 3), (353, 4), (355, 1), (359, 3), (365, 2), (367, 2)]
private def hits41 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35, 38, 39, 44, 45, 51, 55, 56, 65, 68, 69, 76, 77, 84, 90, 91, 95, 104, 114, 119, 132, 143, 152, 153, 160, 170, 207, 208, 209, 220, 230, 252, 272, 285, 322, 390, 455, 494, 560, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 3059, 5984]
private theorem primes41 : ∀ e∈factors41, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors41.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower41 : 0 < 10708457760 ∧ 76 ≤ oblongCount 10708457760 :=
  ⟨by decide, score_lower (by decide) hits41 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper41 : (existing 10708457760 (factorDivs factors41)).length ≤ 76 := by decide +kernel

private def factors42 : Table := [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs42 : Table := [(2, 2), (3, 4), (4, 1), (5, 5), (7, 11), (8, 1), (9, 3), (11, 6), (13, 5), (17, 4), (19, 2), (23, 28), (25, 1), (27, 1), (29, 22), (31, 24), (37, 22), (41, 21), (43, 19), (47, 17), (49, 4), (51, 1), (53, 18), (59, 13), (61, 12), (64, 1), (67, 14), (71, 11), (73, 11), (77, 1), (79, 12), (83, 10), (87, 1), (89, 11), (97, 10), (101, 10), (103, 9), (106, 1), (107, 10), (109, 9), (113, 9), (116, 1), (118, 1), (121, 1), (123, 1), (127, 10), (131, 10), (137, 9), (139, 8), (141, 1), (145, 1), (149, 8), (151, 10), (155, 1), (157, 9), (163, 6), (167, 8), (173, 6), (179, 7), (181, 5), (183, 1), (185, 1), (191, 5), (193, 7), (197, 4), (199, 7), (203, 1), (209, 1), (211, 5), (217, 1), (223, 5), (227, 5), (229, 6), (233, 5), (239, 4), (241, 2), (243, 1), (251, 4), (257, 5), (259, 1), (263, 4), (269, 4), (271, 4), (277, 6), (281, 5), (283, 3)]
private def hits42 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 50, 51, 54, 55, 56, 63, 64, 65, 75, 76, 77, 84, 90, 95, 99, 104, 119, 132, 135, 143, 152, 153, 170, 175, 189, 208, 209, 220, 224, 272, 285, 350, 351, 399, 455, 475, 494, 560, 594, 714, 935, 1728, 2079, 2925, 4199, 5984]
private theorem primes42 : ∀ e∈factors42, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors42.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower42 : 0 < 13967553600 ∧ 78 ≤ oblongCount 13967553600 :=
  ⟨by decide, score_lower (by decide) hits42 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper42 : (existing 13967553600 (factorDivs factors42)).length ≤ 78 := by decide +kernel

private def factors43 : Table := [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs43 : Table := [(2, 6), (3, 4), (4, 4), (5, 13), (7, 7), (8, 3), (9, 1), (11, 6), (13, 5), (15, 1), (16, 1), (17, 2), (19, 2), (23, 2), (25, 6), (27, 1), (28, 1), (29, 23), (31, 24), (32, 1), (35, 1), (37, 17), (41, 19), (43, 20), (47, 19), (49, 2), (51, 1), (53, 16), (55, 1), (58, 1), (59, 13), (61, 13), (64, 1), (67, 15), (71, 15), (73, 11), (74, 1), (77, 1), (79, 14), (82, 1), (83, 11), (87, 1), (89, 10), (91, 1), (97, 8), (101, 9), (103, 11), (107, 8), (109, 11), (113, 11), (121, 1), (125, 2), (127, 12), (131, 8), (134, 1), (137, 8), (139, 9), (145, 1), (149, 8), (151, 9), (157, 8), (163, 5), (167, 7), (173, 8), (179, 6), (181, 3), (183, 1), (185, 2), (191, 4), (193, 5), (194, 1), (197, 4), (199, 8), (203, 1), (205, 2), (208, 1), (211, 5), (215, 2), (217, 2), (218, 1), (223, 5), (227, 6), (229, 7), (233, 5), (239, 5), (241, 5)]
private def hits43 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 65, 68, 69, 76, 77, 84, 90, 91, 104, 114, 119, 132, 135, 143, 152, 153, 170, 189, 207, 208, 209, 220, 230, 252, 272, 285, 322, 390, 455, 459, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 3059, 21735]
private theorem primes43 : ∀ e∈factors43, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors43.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower43 : 0 < 16062686640 ∧ 80 ≤ oblongCount 16062686640 :=
  ⟨by decide, score_lower (by decide) hits43 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper43 : (existing 16062686640 (factorDivs factors43)).length ≤ 80 := by decide +kernel

private def factors44 : Table := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs44 : Table := [(2, 5), (3, 9), (4, 5), (5, 5), (7, 9), (8, 3), (9, 7), (11, 7), (12, 1), (13, 4), (16, 1), (17, 3), (19, 3), (23, 2), (25, 2), (27, 2), (28, 1), (29, 24), (31, 22), (37, 20), (41, 21), (43, 22), (47, 17), (49, 4), (53, 16), (58, 1), (59, 15), (61, 14), (62, 1), (64, 1), (67, 17), (71, 16), (73, 13), (74, 2), (77, 1), (79, 14), (81, 1), (82, 1), (83, 9), (87, 1), (89, 10), (91, 1), (93, 2), (97, 9), (101, 11), (103, 14), (107, 10), (109, 10), (111, 1), (113, 10), (121, 1), (123, 1), (127, 9), (131, 7), (134, 1), (137, 12), (139, 10), (141, 1), (145, 1), (148, 1)]
private def hits44 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 34, 35, 38, 39, 44, 45, 50, 51, 55, 56, 65, 68, 69, 75, 76, 77, 84, 90, 91, 99, 104, 114, 119, 132, 143, 152, 153, 170, 175, 207, 208, 209, 220, 230, 252, 272, 275, 285, 299, 322, 390, 399, 455, 475, 494, 560, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 2925, 3059, 4199]
private theorem primes44 : ∀ e∈factors44, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors44.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower44 : 0 < 26771144400 ∧ 84 ≤ oblongCount 26771144400 :=
  ⟨by decide, score_lower (by decide) hits44 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper44 : (existing 26771144400 (factorDivs factors44)).length ≤ 84 := by decide +kernel

private def factors45 : Table := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs45 : Table := [(2, 4), (3, 4), (4, 3), (5, 14), (7, 8), (8, 1), (9, 1), (11, 6), (13, 5), (14, 1), (15, 1), (16, 1), (17, 3), (19, 2), (23, 2), (25, 6), (27, 1), (29, 26), (31, 27), (32, 1), (35, 1), (37, 20), (41, 21), (43, 22), (47, 19), (49, 2), (51, 1), (53, 18), (55, 1), (59, 15), (61, 14), (67, 17), (71, 16), (73, 11), (77, 1), (79, 14), (83, 13), (87, 1), (89, 11), (91, 1), (97, 10), (101, 10), (103, 11), (104, 1), (107, 10), (109, 13), (113, 11), (121, 1)]
private def hits45 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 65, 68, 69, 76, 77, 84, 90, 91, 95, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 189, 207, 208, 209, 220, 230, 252, 272, 285, 322, 351, 390, 455, 459, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 2079, 2184, 2736, 3059, 5984, 21735]
private theorem primes45 : ∀ e∈factors45, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors45.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower45 : 0 < 32125373280 ∧ 86 ≤ oblongCount 32125373280 :=
  ⟨by decide, score_lower (by decide) hits45 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper45 : (existing 32125373280 (factorDivs factors45)).length ≤ 86 := by decide +kernel

private def factors46 : Table := [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs46 : Table := [(2, 5), (3, 11), (4, 3), (5, 5), (6, 1), (7, 10), (8, 1), (9, 7), (11, 7), (13, 4), (14, 1), (17, 4), (19, 3), (23, 2), (25, 2), (27, 2), (29, 27), (31, 26), (32, 1), (37, 24), (41, 23), (43, 23), (47, 19), (49, 4), (53, 18), (59, 17), (61, 16), (67, 19), (71, 17), (73, 14), (74, 1)]
private def hits46 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 55, 56, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 99, 104, 114, 119, 132, 143, 152, 153, 160, 170, 175, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 390, 399, 455, 475, 494, 560, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 2925, 3059, 4199, 5984]
private theorem primes46 : ∀ e∈factors46, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors46.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower46 : 0 < 53542288800 ∧ 89 ≤ oblongCount 53542288800 :=
  ⟨by decide, score_lower (by decide) hits46 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper46 : (existing 53542288800 (factorDivs factors46)).length ≤ 89 := by decide +kernel

private def factors47 : Table := [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs47 : Table := [(2, 3), (3, 4), (4, 1), (5, 16), (7, 10), (8, 1), (9, 2), (11, 7), (13, 5), (15, 1), (16, 1), (17, 4), (19, 2), (23, 2), (25, 6), (27, 1), (29, 27), (31, 27), (35, 1), (37, 21), (41, 22), (43, 22), (47, 21), (49, 3), (51, 1), (52, 1), (53, 18), (55, 1), (59, 15), (61, 15)]
private def hits47 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 63, 64, 65, 68, 69, 76, 77, 84, 90, 91, 95, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 189, 207, 208, 209, 220, 230, 252, 272, 285, 322, 351, 390, 455, 459, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 1728, 2079, 2184, 2736, 3059, 3519, 5984, 21735]
private theorem primes47 : ∀ e∈factors47, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors47.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower47 : 0 < 64250746560 ∧ 90 ≤ oblongCount 64250746560 :=
  ⟨by decide, score_lower (by decide) hits47 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper47 : (existing 64250746560 (factorDivs factors47)).length ≤ 90 := by decide +kernel

private def factors48 : Table := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs48 : Table := [(2, 7), (3, 7), (4, 6), (5, 6), (7, 10), (8, 3), (9, 2), (11, 8), (13, 6), (16, 1), (17, 3), (19, 3), (23, 2), (25, 2), (27, 1), (28, 1), (29, 28), (31, 28), (32, 1), (37, 23), (41, 25), (43, 24), (47, 20), (49, 5)]
private def hits48 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 65, 68, 69, 75, 76, 77, 84, 90, 91, 99, 104, 114, 119, 132, 135, 143, 152, 153, 170, 175, 189, 207, 208, 209, 220, 230, 252, 272, 275, 285, 299, 322, 350, 390, 399, 455, 459, 475, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 2925, 3059, 4199, 21735]
private theorem primes48 : ∀ e∈factors48, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors48.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower48 : 0 < 80313433200 ∧ 93 ≤ oblongCount 80313433200 :=
  ⟨by decide, score_lower (by decide) hits48 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper48 : (existing 80313433200 (factorDivs factors48)).length ≤ 93 := by decide +kernel

private def factors49 : Table := [(2, 6), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs49 : Table := [(2, 3), (3, 12), (4, 1), (5, 5), (7, 12), (9, 7), (11, 9), (13, 4), (16, 1), (17, 5), (19, 3), (23, 2), (25, 2), (27, 3), (29, 28), (31, 26), (37, 26)]
private def hits49 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 55, 56, 63, 64, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 99, 104, 114, 119, 132, 143, 152, 153, 160, 170, 175, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 390, 399, 455, 475, 494, 560, 575, 714, 759, 935, 1104, 1196, 1287, 1495, 2184, 2736, 2925, 3059, 3519, 4199, 5984, 25024]
private theorem primes49 : ∀ e∈factors49, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors49.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower49 : 0 < 107084577600 ∧ 94 ≤ oblongCount 107084577600 :=
  ⟨by decide, score_lower (by decide) hits49 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper49 : (existing 107084577600 (factorDivs factors49)).length ≤ 94 := by decide +kernel

private def factors50 : Table := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs50 : Table := [(2, 6), (3, 7), (4, 3), (5, 6), (7, 11), (8, 1), (9, 2), (11, 8), (13, 6), (14, 1), (16, 1), (17, 4), (19, 3), (23, 2)]
private def hits50 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 175, 189, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 350, 351, 390, 399, 455, 459, 475, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 2079, 2184, 2736, 2925, 3059, 4199, 5984, 21735]
private theorem primes50 : ∀ e∈factors50, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors50.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower50 : 0 < 160626866400 ∧ 100 ≤ oblongCount 160626866400 :=
  ⟨by decide, score_lower (by decide) hits50 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper50 : (existing 160626866400 (factorDivs factors50)).length ≤ 100 := by decide +kernel

private def factors51 : Table := [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs51 : Table := [(2, 3), (3, 7), (4, 1), (5, 6), (7, 13), (8, 1), (9, 3), (11, 10)]
private def hits51 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 63, 64, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 175, 189, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 350, 351, 390, 399, 455, 459, 475, 494, 560, 575, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 1728, 2079, 2184, 2736, 2925, 3059, 3519, 4199, 5984, 21735, 25024]
private theorem primes51 : ∀ e∈factors51, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors51.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower51 : 0 < 321253732800 ∧ 106 ≤ oblongCount 321253732800 :=
  ⟨by decide, score_lower (by decide) hits51 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper51 : (existing 321253732800 (factorDivs factors51)).length ≤ 106 := by decide +kernel

private def factors52 : Table := [(2, 5), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs52 : Table := [(2, 6), (3, 2), (4, 3), (5, 6), (7, 12), (8, 1)]
private def hits52 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 65, 68, 69, 75, 76, 77, 80, 84, 90, 91, 95, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 161, 170, 175, 189, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 323, 324, 350, 351, 390, 399, 455, 459, 475, 494, 560, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 1539, 2024, 2079, 2184, 2736, 2925, 3059, 4199, 5984, 21735, 52325]
private theorem primes52 : ∀ e∈factors52, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors52.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower52 : 0 < 481880599200 ∧ 107 ≤ oblongCount 481880599200 :=
  ⟨by decide, score_lower (by decide) hits52 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper52 : (existing 481880599200 (factorDivs factors52)).length ≤ 107 := by decide +kernel

private def factors53 : Table := [(2, 7), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs53 : Table := [(2, 1), (3, 7), (4, 1), (5, 6)]
private def hits53 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 63, 64, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 175, 189, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 350, 351, 384, 390, 399, 455, 459, 475, 494, 560, 575, 594, 714, 759, 896, 935, 1104, 1196, 1287, 1495, 1728, 2079, 2184, 2431, 2736, 2925, 3059, 3519, 4199, 5984, 21735, 25024]
private theorem primes53 : ∀ e∈factors53, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors53.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower53 : 0 < 642507465600 ∧ 109 ≤ oblongCount 642507465600 :=
  ⟨by decide, score_lower (by decide) hits53 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper53 : (existing 642507465600 (factorDivs factors53)).length ≤ 109 := by decide +kernel

private def factors54 : Table := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs54 : Table := [(2, 5), (3, 8), (4, 4)]
private def hits54 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 57, 65, 68, 69, 76, 77, 84, 87, 90, 91, 95, 104, 114, 115, 116, 119, 132, 135, 143, 144, 152, 153, 160, 170, 189, 203, 207, 208, 209, 220, 230, 231, 252, 260, 272, 285, 322, 351, 377, 390, 455, 459, 493, 494, 551, 560, 594, 608, 714, 759, 782, 935, 1044, 1104, 1196, 1287, 1495, 1595, 2001, 2079, 2184, 2261, 2464, 2639, 2736, 3059, 4640, 4784, 5984, 6669, 10556, 19227, 21735]
private theorem primes54 : ∀ e∈factors54, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors54.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower54 : 0 < 931635825120 ∧ 112 ≤ oblongCount 931635825120 :=
  ⟨by decide, score_lower (by decide) hits54 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper54 : (existing 931635825120 (factorDivs factors54)).length ≤ 112 := by decide +kernel

private def factors55 : Table := [(2, 6), (3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs55 : Table := [(2, 3), (3, 3), (4, 1)]
private def hits55 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 63, 64, 65, 68, 69, 75, 76, 77, 80, 84, 90, 91, 95, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 161, 170, 175, 189, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 323, 324, 350, 351, 390, 399, 455, 459, 475, 494, 560, 575, 594, 714, 759, 935, 1104, 1196, 1287, 1495, 1539, 1728, 2024, 2079, 2184, 2736, 2925, 3059, 3519, 4199, 5984, 21735, 25024, 52325]
private theorem primes55 : ∀ e∈factors55, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors55.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower55 : 0 < 963761198400 ∧ 113 ≤ oblongCount 963761198400 :=
  ⟨by decide, score_lower (by decide) hits55 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper55 : (existing 963761198400 (factorDivs factors55)).length ≤ 113 := by decide +kernel

private def factors56 : Table := [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs56 : Table := [(2, 6)]
private def hits56 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 55, 56, 57, 65, 68, 69, 75, 76, 77, 84, 87, 90, 91, 95, 99, 104, 114, 115, 116, 119, 132, 143, 144, 152, 153, 160, 170, 174, 175, 203, 207, 208, 209, 220, 224, 230, 231, 252, 260, 272, 275, 285, 299, 322, 390, 399, 455, 475, 493, 494, 550, 551, 560, 608, 714, 759, 935, 1044, 1104, 1196, 1275, 1287, 1449, 1495, 1595, 2001, 2184, 2261, 2464, 2639, 2736, 2925, 3059, 3450, 4199, 4640, 4784, 5984, 19227]
private theorem primes56 : ∀ e∈factors56, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors56.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower56 : 0 < 1552726375200 ∧ 116 ≤ oblongCount 1552726375200 :=
  ⟨by decide, score_lower (by decide) hits56 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper56 : (existing 1552726375200 (factorDivs factors56)).length ≤ 116 := by decide +kernel

private def factors57 : Table := [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs57 : Table := [(2, 4)]
private def hits57 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 57, 63, 64, 65, 68, 69, 76, 77, 84, 87, 90, 91, 95, 104, 114, 115, 116, 119, 132, 135, 143, 144, 152, 153, 160, 170, 189, 203, 207, 208, 209, 220, 230, 231, 252, 260, 272, 285, 319, 322, 351, 377, 390, 455, 459, 493, 494, 551, 560, 594, 608, 714, 759, 782, 935, 1044, 1104, 1196, 1287, 1495, 1595, 1728, 2001, 2079, 2184, 2261, 2464, 2639, 2736, 3059, 3519, 4640, 4784, 5984, 6669, 10556, 19227, 21735]
private theorem primes57 : ∀ e∈factors57, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors57.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower57 : 0 < 1863271650240 ∧ 117 ≤ oblongCount 1863271650240 :=
  ⟨by decide, score_lower (by decide) hits57 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper57 : (existing 1863271650240 (factorDivs factors57)).length ≤ 117 := by decide +kernel

private def factors58 : Table := [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs58 : Table := []
private def hits58 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 48, 49, 50, 51, 54, 55, 56, 63, 64, 65, 68, 69, 75, 76, 77, 84, 90, 91, 95, 98, 99, 104, 114, 119, 132, 135, 143, 152, 153, 160, 170, 175, 189, 195, 207, 208, 209, 220, 224, 230, 252, 272, 275, 285, 299, 322, 350, 351, 390, 391, 399, 440, 441, 455, 459, 475, 494, 539, 560, 575, 594, 714, 735, 759, 832, 935, 1104, 1196, 1224, 1274, 1287, 1495, 1728, 2079, 2184, 2736, 2925, 3059, 3135, 3519, 4199, 5984, 21735, 25024]
private theorem primes58 : ∀ e∈factors58, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors58.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower58 : 0 < 2248776129600 ∧ 119 ≤ oblongCount 2248776129600 :=
  ⟨by decide, score_lower (by decide) hits58 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper58 : (existing 2248776129600 (factorDivs factors58)).length ≤ 119 := by decide +kernel

private def factors59 : Table := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs59 : Table := []
private def hits59 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 38, 39, 44, 45, 50, 51, 54, 55, 56, 57, 65, 68, 69, 75, 76, 77, 84, 87, 90, 91, 99, 104, 114, 115, 116, 119, 132, 135, 143, 144, 152, 153, 170, 174, 175, 189, 203, 207, 208, 209, 220, 230, 231, 252, 260, 272, 275, 285, 299, 322, 350, 377, 390, 399, 455, 459, 475, 493, 494, 550, 551, 560, 594, 714, 759, 782, 935, 1044, 1104, 1196, 1275, 1287, 1449, 1495, 1595, 2001, 2184, 2261, 2639, 2736, 2925, 3059, 3450, 4199, 4784, 6669, 10556, 19227, 21735]
private theorem primes59 : ∀ e∈factors59, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors59.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower59 : 0 < 2329089562800 ∧ 121 ≤ oblongCount 2329089562800 :=
  ⟨by decide, score_lower (by decide) hits59 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper59 : (existing 2329089562800 (factorDivs factors59)).length ≤ 121 := by decide +kernel

private def factors60 : Table := [(2, 6), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def runs60 : Table := []
private def hits60 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 55, 56, 57, 63, 64, 65, 68, 69, 75, 76, 77, 84, 87, 90, 91, 95, 99, 104, 114, 115, 116, 119, 132, 143, 144, 152, 153, 160, 170, 174, 175, 203, 207, 208, 209, 220, 224, 230, 231, 252, 260, 272, 275, 285, 299, 319, 322, 390, 399, 455, 475, 493, 494, 550, 551, 560, 575, 608, 714, 759, 935, 1044, 1104, 1196, 1275, 1287, 1449, 1495, 1595, 2001, 2184, 2261, 2464, 2639, 2736, 2925, 3059, 3450, 3519, 4199, 4640, 4784, 5984, 19227, 25024]
private theorem primes60 : ∀ e∈factors60, Nat.Prime e.1 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp
    (by decide +kernel : factors60.all (fun e => decide e.1.Prime) = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem lower60 : 0 < 3105452750400 ∧ 122 ≤ oblongCount 3105452750400 :=
  ⟨by decide, score_lower (by decide) hits60 (by decide +kernel) (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem upper60 : (existing 3105452750400 (factorDivs factors60)).length ≤ 122 := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem benchmarks : Lower records :=
List.forall_mem_cons.mpr ⟨lower0,
List.forall_mem_cons.mpr ⟨lower1,
List.forall_mem_cons.mpr ⟨lower2,
List.forall_mem_cons.mpr ⟨lower3,
List.forall_mem_cons.mpr ⟨lower4,
List.forall_mem_cons.mpr ⟨lower5,
List.forall_mem_cons.mpr ⟨lower6,
List.forall_mem_cons.mpr ⟨lower7,
List.forall_mem_cons.mpr ⟨lower8,
List.forall_mem_cons.mpr ⟨lower9,
List.forall_mem_cons.mpr ⟨lower10,
List.forall_mem_cons.mpr ⟨lower11,
List.forall_mem_cons.mpr ⟨lower12,
List.forall_mem_cons.mpr ⟨lower13,
List.forall_mem_cons.mpr ⟨lower14,
List.forall_mem_cons.mpr ⟨lower15,
List.forall_mem_cons.mpr ⟨lower16,
List.forall_mem_cons.mpr ⟨lower17,
List.forall_mem_cons.mpr ⟨lower18,
List.forall_mem_cons.mpr ⟨lower19,
List.forall_mem_cons.mpr ⟨lower20,
List.forall_mem_cons.mpr ⟨lower21,
List.forall_mem_cons.mpr ⟨lower22,
List.forall_mem_cons.mpr ⟨lower23,
List.forall_mem_cons.mpr ⟨lower24,
List.forall_mem_cons.mpr ⟨lower25,
List.forall_mem_cons.mpr ⟨lower26,
List.forall_mem_cons.mpr ⟨lower27,
List.forall_mem_cons.mpr ⟨lower28,
List.forall_mem_cons.mpr ⟨lower29,
List.forall_mem_cons.mpr ⟨lower30,
List.forall_mem_cons.mpr ⟨lower31,
List.forall_mem_cons.mpr ⟨lower32,
List.forall_mem_cons.mpr ⟨lower33,
List.forall_mem_cons.mpr ⟨lower34,
List.forall_mem_cons.mpr ⟨lower35,
List.forall_mem_cons.mpr ⟨lower36,
List.forall_mem_cons.mpr ⟨lower37,
List.forall_mem_cons.mpr ⟨lower38,
List.forall_mem_cons.mpr ⟨lower39,
List.forall_mem_cons.mpr ⟨lower40,
List.forall_mem_cons.mpr ⟨lower41,
List.forall_mem_cons.mpr ⟨lower42,
List.forall_mem_cons.mpr ⟨lower43,
List.forall_mem_cons.mpr ⟨lower44,
List.forall_mem_cons.mpr ⟨lower45,
List.forall_mem_cons.mpr ⟨lower46,
List.forall_mem_cons.mpr ⟨lower47,
List.forall_mem_cons.mpr ⟨lower48,
List.forall_mem_cons.mpr ⟨lower49,
List.forall_mem_cons.mpr ⟨lower50,
List.forall_mem_cons.mpr ⟨lower51,
List.forall_mem_cons.mpr ⟨lower52,
List.forall_mem_cons.mpr ⟨lower53,
List.forall_mem_cons.mpr ⟨lower54,
List.forall_mem_cons.mpr ⟨lower55,
List.forall_mem_cons.mpr ⟨lower56,
List.forall_mem_cons.mpr ⟨lower57,
List.forall_mem_cons.mpr ⟨lower58,
List.forall_mem_cons.mpr ⟨lower59,
List.forall_mem_cons.mpr ⟨lower60,
(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded0 : oblongCount 1 ≤ 122 ∧ Child records 3983546286720 1 := by
  have fac : factorsValue factors0 = 1 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1) := factor_cover factors0 primes0 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper0.trans (by decide)),?_⟩
  exact child_of_checks (bits:=2) records factors0 runs0 (by decide) fac primes0
    upper0 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded1 : oblongCount 2 ≤ 122 ∧ Child records 3983546286720 2 := by
  have fac : factorsValue factors1 = 2 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2) := factor_cover factors1 primes1 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper1.trans (by decide)),?_⟩
  exact child_of_checks (bits:=2) records factors1 runs1 (by decide) fac primes1
    upper1 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded2 : oblongCount 6 ≤ 122 ∧ Child records 3983546286720 6 := by
  have fac : factorsValue factors2 = 6 := by decide +kernel
  have cover (d : ℕ) (hd : d∣6) := factor_cover factors2 primes2 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper2.trans (by decide)),?_⟩
  exact child_of_checks (bits:=3) records factors2 runs2 (by decide) fac primes2
    upper2 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded3 : oblongCount 12 ≤ 122 ∧ Child records 3983546286720 12 := by
  have fac : factorsValue factors3 = 12 := by decide +kernel
  have cover (d : ℕ) (hd : d∣12) := factor_cover factors3 primes3 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper3.trans (by decide)),?_⟩
  exact child_of_checks (bits:=4) records factors3 runs3 (by decide) fac primes3
    upper3 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded4 : oblongCount 60 ≤ 122 ∧ Child records 3983546286720 60 := by
  have fac : factorsValue factors4 = 60 := by decide +kernel
  have cover (d : ℕ) (hd : d∣60) := factor_cover factors4 primes4 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper4.trans (by decide)),?_⟩
  exact child_of_checks (bits:=6) records factors4 runs4 (by decide) fac primes4
    upper4 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded5 : oblongCount 180 ≤ 122 ∧ Child records 3983546286720 180 := by
  have fac : factorsValue factors5 = 180 := by decide +kernel
  have cover (d : ℕ) (hd : d∣180) := factor_cover factors5 primes5 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper5.trans (by decide)),?_⟩
  exact child_of_checks (bits:=8) records factors5 runs5 (by decide) fac primes5
    upper5 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded6 : oblongCount 360 ≤ 122 ∧ Child records 3983546286720 360 := by
  have fac : factorsValue factors6 = 360 := by decide +kernel
  have cover (d : ℕ) (hd : d∣360) := factor_cover factors6 primes6 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper6.trans (by decide)),?_⟩
  exact child_of_checks (bits:=9) records factors6 runs6 (by decide) fac primes6
    upper6 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded7 : oblongCount 420 ≤ 122 ∧ Child records 3983546286720 420 := by
  have fac : factorsValue factors7 = 420 := by decide +kernel
  have cover (d : ℕ) (hd : d∣420) := factor_cover factors7 primes7 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper7.trans (by decide)),?_⟩
  exact child_of_checks (bits:=9) records factors7 runs7 (by decide) fac primes7
    upper7 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded8 : oblongCount 840 ≤ 122 ∧ Child records 3983546286720 840 := by
  have fac : factorsValue factors8 = 840 := by decide +kernel
  have cover (d : ℕ) (hd : d∣840) := factor_cover factors8 primes8 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper8.trans (by decide)),?_⟩
  exact child_of_checks (bits:=10) records factors8 runs8 (by decide) fac primes8
    upper8 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded9 : oblongCount 1260 ≤ 122 ∧ Child records 3983546286720 1260 := by
  have fac : factorsValue factors9 = 1260 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1260) := factor_cover factors9 primes9 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper9.trans (by decide)),?_⟩
  exact child_of_checks (bits:=11) records factors9 runs9 (by decide) fac primes9
    upper9 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded10 : oblongCount 2520 ≤ 122 ∧ Child records 3983546286720 2520 := by
  have fac : factorsValue factors10 = 2520 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2520) := factor_cover factors10 primes10 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper10.trans (by decide)),?_⟩
  exact child_of_checks (bits:=12) records factors10 runs10 (by decide) fac primes10
    upper10 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded11 : oblongCount 5040 ≤ 122 ∧ Child records 3983546286720 5040 := by
  have fac : factorsValue factors11 = 5040 := by decide +kernel
  have cover (d : ℕ) (hd : d∣5040) := factor_cover factors11 primes11 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper11.trans (by decide)),?_⟩
  exact child_of_checks (bits:=13) records factors11 runs11 (by decide) fac primes11
    upper11 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded12 : oblongCount 13860 ≤ 122 ∧ Child records 3983546286720 13860 := by
  have fac : factorsValue factors12 = 13860 := by decide +kernel
  have cover (d : ℕ) (hd : d∣13860) := factor_cover factors12 primes12 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper12.trans (by decide)),?_⟩
  exact child_of_checks (bits:=14) records factors12 runs12 (by decide) fac primes12
    upper12 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded13 : oblongCount 27720 ≤ 122 ∧ Child records 3983546286720 27720 := by
  have fac : factorsValue factors13 = 27720 := by decide +kernel
  have cover (d : ℕ) (hd : d∣27720) := factor_cover factors13 primes13 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper13.trans (by decide)),?_⟩
  exact child_of_checks (bits:=15) records factors13 runs13 (by decide) fac primes13
    upper13 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded14 : oblongCount 55440 ≤ 122 ∧ Child records 3983546286720 55440 := by
  have fac : factorsValue factors14 = 55440 := by decide +kernel
  have cover (d : ℕ) (hd : d∣55440) := factor_cover factors14 primes14 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper14.trans (by decide)),?_⟩
  exact child_of_checks (bits:=16) records factors14 runs14 (by decide) fac primes14
    upper14 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded15 : oblongCount 83160 ≤ 122 ∧ Child records 3983546286720 83160 := by
  have fac : factorsValue factors15 = 83160 := by decide +kernel
  have cover (d : ℕ) (hd : d∣83160) := factor_cover factors15 primes15 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper15.trans (by decide)),?_⟩
  exact child_of_checks (bits:=17) records factors15 runs15 (by decide) fac primes15
    upper15 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded16 : oblongCount 166320 ≤ 122 ∧ Child records 3983546286720 166320 := by
  have fac : factorsValue factors16 = 166320 := by decide +kernel
  have cover (d : ℕ) (hd : d∣166320) := factor_cover factors16 primes16 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper16.trans (by decide)),?_⟩
  exact child_of_checks (bits:=18) records factors16 runs16 (by decide) fac primes16
    upper16 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded17 : oblongCount 277200 ≤ 122 ∧ Child records 3983546286720 277200 := by
  have fac : factorsValue factors17 = 277200 := by decide +kernel
  have cover (d : ℕ) (hd : d∣277200) := factor_cover factors17 primes17 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper17.trans (by decide)),?_⟩
  exact child_of_checks (bits:=19) records factors17 runs17 (by decide) fac primes17
    upper17 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded18 : oblongCount 360360 ≤ 122 ∧ Child records 3983546286720 360360 := by
  have fac : factorsValue factors18 = 360360 := by decide +kernel
  have cover (d : ℕ) (hd : d∣360360) := factor_cover factors18 primes18 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper18.trans (by decide)),?_⟩
  exact child_of_checks (bits:=19) records factors18 runs18 (by decide) fac primes18
    upper18 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded19 : oblongCount 720720 ≤ 122 ∧ Child records 3983546286720 720720 := by
  have fac : factorsValue factors19 = 720720 := by decide +kernel
  have cover (d : ℕ) (hd : d∣720720) := factor_cover factors19 primes19 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper19.trans (by decide)),?_⟩
  exact child_of_checks (bits:=20) records factors19 runs19 (by decide) fac primes19
    upper19 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded20 : oblongCount 1081080 ≤ 122 ∧ Child records 3983546286720 1081080 := by
  have fac : factorsValue factors20 = 1081080 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1081080) := factor_cover factors20 primes20 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper20.trans (by decide)),?_⟩
  exact child_of_checks (bits:=21) records factors20 runs20 (by decide) fac primes20
    upper20 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded21 : oblongCount 2162160 ≤ 122 ∧ Child records 3983546286720 2162160 := by
  have fac : factorsValue factors21 = 2162160 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2162160) := factor_cover factors21 primes21 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper21.trans (by decide)),?_⟩
  exact child_of_checks (bits:=21) records factors21 runs21 (by decide) fac primes21
    upper21 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded22 : oblongCount 2827440 ≤ 122 ∧ Child records 3983546286720 2827440 := by
  have fac : factorsValue factors22 = 2827440 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2827440) := factor_cover factors22 primes22 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper22.trans (by decide)),?_⟩
  exact child_of_checks (bits:=20) records factors22 runs22 (by decide) fac primes22
    upper22 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded23 : oblongCount 4324320 ≤ 122 ∧ Child records 3983546286720 4324320 := by
  have fac : factorsValue factors23 = 4324320 := by decide +kernel
  have cover (d : ℕ) (hd : d∣4324320) := factor_cover factors23 primes23 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper23.trans (by decide)),?_⟩
  exact child_of_checks (bits:=20) records factors23 runs23 (by decide) fac primes23
    upper23 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded24 : oblongCount 6126120 ≤ 122 ∧ Child records 3983546286720 6126120 := by
  have fac : factorsValue factors24 = 6126120 := by decide +kernel
  have cover (d : ℕ) (hd : d∣6126120) := factor_cover factors24 primes24 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper24.trans (by decide)),?_⟩
  exact child_of_checks (bits:=20) records factors24 runs24 (by decide) fac primes24
    upper24 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded25 : oblongCount 12252240 ≤ 122 ∧ Child records 3983546286720 12252240 := by
  have fac : factorsValue factors25 = 12252240 := by decide +kernel
  have cover (d : ℕ) (hd : d∣12252240) := factor_cover factors25 primes25 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper25.trans (by decide)),?_⟩
  exact child_of_checks (bits:=19) records factors25 runs25 (by decide) fac primes25
    upper25 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded26 : oblongCount 24504480 ≤ 122 ∧ Child records 3983546286720 24504480 := by
  have fac : factorsValue factors26 = 24504480 := by decide +kernel
  have cover (d : ℕ) (hd : d∣24504480) := factor_cover factors26 primes26 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper26.trans (by decide)),?_⟩
  exact child_of_checks (bits:=18) records factors26 runs26 (by decide) fac primes26
    upper26 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded27 : oblongCount 36756720 ≤ 122 ∧ Child records 3983546286720 36756720 := by
  have fac : factorsValue factors27 = 36756720 := by decide +kernel
  have cover (d : ℕ) (hd : d∣36756720) := factor_cover factors27 primes27 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper27.trans (by decide)),?_⟩
  exact child_of_checks (bits:=17) records factors27 runs27 (by decide) fac primes27
    upper27 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded28 : oblongCount 73513440 ≤ 122 ∧ Child records 3983546286720 73513440 := by
  have fac : factorsValue factors28 = 73513440 := by decide +kernel
  have cover (d : ℕ) (hd : d∣73513440) := factor_cover factors28 primes28 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper28.trans (by decide)),?_⟩
  exact child_of_checks (bits:=16) records factors28 runs28 (by decide) fac primes28
    upper28 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded29 : oblongCount 147026880 ≤ 122 ∧ Child records 3983546286720 147026880 := by
  have fac : factorsValue factors29 = 147026880 := by decide +kernel
  have cover (d : ℕ) (hd : d∣147026880) := factor_cover factors29 primes29 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper29.trans (by decide)),?_⟩
  exact child_of_checks (bits:=15) records factors29 runs29 (by decide) fac primes29
    upper29 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded30 : oblongCount 183783600 ≤ 122 ∧ Child records 3983546286720 183783600 := by
  have fac : factorsValue factors30 = 183783600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣183783600) := factor_cover factors30 primes30 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper30.trans (by decide)),?_⟩
  exact child_of_checks (bits:=15) records factors30 runs30 (by decide) fac primes30
    upper30 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded31 : oblongCount 232792560 ≤ 122 ∧ Child records 3983546286720 232792560 := by
  have fac : factorsValue factors31 = 232792560 := by decide +kernel
  have cover (d : ℕ) (hd : d∣232792560) := factor_cover factors31 primes31 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper31.trans (by decide)),?_⟩
  exact child_of_checks (bits:=15) records factors31 runs31 (by decide) fac primes31
    upper31 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded32 : oblongCount 367567200 ≤ 122 ∧ Child records 3983546286720 367567200 := by
  have fac : factorsValue factors32 = 367567200 := by decide +kernel
  have cover (d : ℕ) (hd : d∣367567200) := factor_cover factors32 primes32 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper32.trans (by decide)),?_⟩
  exact child_of_checks (bits:=14) records factors32 runs32 (by decide) fac primes32
    upper32 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded33 : oblongCount 465585120 ≤ 122 ∧ Child records 3983546286720 465585120 := by
  have fac : factorsValue factors33 = 465585120 := by decide +kernel
  have cover (d : ℕ) (hd : d∣465585120) := factor_cover factors33 primes33 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper33.trans (by decide)),?_⟩
  exact child_of_checks (bits:=14) records factors33 runs33 (by decide) fac primes33
    upper33 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded34 : oblongCount 698377680 ≤ 122 ∧ Child records 3983546286720 698377680 := by
  have fac : factorsValue factors34 = 698377680 := by decide +kernel
  have cover (d : ℕ) (hd : d∣698377680) := factor_cover factors34 primes34 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper34.trans (by decide)),?_⟩
  exact child_of_checks (bits:=13) records factors34 runs34 (by decide) fac primes34
    upper34 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded35 : oblongCount 1163962800 ≤ 122 ∧ Child records 3983546286720 1163962800 := by
  have fac : factorsValue factors35 = 1163962800 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1163962800) := factor_cover factors35 primes35 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper35.trans (by decide)),?_⟩
  exact child_of_checks (bits:=12) records factors35 runs35 (by decide) fac primes35
    upper35 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded36 : oblongCount 1396755360 ≤ 122 ∧ Child records 3983546286720 1396755360 := by
  have fac : factorsValue factors36 = 1396755360 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1396755360) := factor_cover factors36 primes36 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper36.trans (by decide)),?_⟩
  exact child_of_checks (bits:=12) records factors36 runs36 (by decide) fac primes36
    upper36 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded37 : oblongCount 2327925600 ≤ 122 ∧ Child records 3983546286720 2327925600 := by
  have fac : factorsValue factors37 = 2327925600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2327925600) := factor_cover factors37 primes37 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper37.trans (by decide)),?_⟩
  exact child_of_checks (bits:=11) records factors37 runs37 (by decide) fac primes37
    upper37 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded38 : oblongCount 3491888400 ≤ 122 ∧ Child records 3983546286720 3491888400 := by
  have fac : factorsValue factors38 = 3491888400 := by decide +kernel
  have cover (d : ℕ) (hd : d∣3491888400) := factor_cover factors38 primes38 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper38.trans (by decide)),?_⟩
  exact child_of_checks (bits:=11) records factors38 runs38 (by decide) fac primes38
    upper38 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded39 : oblongCount 5354228880 ≤ 122 ∧ Child records 3983546286720 5354228880 := by
  have fac : factorsValue factors39 = 5354228880 := by decide +kernel
  have cover (d : ℕ) (hd : d∣5354228880) := factor_cover factors39 primes39 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper39.trans (by decide)),?_⟩
  exact child_of_checks (bits:=10) records factors39 runs39 (by decide) fac primes39
    upper39 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded40 : oblongCount 6983776800 ≤ 122 ∧ Child records 3983546286720 6983776800 := by
  have fac : factorsValue factors40 = 6983776800 := by decide +kernel
  have cover (d : ℕ) (hd : d∣6983776800) := factor_cover factors40 primes40 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper40.trans (by decide)),?_⟩
  exact child_of_checks (bits:=10) records factors40 runs40 (by decide) fac primes40
    upper40 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded41 : oblongCount 10708457760 ≤ 122 ∧ Child records 3983546286720 10708457760 := by
  have fac : factorsValue factors41 = 10708457760 := by decide +kernel
  have cover (d : ℕ) (hd : d∣10708457760) := factor_cover factors41 primes41 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper41.trans (by decide)),?_⟩
  exact child_of_checks (bits:=9) records factors41 runs41 (by decide) fac primes41
    upper41 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded42 : oblongCount 13967553600 ≤ 122 ∧ Child records 3983546286720 13967553600 := by
  have fac : factorsValue factors42 = 13967553600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣13967553600) := factor_cover factors42 primes42 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper42.trans (by decide)),?_⟩
  exact child_of_checks (bits:=9) records factors42 runs42 (by decide) fac primes42
    upper42 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded43 : oblongCount 16062686640 ≤ 122 ∧ Child records 3983546286720 16062686640 := by
  have fac : factorsValue factors43 = 16062686640 := by decide +kernel
  have cover (d : ℕ) (hd : d∣16062686640) := factor_cover factors43 primes43 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper43.trans (by decide)),?_⟩
  exact child_of_checks (bits:=8) records factors43 runs43 (by decide) fac primes43
    upper43 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded44 : oblongCount 26771144400 ≤ 122 ∧ Child records 3983546286720 26771144400 := by
  have fac : factorsValue factors44 = 26771144400 := by decide +kernel
  have cover (d : ℕ) (hd : d∣26771144400) := factor_cover factors44 primes44 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper44.trans (by decide)),?_⟩
  exact child_of_checks (bits:=8) records factors44 runs44 (by decide) fac primes44
    upper44 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded45 : oblongCount 32125373280 ≤ 122 ∧ Child records 3983546286720 32125373280 := by
  have fac : factorsValue factors45 = 32125373280 := by decide +kernel
  have cover (d : ℕ) (hd : d∣32125373280) := factor_cover factors45 primes45 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper45.trans (by decide)),?_⟩
  exact child_of_checks (bits:=7) records factors45 runs45 (by decide) fac primes45
    upper45 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded46 : oblongCount 53542288800 ≤ 122 ∧ Child records 3983546286720 53542288800 := by
  have fac : factorsValue factors46 = 53542288800 := by decide +kernel
  have cover (d : ℕ) (hd : d∣53542288800) := factor_cover factors46 primes46 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper46.trans (by decide)),?_⟩
  exact child_of_checks (bits:=7) records factors46 runs46 (by decide) fac primes46
    upper46 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded47 : oblongCount 64250746560 ≤ 122 ∧ Child records 3983546286720 64250746560 := by
  have fac : factorsValue factors47 = 64250746560 := by decide +kernel
  have cover (d : ℕ) (hd : d∣64250746560) := factor_cover factors47 primes47 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper47.trans (by decide)),?_⟩
  exact child_of_checks (bits:=6) records factors47 runs47 (by decide) fac primes47
    upper47 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded48 : oblongCount 80313433200 ≤ 122 ∧ Child records 3983546286720 80313433200 := by
  have fac : factorsValue factors48 = 80313433200 := by decide +kernel
  have cover (d : ℕ) (hd : d∣80313433200) := factor_cover factors48 primes48 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper48.trans (by decide)),?_⟩
  exact child_of_checks (bits:=6) records factors48 runs48 (by decide) fac primes48
    upper48 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded49 : oblongCount 107084577600 ≤ 122 ∧ Child records 3983546286720 107084577600 := by
  have fac : factorsValue factors49 = 107084577600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣107084577600) := factor_cover factors49 primes49 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper49.trans (by decide)),?_⟩
  exact child_of_checks (bits:=6) records factors49 runs49 (by decide) fac primes49
    upper49 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded50 : oblongCount 160626866400 ≤ 122 ∧ Child records 3983546286720 160626866400 := by
  have fac : factorsValue factors50 = 160626866400 := by decide +kernel
  have cover (d : ℕ) (hd : d∣160626866400) := factor_cover factors50 primes50 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper50.trans (by decide)),?_⟩
  exact child_of_checks (bits:=5) records factors50 runs50 (by decide) fac primes50
    upper50 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded51 : oblongCount 321253732800 ≤ 122 ∧ Child records 3983546286720 321253732800 := by
  have fac : factorsValue factors51 = 321253732800 := by decide +kernel
  have cover (d : ℕ) (hd : d∣321253732800) := factor_cover factors51 primes51 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper51.trans (by decide)),?_⟩
  exact child_of_checks (bits:=4) records factors51 runs51 (by decide) fac primes51
    upper51 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded52 : oblongCount 481880599200 ≤ 122 ∧ Child records 3983546286720 481880599200 := by
  have fac : factorsValue factors52 = 481880599200 := by decide +kernel
  have cover (d : ℕ) (hd : d∣481880599200) := factor_cover factors52 primes52 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper52.trans (by decide)),?_⟩
  exact child_of_checks (bits:=4) records factors52 runs52 (by decide) fac primes52
    upper52 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded53 : oblongCount 642507465600 ≤ 122 ∧ Child records 3983546286720 642507465600 := by
  have fac : factorsValue factors53 = 642507465600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣642507465600) := factor_cover factors53 primes53 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper53.trans (by decide)),?_⟩
  exact child_of_checks (bits:=3) records factors53 runs53 (by decide) fac primes53
    upper53 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded54 : oblongCount 931635825120 ≤ 122 ∧ Child records 3983546286720 931635825120 := by
  have fac : factorsValue factors54 = 931635825120 := by decide +kernel
  have cover (d : ℕ) (hd : d∣931635825120) := factor_cover factors54 primes54 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper54.trans (by decide)),?_⟩
  exact child_of_checks (bits:=3) records factors54 runs54 (by decide) fac primes54
    upper54 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded55 : oblongCount 963761198400 ≤ 122 ∧ Child records 3983546286720 963761198400 := by
  have fac : factorsValue factors55 = 963761198400 := by decide +kernel
  have cover (d : ℕ) (hd : d∣963761198400) := factor_cover factors55 primes55 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper55.trans (by decide)),?_⟩
  exact child_of_checks (bits:=3) records factors55 runs55 (by decide) fac primes55
    upper55 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded56 : oblongCount 1552726375200 ≤ 122 ∧ Child records 3983546286720 1552726375200 := by
  have fac : factorsValue factors56 = 1552726375200 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1552726375200) := factor_cover factors56 primes56 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper56.trans (by decide)),?_⟩
  exact child_of_checks (bits:=2) records factors56 runs56 (by decide) fac primes56
    upper56 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded57 : oblongCount 1863271650240 ≤ 122 ∧ Child records 3983546286720 1863271650240 := by
  have fac : factorsValue factors57 = 1863271650240 := by decide +kernel
  have cover (d : ℕ) (hd : d∣1863271650240) := factor_cover factors57 primes57 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper57.trans (by decide)),?_⟩
  exact child_of_checks (bits:=2) records factors57 runs57 (by decide) fac primes57
    upper57 (by decide +kernel) (by decide +kernel) benchmarks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded58 : oblongCount 2248776129600 ≤ 122 ∧ Child records 3983546286720 2248776129600 := by
  have fac : factorsValue factors58 = 2248776129600 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2248776129600) := factor_cover factors58 primes58 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper58.trans (by decide)),?_⟩
  intro p pp lim
  have := Nat.mul_le_mul_left 2248776129600 pp.two_le
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded59 : oblongCount 2329089562800 ≤ 122 ∧ Child records 3983546286720 2329089562800 := by
  have fac : factorsValue factors59 = 2329089562800 := by decide +kernel
  have cover (d : ℕ) (hd : d∣2329089562800) := factor_cover factors59 primes59 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper59.trans (by decide)),?_⟩
  intro p pp lim
  have := Nat.mul_le_mul_left 2329089562800 pp.two_le
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded60 : oblongCount 3105452750400 ≤ 122 ∧ Child records 3983546286720 3105452750400 := by
  have fac : factorsValue factors60 = 3105452750400 := by decide +kernel
  have cover (d : ℕ) (hd : d∣3105452750400) := factor_cover factors60 primes60 d (fac.symm ▸ hd)
  refine ⟨(score_upper (by decide) _ cover).trans (upper60.trans (by decide)),?_⟩
  intro p pp lim
  have := Nat.mul_le_mul_left 3105452750400 pp.two_le
  omega
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem bounded : ∀ b∈records, oblongCount b.1 ≤ 122 ∧ Child records 3983546286720 b.1 :=
List.forall_mem_cons.mpr ⟨bounded0,
List.forall_mem_cons.mpr ⟨bounded1,
List.forall_mem_cons.mpr ⟨bounded2,
List.forall_mem_cons.mpr ⟨bounded3,
List.forall_mem_cons.mpr ⟨bounded4,
List.forall_mem_cons.mpr ⟨bounded5,
List.forall_mem_cons.mpr ⟨bounded6,
List.forall_mem_cons.mpr ⟨bounded7,
List.forall_mem_cons.mpr ⟨bounded8,
List.forall_mem_cons.mpr ⟨bounded9,
List.forall_mem_cons.mpr ⟨bounded10,
List.forall_mem_cons.mpr ⟨bounded11,
List.forall_mem_cons.mpr ⟨bounded12,
List.forall_mem_cons.mpr ⟨bounded13,
List.forall_mem_cons.mpr ⟨bounded14,
List.forall_mem_cons.mpr ⟨bounded15,
List.forall_mem_cons.mpr ⟨bounded16,
List.forall_mem_cons.mpr ⟨bounded17,
List.forall_mem_cons.mpr ⟨bounded18,
List.forall_mem_cons.mpr ⟨bounded19,
List.forall_mem_cons.mpr ⟨bounded20,
List.forall_mem_cons.mpr ⟨bounded21,
List.forall_mem_cons.mpr ⟨bounded22,
List.forall_mem_cons.mpr ⟨bounded23,
List.forall_mem_cons.mpr ⟨bounded24,
List.forall_mem_cons.mpr ⟨bounded25,
List.forall_mem_cons.mpr ⟨bounded26,
List.forall_mem_cons.mpr ⟨bounded27,
List.forall_mem_cons.mpr ⟨bounded28,
List.forall_mem_cons.mpr ⟨bounded29,
List.forall_mem_cons.mpr ⟨bounded30,
List.forall_mem_cons.mpr ⟨bounded31,
List.forall_mem_cons.mpr ⟨bounded32,
List.forall_mem_cons.mpr ⟨bounded33,
List.forall_mem_cons.mpr ⟨bounded34,
List.forall_mem_cons.mpr ⟨bounded35,
List.forall_mem_cons.mpr ⟨bounded36,
List.forall_mem_cons.mpr ⟨bounded37,
List.forall_mem_cons.mpr ⟨bounded38,
List.forall_mem_cons.mpr ⟨bounded39,
List.forall_mem_cons.mpr ⟨bounded40,
List.forall_mem_cons.mpr ⟨bounded41,
List.forall_mem_cons.mpr ⟨bounded42,
List.forall_mem_cons.mpr ⟨bounded43,
List.forall_mem_cons.mpr ⟨bounded44,
List.forall_mem_cons.mpr ⟨bounded45,
List.forall_mem_cons.mpr ⟨bounded46,
List.forall_mem_cons.mpr ⟨bounded47,
List.forall_mem_cons.mpr ⟨bounded48,
List.forall_mem_cons.mpr ⟨bounded49,
List.forall_mem_cons.mpr ⟨bounded50,
List.forall_mem_cons.mpr ⟨bounded51,
List.forall_mem_cons.mpr ⟨bounded52,
List.forall_mem_cons.mpr ⟨bounded53,
List.forall_mem_cons.mpr ⟨bounded54,
List.forall_mem_cons.mpr ⟨bounded55,
List.forall_mem_cons.mpr ⟨bounded56,
List.forall_mem_cons.mpr ⟨bounded57,
List.forall_mem_cons.mpr ⟨bounded58,
List.forall_mem_cons.mpr ⟨bounded59,
List.forall_mem_cons.mpr ⟨bounded60,
(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def witnessHits : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 44, 45, 51, 54, 55, 56, 62, 63, 64, 65, 68, 69, 76, 77, 84, 90, 91, 92, 95, 104, 114, 119, 132, 135, 143, 152, 153, 154, 155, 160, 170, 186, 189, 207, 208, 209, 216, 220, 230, 247, 252, 272, 279, 285, 322, 340, 341, 351, 384, 390, 455, 459, 494, 495, 527, 560, 594, 620, 713, 714, 759, 805, 836, 896, 935, 1104, 1196, 1287, 1364, 1495, 1728, 1767, 2015, 2079, 2184, 2431, 2736, 2944, 3059, 3519, 4185, 4991, 5642, 5796, 5984, 7904, 10880, 11780, 11934, 21735]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem refuted : ¬ (type_of% @OMA.S_oeis_a195307.main) := by
  apply finish records (by decide : 0 < 3983546286720) ⟨0,by decide +kernel⟩ bounded
  exact score_lower (by decide) witnessHits (by decide +kernel) (by decide +kernel)

end OblongCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195307.main) := OblongCertificate.refuted

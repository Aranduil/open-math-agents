-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2610_37351_R1

/-!
# Unconditional inclusion `conjSpace ≤ edsKernel` (Conjecture 4.14, arXiv:2610.37351)

`<1>_* + rho^{-1}(<1>_sh) ≤ <1, I_EDS>` across all weights.

1. `stuffle` is commutative, so `1 * a` lies in `<1, I_EDS>`.
2. `gammaWord` is a bijection from `StWord` onto the words that are empty or start with `1`, and sends
   word length to depth (the number of letters `1`).
3. `rhoWord w - gammaWord w` only involves words of depth `< w.length`. Hence `rho` is injective and
   onto the span of the words starting with `1` (Lemma 4.9 of the paper).
4. For `u` in that span choose `rho w = u` and `rho y = shuffle shOne u`. Then `1 * w - y` and `1 * w`
   lie in `<1, I_EDS>`, so `y` does too.
-/

section

open OMA.S_arxiv_2610_37351

private lemma stuffleWord_comm : ∀ u v : StWord, stuffleWord u v = stuffleWord v u
  | [], v | v, [] => by cases v <;> simp [stuffleWord]
  | a :: u, b :: v => by
    rw [stuffleWord, stuffleWord, stuffleWord_comm u (b :: v), stuffleWord_comm (a :: u) v,
      stuffleWord_comm u v, add_comm a b, add_comm (consL a _)]
termination_by u v => u.length + v.length

private lemma stuffle_stOne_mem (a : StWord →₀ ℚ) : stuffle stOne a ∈ edsKernel :=
  Submodule.subset_span ⟨a, stOne, Or.inl rfl, by
    unfold stuffle bilin
    rw [Finsupp.sum_comm]
    exact Finsupp.sum_congr fun _ _ => Finsupp.sum_congr fun _ _ => by rw [mul_comm, stuffleWord_comm]⟩

private abbrev IsShWord (s : ShWord) : Prop :=
  s = [] ∨ s.head? = some 1

/-- Combinations of words that are empty or start with `1`, of depth less than `n`. -/
private abbrev shBelow (n : ℕ) : Submodule ℚ (ShWord →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {s | IsShWord s ∧ s.count 1 < n}

private lemma single_mem_shBelow {s : ShWord} {n : ℕ} (hs : IsShWord s) (h : s.count 1 < n) :
    Finsupp.single s 1 ∈ shBelow n :=
  Finsupp.single_mem_supported ℚ 1 ⟨hs, h⟩

private lemma shuffleWord_spec : ∀ u v : ShWord, ∀ s ∈ (shuffleWord u v).support,
    s.count 1 = u.count 1 + v.count 1 ∧ (IsShWord u → IsShWord v → IsShWord s)
  | [], v, s, h => by simp_all [shuffleWord]
  | a :: u, [], s, h => by simp_all [shuffleWord]
  | a :: u, b :: v, s, h => by
    classical
    rw [shuffleWord] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h <;>
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h) <;>
    have := (shuffleWord_spec _ _ t ht).1 <;>
    simp_all [IsShWord, List.count_cons] <;> omega
termination_by u v => u.length + v.length

private lemma shuffle_mem_shBelow {a b c : ℕ} {x y : ShWord →₀ ℚ} (hx : x ∈ shBelow a)
    (hy : y ∈ shBelow b) (h : a + b ≤ c + 1) : shuffle x y ∈ shBelow c :=
  sum_mem fun u hu => sum_mem fun v hv => Submodule.smul_mem _ _ fun s hs =>
    have hs := shuffleWord_spec u v s hs
    ⟨hs.2 (hx hu).1 (hy hv).1, by have := (hx hu).2; have := (hy hv).2; omega⟩

private lemma powCoeff_mem_shBelow : ∀ n k, powCoeff n k ∈ shBelow (k / 2 + 1)
  | 0, k => by
    rw [powCoeff]
    split_ifs
    exacts [single_mem_shBelow (Or.inl rfl) (Nat.succ_pos _), zero_mem _]
  | n + 1, k => by
    rw [powCoeff]
    refine sum_mem fun m hm => Submodule.smul_mem _ _ <| shuffle_mem_shBelow (a := 2)
      (single_mem_shBelow (Or.inr rfl) (by simp [oneZeros, List.count_replicate]))
      (powCoeff_mem_shBelow n (k - m)) ?_
    rw [Finset.mem_Ico] at hm
    omega

private lemma gammaWord_count (w : StWord) : (gammaWord w).count 1 = w.length := by
  induction w <;> simp_all [gammaWord, List.count_replicate]

private lemma gammaWord_isSh : ∀ w, IsShWord (gammaWord w)
  | [] => Or.inl rfl
  | _ :: _ => Or.inr rfl

private lemma gammaWord_surj (s : ShWord) : ∃ n w, List.replicate n 0 ++ gammaWord w = s := by
  induction s with
  | nil => exact ⟨0, [], rfl⟩
  | cons a s ih =>
    obtain ⟨n, w, rfl⟩ := ih
    fin_cases a
    exacts [⟨n + 1, w, rfl⟩, ⟨0, n.succPNat :: w, rfl⟩]

private lemma gammaWord_inj : ∀ (u v : StWord) (m n : ℕ),
    List.replicate m (0 : Fin 2) ++ gammaWord u = List.replicate n 0 ++ gammaWord v → u = v ∧ m = n
  | u, v, m + 1, n + 1, h => by
    obtain ⟨rfl, rfl⟩ := gammaWord_inj u v m n (List.cons.inj h).2
    exact ⟨rfl, rfl⟩
  | i :: u, j :: v, 0, 0, h => by
    obtain ⟨rfl, hij⟩ := gammaWord_inj u v _ _ (List.cons.inj h).2
    rw [PNat.natPred_injective hij]
    exact ⟨rfl, rfl⟩
  | [], [], 0, 0, _ => ⟨rfl, rfl⟩
  | [], _ :: _, 0, 0, h | _ :: _, [], 0, 0, h => nomatch h
  | u, _, 0, _ + 1, h => by cases u <;> cases h
  | _, v, _ + 1, 0, h => by cases v <;> cases h
termination_by u _ m => (u.length, m)

private lemma rhoWord_sub_mem_shBelow (w : StWord) :
    rhoWord w - Finsupp.single (gammaWord w) 1 ∈ shBelow w.length := by
  rw [rhoWord, Finset.sum_range_succ', add_sub_assoc]
  refine add_mem (sum_mem fun k hk => ?_) ?_
  · split_ifs
    · rw [Finset.mem_range] at hk
      exact shuffle_mem_shBelow (sum_mem fun n _ => Submodule.smul_mem _ _ (powCoeff_mem_shBelow n _))
        (single_mem_shBelow (gammaWord_isSh _)
          (Nat.lt_succ_of_le ((gammaWord_count _).trans_le (List.length_take_le _ _)))) (by omega)
    · exact zero_mem _
  · simp [lam, powCoeff, shuffle, bilin, shuffleWord, Finsupp.sum_single_index]

private lemma shBelow_le_range (n : ℕ) : shBelow n ≤ LinearMap.range rho := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [shBelow, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, hn⟩, rfl⟩
    obtain ⟨_ | m, w, rfl⟩ := gammaWord_surj s
    · simp [gammaWord_count] at hn
      simpa [rho] using sub_mem (LinearMap.mem_range_self rho (Finsupp.single w 1))
        (ih _ hn (rhoWord_sub_mem_shBelow w))
    · simp [IsShWord, List.replicate_succ] at hs

private lemma rho_injective : Function.Injective rho := by
  refine (injective_iff_map_eq_zero rho).mpr fun x hx => by_contra fun h => ?_
  obtain ⟨w, hw, hmax⟩ := x.support.exists_max_image List.length (Finsupp.support_nonempty_iff.mpr h)
  refine Finsupp.mem_support_iff.mp hw ?_
  have key : rho x (gammaWord w) = x w := by
    rw [rho, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    conv_rhs => rw [← x.sum_single, Finsupp.sum_apply]
    refine Finsupp.sum_congr fun v hv => ?_
    have h0 : (rhoWord v - Finsupp.single (gammaWord v) 1 : ShWord →₀ ℚ) (gammaWord w) = 0 :=
      Finsupp.notMem_support_iff.mp fun h => by
        have := (rhoWord_sub_mem_shBelow v h).2
        rw [gammaWord_count] at this
        exact not_lt.mpr (hmax v hv) this
    rw [Finsupp.sub_apply, sub_eq_zero] at h0
    have inj : gammaWord v = gammaWord w ↔ v = w :=
      ⟨fun h => (gammaWord_inj v w 0 0 h).1, congrArg gammaWord⟩
    simp [h0, Finsupp.single_apply, inj]
  rw [← key, hx]
  rfl

theorem OMA.solution : OMA.R_arxiv_2610_37351_R1.H1 :=
  sup_le (Submodule.span_le.mpr fun _ ⟨a, h⟩ => h ▸ stuffle_stOne_mem a) fun x hx => by
    obtain ⟨y, hy, h⟩ : rho x ∈ Submodule.map rho edsKernel := by
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ : ∃ n, u ∈ shBelow n :=
        ⟨_, fun s hs => ⟨hu s hs, Nat.lt_succ_of_le (Finset.le_sup (f := List.count 1) hs)⟩⟩
      obtain ⟨w, hw⟩ := shBelow_le_range _ hn
      obtain ⟨y, hy⟩ : shuffle shOne u ∈ LinearMap.range rho :=
        shBelow_le_range (n + 1) (shuffle_mem_shBelow (a := 2)
          (single_mem_shBelow (Or.inr rfl) (by decide)) hn (by omega))
      have hstOne : rho stOne = shOne := by
        simp [rho, stOne, shOne, rhoWord, Finset.sum_range_succ, lam, powCoeff, shuffle, bilin,
          shuffleWord, Finsupp.sum_single_index, gammaWord]
      have hgen : stuffle stOne w - y ∈ edsKernel :=
        Submodule.subset_span ⟨Finsupp.single [] 1, _,
          Or.inr ⟨stOne, w, y, by rw [hy, hw, hstOne], rfl⟩,
          by simp [stuffle, bilin, stuffleWord, Finsupp.sum_single_index]⟩
      exact ⟨y, by simpa using sub_mem (stuffle_stOne_mem w) hgen, hy⟩
    exact rho_injective h ▸ hy

end

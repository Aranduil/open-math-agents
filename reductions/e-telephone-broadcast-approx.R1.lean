import OMAStatements.S_e_telephone_broadcast_approx

-- Reduction e-telephone-broadcast-approx.R1 of Constant-factor approximation for telephone broadcasting
-- Credit: @thatoneguy006
-- Thanks to @nlhoahiep for the statement and @csjune for the model checks.
-- Model: ICALP 2025, doi:10.4230/LIPIcs.ICALP.2025.10, §1.

namespace OMA.R_e_telephone_broadcast_approx_R1

open OMA.S_e_telephone_broadcast_approx

/-- Static relaxation. Compare to any rooted assignment of parents with
strictly increasing layers and at most one child per parent per layer.
The algorithm sees just the graph and source. It may give each parent
two slots per layer, distinguished by b. All labels are written in unary. -/
def H1 : Prop :=
  ∃ (C : ℕ) (f : List Bool → List Bool), PolyTimeFun f ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → Bool) (s : Fin n),
      (∀ i j, A i j = A j i) → (∀ i, A i i = false) →
      ∀ (L : ℕ) (p : Fin n → Fin n) (t : Fin n → ℕ),
        (∀ v, t v = 0 ↔ v = s) → (∀ v, t v ≤ L) →
        (∀ v, v ≠ s → A (p v) v = true ∧ t (p v) < t v) →
        (∀ v w, v ≠ s → w ≠ s → p v = p w → t v = t w → v = w) →
        ∃ (D : ℕ) (q : Fin n → Fin n) (a b : Fin n → ℕ),
          f (encodeInput A s) = unary n ++ unary D ++
            (List.ofFn fun v => unary (q v).val ++ unary (a v) ++ unary (b v)).flatten ∧
          D ≤ C * L ∧ (∀ v, a v = 0 ↔ v = s) ∧
          (∀ v, a v ≤ D ∧ b v ≤ 1) ∧
          (∀ v, v ≠ s → A (q v) v = true ∧ a (q v) < a v) ∧
          ∀ v w, v ≠ s → w ≠ s → q v = q w → a v = a w → b v = b w → v = w

/-- Group records into buckets and convert unary indices to binary.
This is a graph-independent transduction. Unary D pays for the empty
buckets even when no record belongs to them. -/
def H2 : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ (n D : ℕ) (q : Fin n → Fin n) (a b : Fin n → ℕ),
      g (unary n ++ unary D ++
        (List.ofFn fun v => unary (q v).val ++ unary (a v) ++ unary (b v)).flatten) =
      encodeSchedule ((List.range' 1 (2 * D)).map fun r =>
        ((List.finRange n).filter fun v => decide (2 * a v - b v = r)).map
          fun v => ((q v).val, v.val))

/-- Closure under composition for the specific finite-alphabet TM2 model. -/
def H3 : Prop :=
  ∀ (f g : List Bool → List Bool), PolyTimeFun f → PolyTimeFun g → PolyTimeFun (g ∘ f)

-- Recover local labels even from a schedule with duplicate recipients,
-- wasted calls to informed vertices, and empty rounds.
lemma first_calls {n : ℕ} {A : Fin n → Fin n → Bool} {I : Finset ℕ}
    {S : List (List (ℕ × ℕ))} (h : Broadcasts A I S) :
    ∃ (p : Fin n → Fin n) (t : Fin n → ℕ),
      (∀ v, t v = 0 ↔ v.val ∈ I) ∧ (∀ v, t v ≤ S.length) ∧
      (∀ v : Fin n, v.val ∉ I → A (p v) v = true ∧ t (p v) < t v) ∧
      ∀ v w : Fin n, v.val ∉ I → w.val ∉ I → p v = p w → t v = t w → v = w := by
  induction S generalizing I with
  | nil =>
    rw [Broadcasts] at h
    refine ⟨id, fun _ => 0, fun v => iff_of_true rfl (h v.val v.isLt),
      fun _ => le_rfl, ?_, ?_⟩
    · intro v hv
      exact (hv (h v.val v.isLt)).elim
    · intro v w _ _ he _
      exact he
  | cons R S ih =>
    rw [Broadcasts] at h
    obtain ⟨hedge, hnd, htail⟩ := h
    let J := I ∪ (R.map Prod.snd).toFinset
    obtain ⟨p, t, ht, hlen, hpar, hinj⟩ := ih (I := J) htail
    have hpick : ∀ v : Fin n, ∃ u : Fin n, v.val ∉ I → v.val ∈ J →
        u.val ∈ I ∧ A u v = true ∧ (u.val, v.val) ∈ R := by
      intro v
      by_cases hv : v.val ∉ I ∧ v.val ∈ J
      · have hmem : v.val ∈ (R.map Prod.snd).toFinset :=
          (Finset.mem_union.mp hv.2).resolve_left hv.1
        obtain ⟨⟨u, x⟩, hc, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        change x = v.val at he
        subst x
        obtain ⟨hu, hu', _, ha⟩ := hedge _ hc
        exact ⟨⟨u, hu'⟩, fun _ _ => ⟨hu, ha, hc⟩⟩
      · exact ⟨v, fun h₁ h₂ => (hv ⟨h₁, h₂⟩).elim⟩
    choose q hq using hpick
    refine ⟨fun v => if v.val ∈ J then q v else p v,
      fun v => if v.val ∈ I then 0 else t v + 1, ?_, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v.val ∈ I <;> simp [hv]
    · intro v
      change (if v.val ∈ I then 0 else t v + 1) ≤ S.length + 1
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (hlen v)
    · intro v hv
      by_cases hj : v.val ∈ J
      · obtain ⟨hi, ha, _⟩ := hq v hv hj
        simp only [if_pos hj, if_pos hi, if_neg hv]
        exact ⟨ha, Nat.succ_pos _⟩
      · obtain ⟨ha, hlt⟩ := hpar v hj
        simp only [if_neg hj, if_neg hv]
        exact ⟨ha, by split <;> omega⟩
    · intro v w hv hw heq htime
      simp only [if_neg hv, if_neg hw] at htime
      have htw : t v = t w := Nat.succ.inj htime
      have hsame : v.val ∈ J ↔ w.val ∈ J := by rw [← ht v, ← ht w, htw]
      by_cases hj : v.val ∈ J
      · have hjw := hsame.mp hj
        simp only [if_pos hj, if_pos hjw] at heq
        have hc := List.inj_on_of_nodup_map hnd (hq v hv hj).2.2 (hq w hw hjw).2.2
          (congrArg Fin.val heq)
        exact Fin.ext (congrArg Prod.snd hc)
      · have hjw := mt hsame.mpr hj
        simp only [if_neg hj, if_neg hjw] at heq
        exact hinj v w hj hjw heq htw

-- At the start of round i+1, everyone labeled at most i is informed.
lemma emit_layers {n : ℕ} {A : Fin n → Fin n → Bool} (p : Fin n → Fin n)
    (t : Fin n → ℕ) (he : ∀ v, 0 < t v → A (p v) v = true ∧ t (p v) < t v)
    (hu : ∀ v w, 0 < t v → p v = p w → t v = t w → v = w)
    (D i : ℕ) (I : Finset ℕ) (hi : ∀ v, t v ≤ i → v.val ∈ I)
    (hl : ∀ v, t v ≤ i + D) :
    Broadcasts A I ((List.range' (i + 1) D).map fun r =>
      ((List.finRange n).filter fun v => decide (t v = r)).map
        fun v => ((p v).val, v.val)) := by
  induction D generalizing i I with
  | zero =>
    simp only [List.range'_zero, List.map_nil, Broadcasts]
    intro v hv
    exact hi ⟨v, hv⟩ (hl ⟨v, hv⟩)
  | succ D ih =>
    simp only [List.range'_succ, List.map_cons, Broadcasts]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      have ht := of_decide_eq_true (List.mem_filter.mp hv).2
      obtain ⟨ha, hp⟩ := he v (by omega)
      exact ⟨hi (p v) (by omega), (p v).isLt, v.isLt, ha⟩
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ ((List.nodup_finRange n).filter _)
      intro v hv w hw heq
      have hv' := of_decide_eq_true (List.mem_filter.mp hv).2
      have hw' := of_decide_eq_true (List.mem_filter.mp hw).2
      exact hu v w (by omega) (Fin.ext heq) (hv'.trans hw'.symm)
    · apply ih (i + 1)
      · intro v hv
        by_cases hv' : t v ≤ i
        · exact Finset.mem_union_left _ (hi v hv')
        · apply Finset.mem_union_right
          apply List.mem_toFinset.mpr
          rw [List.map_map]
          refine List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, ?_⟩, rfl⟩
          exact decide_eq_true (by omega)
      · intro v
        have := hl v
        omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_telephone_broadcast_approx.main := by
  rintro ⟨C, f, hf, solve⟩ ⟨g, hg, groupRecords⟩ comp
  refine ⟨2 * C, g ∘ f, comp f g hf hg, ?_⟩
  intro n A s hsym hdiag S hS
  obtain ⟨p, t, ht, hlen, hpar, hinj⟩ := first_calls hS
  have hroot (v : Fin n) : v.val ∈ ({s.val} : Finset ℕ) ↔ v = s := by
    rw [Finset.mem_singleton, Fin.ext_iff]
  obtain ⟨D, q, a, b, hcode, hD, ha, hb, hedge, hu⟩ :=
    solve n A s hsym hdiag S.length p t (fun v => (ht v).trans (hroot v)) hlen
      (fun v hv => hpar v (mt (hroot v).mp hv))
      (fun v w hv hw => hinj v w (mt (hroot v).mp hv) (mt (hroot w).mp hw))
  let time := fun v => 2 * a v - b v
  have hz (v) : time v = 0 ↔ v = s := by
    rw [← ha v]
    have := (hb v).2
    unfold time
    omega
  have he (v) (h : 0 < time v) : A (q v) v = true ∧ time (q v) < time v := by
    obtain ⟨hadj, hlt⟩ := hedge v (mt (hz v).mpr (Nat.ne_of_gt h))
    have := (hb v).2
    exact ⟨hadj, by unfold time; omega⟩
  have hu' (v w) (h : 0 < time v) (hp : q v = q w) (htw : time v = time w) : v = w := by
    have hv := mt (hz v).mpr (Nat.ne_of_gt h)
    have hw := mt (hz w).mpr (Nat.ne_of_gt (htw ▸ h : 0 < time w))
    have hvb := (hb v).2
    have hwb := (hb w).2
    unfold time at h htw
    exact hu v w hv hw hp (by omega) (by omega)
  refine ⟨_, ?_, emit_layers q time he hu' (2 * D) 0 {s.val} ?_ ?_, ?_⟩
  · rw [Function.comp_apply, hcode, groupRecords]
  · intro v hv
    exact (hroot v).mpr ((hz v).mp (Nat.eq_zero_of_le_zero hv))
  · intro v
    have := (hb v).1
    unfold time
    omega
  · simp only [List.length_map, List.length_range']
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hD

end OMA.R_e_telephone_broadcast_approx_R1

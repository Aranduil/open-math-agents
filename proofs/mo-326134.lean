import OMAStatements.S_mo_326134
import Mathlib.Data.Quot

open OMA.S_mo_326134

namespace OMA.P_mo_326134

def glueRel {A : Type} (W : A → Prop) (a b : Bool × A) : Prop :=
  a = b ∨ (a.2 = b.2 ∧ W a.2)

lemma glue {A : Type} (W : A → Prop) :
    (∀ p q : A, Quot.mk (glueRel W) (false, p) = Quot.mk (glueRel W) (false, q) → p = q) ∧
    (∀ p : A, (∃ q : A, Quot.mk (glueRel W) (true, q) =
      Quot.mk (glueRel W) (false, p)) ↔ W p) := by
  let s : Setoid (Bool × A) :=
    ⟨glueRel W, fun _ => Or.inl rfl, by
      intro a b h
      rcases h with rfl | ⟨h, hw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h.symm, h ▸ hw⟩, by
      intro a b c hab hbc
      rcases hab with rfl | ⟨hab, hw⟩
      · exact hbc
      rcases hbc with rfl | ⟨hbc, _⟩
      · exact Or.inr ⟨hab, hw⟩
      · exact Or.inr ⟨hab.trans hbc, hw⟩⟩
  refine ⟨?_, ?_⟩
  · intro p q h
    rcases @Quotient.exact _ s _ _ h with e | ⟨e, _⟩
    · exact congrArg Prod.snd e
    · exact e
  · intro p
    constructor
    · rintro ⟨q, h⟩
      rcases @Quotient.exact _ s _ _ h with e | ⟨e, hw⟩
      · cases e
      · change q = p at e
        exact e ▸ hw
    · intro hp
      exact ⟨p, Quot.sound (Or.inr ⟨rfl, hp⟩)⟩

end OMA.P_mo_326134

open OMA.P_mo_326134

theorem OMA.solution : type_of% @OMA.S_mo_326134.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X Y AX AY f hf V hV
    exact ⟨fun x => V (f x), hf V hV, fun _ h => h⟩
  · intro X Y Z AX AY AZ f g hf hg V hV
    obtain ⟨U, hU, hVU⟩ := hg V hV
    obtain ⟨T, hT, hUT⟩ := hf U hU
    exact ⟨T, hT, fun x hx => hUT x (hVU (f x) hx)⟩
  · intro X Y AX AY f he hY
    constructor
    · intro hf
      obtain ⟨U, hU, htop⟩ := hf (fun _ => True) hY
      exact he U _ (fun x => ⟨fun _ => trivial, htop x⟩) hU
    · intro hX V _
      exact ⟨_, hX, fun _ _ => trivial⟩
  · intro X Y OX AX OY AY f ho hf QC hp hqc V hV
    obtain ⟨U, hU, hsub⟩ := hp V hV
    exact ⟨U, hU, hf V (ho V hV), hsub, hqc V hV⟩
  · intro K z o add mul ha hz hz' hne hm Poly FinPoly zeroP oneP xp yp addP mulP
      Prime Spec U LX LY LXY FinX FinY tx ty ex ey
    have origin : ∃ p : Spec, ¬ U p := by
      let m : Poly → Prop := fun p => p (0, 0) = z
      have hm0 : Prime m := by
        refine ⟨rfl, hne, ?_, ?_⟩
        · intro p q hp hq
          change add (p (0, 0)) (q (0, 0)) = z
          rw [show p (0, 0) = z from hp, show q (0, 0) = z from hq, ha]
        · intro p q
          change add z (add z (mul (p (0, 0)) (q (0, 0)))) = z ↔
            p (0, 0) = z ∨ q (0, 0) = z
          rw [ha, ha]
          exact ⟨hm _ _, fun h => h.elim (fun e => e.symm ▸ hz _) (fun e => e.symm ▸ hz' _)⟩
      exact ⟨⟨m, hm0⟩, fun h => h.elim (fun h => h rfl) (fun h => h rfl)⟩
    refine ⟨⟨?_, ?_, origin⟩, ?_⟩
    · intro p
      funext ⟨i, j⟩
      by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j <;> simp [ex, ey, tx, ty, hi, hj]
    · intro s t h
      let p : Poly := fun ij => s ((ij.1 : Int), ij.2)
      refine ⟨p, ?_, ?_, ?_, ?_⟩
      · funext ⟨i, j⟩
        have e := congrFun h (i, (j : Int))
        by_cases hi : 0 ≤ i
        · simp [tx, hi, p, Int.toNat_of_nonneg hi]
        · simpa [ex, ey, tx, hi] using e.symm
      · funext ⟨i, j⟩
        have e := congrFun h ((i : Int), j)
        simpa [ex, ey, ty, p] using e
      · intro q hq _
        funext ⟨i, j⟩
        simpa [tx, p] using congrFun hq ((i : Int), j)
      · rintro ⟨N, hN⟩ _
        exact ⟨N, fun i j h => hN (i : Int) j (by simpa using h)⟩
    · intro Rel Y c₁ c₂ V₂
      have g := glue U
      obtain ⟨p, hp⟩ := origin
      exact ⟨g.1, g.2, p, fun h => hp ((g.2 p).mp h)⟩
  · intro R zeroR oneR addR mulR Prime Spec D idem pt W
    have pts : ∀ n : Nat, ∃ pn : Spec, pn.1 = pt n ∧ ∀ P : Spec, D (idem n) P ↔ P = pn := by
      intro n
      have hp : Prime (pt n) := by
        refine ⟨rfl, Bool.noConfusion, ?_, ?_⟩
        · intro a b ha hb
          change a n = false at ha
          change b n = false at hb
          change xor (a n) (b n) = false
          simp [ha, hb]
        · intro a b
          change (a n && b n) = false ↔ a n = false ∨ b n = false
          cases a n <;> cases b n <;> decide
      refine ⟨⟨pt n, hp⟩, rfl, fun P => ⟨?_, ?_⟩⟩
      · intro h
        apply Subtype.ext
        funext a
        apply propext
        change P.1 a ↔ a n = false
        have e : mulR a (idem n) = if a n then idem n else zeroR := by
          funext k
          by_cases hk : k = n
          · subst k
            cases h : a n <;> simp [mulR, idem, zeroR, h]
          · cases h : a n <;> simp [mulR, idem, zeroR, hk, h]
        have hmul := P.2.2.2.2 a (idem n)
        change ¬ P.1 (idem n) at h
        rw [e, or_iff_left h] at hmul
        cases ha : a n
        · exact ⟨fun _ => rfl, fun _ => hmul.mp (by simpa [ha] using P.2.1)⟩
        · exact ⟨fun hpa => False.elim (h (by simpa [ha] using hmul.mpr hpa)), Bool.noConfusion⟩
      · rintro rfl
        change ¬ decide (n = n) = false
        simp
    have missing : ∀ L : List Nat, ∃ P : Spec, W P ∧ ∀ n ∈ L, ¬ D (idem n) P := by
      have bound (L : List Nat) : ∃ m, ∀ n ∈ L, n < m := by
        induction L with
        | nil => exact ⟨0, by simp⟩
        | cons a L ih =>
          obtain ⟨m, hm⟩ := ih
          refine ⟨max (a + 1) m, ?_⟩
          intro n hn
          rcases List.mem_cons.mp hn with rfl | h
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
          · exact Nat.lt_of_lt_of_le (hm _ h) (Nat.le_max_right _ _)
      intro L
      obtain ⟨m, hm⟩ := bound L
      obtain ⟨pm, epm, hpm⟩ := pts m
      refine ⟨pm, ⟨m, (hpm pm).mpr rfl⟩, ?_⟩
      intro n hn hd
      change ¬ pm.1 (idem n) at hd
      apply hd
      change pm.val (idem n)
      rw [epm]
      change decide (m = n) = false
      simp [Nat.ne_of_gt (hm n hn)]
    refine ⟨pts, missing, ?_⟩
    intro Rel Y c₁ c₂ V₂
    have g := glue W
    refine ⟨g.1, g.2, ?_⟩
    intro L
    obtain ⟨p, hp, hL⟩ := missing L
    exact ⟨p, (g.2 p).mpr hp, hL⟩
  · intro X Y O AX AY f inter ho hp Sec res hid hc y V₀ hV₀ hy
    obtain ⟨U, hU, hsub⟩ := hp V₀ hV₀
    refine ⟨U, hU, hsub, ?_⟩
    intro Full FE Chart CE
    let shrink (p : Full) : Chart :=
      ⟨⟨fun z => p.1.1 z ∧ V₀ z, inter _ _ p.1.2.1 (ho _ hV₀),
        ⟨p.1.2.2, hy⟩, fun _ h => h.2⟩, res (fun _ h => h.1) p.2⟩
    let forget (p : Chart) : Full := ⟨⟨p.1.1, p.1.2.1, p.1.2.2.1⟩, p.2⟩
    let to : Quot FE → Quot CE := Quot.map shrink (by
      intro p q h
      obtain ⟨W, hWo, hWy, hWp, hWq, he⟩ := h
      refine ⟨fun z => W z ∧ V₀ z, inter _ _ hWo (ho _ hV₀), ⟨hWy, hy⟩,
        fun z hz => ⟨hWp z hz.1, hz.2⟩, fun z hz => ⟨hWq z hz.1, hz.2⟩, ?_⟩
      change res _ (res _ p.2) = res _ (res _ q.2)
      simpa only [hc] using congrArg (res (U₂ := fun x => W (f x) ∧ V₀ (f x)) (fun _ h => h.1)) he)
    let back : Quot CE → Quot FE := Quot.map forget (by intro p q h; exact h)
    refine ⟨to, back, ?_, ?_⟩
    · intro g
      refine Quot.ind (β := fun z => back (to z) = z) (fun p => ?_) g
      change Quot.mk FE (forget (shrink p)) = Quot.mk FE p
      exact Quot.sound ⟨_, (shrink p).1.2.1, (shrink p).1.2.2.1,
        fun _ h => h, fun _ h => h.1, hid _ _⟩
    · intro g
      refine Quot.ind (β := fun z => to (back z) = z) (fun p => ?_) g
      change Quot.mk CE (shrink (forget p)) = Quot.mk CE p
      exact Quot.sound ⟨_, (shrink (forget p)).1.2.1, (shrink (forget p)).1.2.2.1,
        fun _ h => h, fun _ h => h.1, hid _ _⟩

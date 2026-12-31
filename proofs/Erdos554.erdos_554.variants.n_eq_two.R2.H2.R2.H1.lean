-- Credit: @dynamicwebpaige
import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R2

/-!
Lexicographic product lower bound for multicolour triangle Ramsey numbers:
`(R_i(K₃) - 1) * (R_j(K₃) - 1) ≤ R_{i+j}(K₃) - 1`.
-/

open SimpleGraph

private theorem isContained_K3_of_edges {V K : Type*} {C : TopEdgeLabeling V K} {c : K}
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (cxy : C.get x y hxy = c) (cyz : C.get y z hyz = c) (cxz : C.get x z hxz = c) :
    (completeGraph (Fin 3)).IsContained (C.labelGraph c) := by
  let f : Fin 3 → V
    | 0 => x
    | 1 => y
    | 2 => z
  have hadj : ∀ a b : Fin 3, a ≠ b → (C.labelGraph c).Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [f, TopEdgeLabeling.labelGraph_adj]
    · exact absurd rfl hab
    · exact ⟨hxy, cxy⟩
    · exact ⟨hxz, cxz⟩
    · exact ⟨hxy.symm, (EdgeLabeling.get_comm x y hxy.symm).trans cxy⟩
    · exact absurd rfl hab
    · exact ⟨hyz, cyz⟩
    · exact ⟨hxz.symm, (EdgeLabeling.get_comm x z hxz.symm).trans cxz⟩
    · exact ⟨hyz.symm, (EdgeLabeling.get_comm y z hyz.symm).trans cyz⟩
    · exact absurd rfl hab
  refine ⟨⟨⟨f, fun {a b} hab => hadj a b hab⟩, fun a b heq => ?_⟩⟩
  by_contra hne
  exact (hadj a b hne).ne heq

private theorem edges_of_isContained_K3 {V K : Type*} {C : TopEdgeLabeling V K} {c : K}
    (h : (completeGraph (Fin 3)).IsContained (C.labelGraph c)) :
    ∃ x y z : V, ∃ (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      C.get x y hxy = c ∧ C.get y z hyz = c ∧ C.get x z hxz = c := by
  obtain ⟨f⟩ := h
  obtain ⟨hxy, cxy⟩ := (TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp
    (f.toHom.map_rel (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨hyz, cyz⟩ := (TopEdgeLabeling.labelGraph_adj (f 1) (f 2)).mp
    (f.toHom.map_rel (by decide : (1 : Fin 3) ≠ 2))
  obtain ⟨hxz, cxz⟩ := (TopEdgeLabeling.labelGraph_adj (f 0) (f 2)).mp
    (f.toHom.map_rel (by decide : (0 : Fin 3) ≠ 2))
  exact ⟨f 0, f 1, f 2, hxy, hyz, hxz, cxy, cyz, cxz⟩

private theorem ramsey_nonempty (k : ℕ) :
    {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k),
      ∃ c, (completeGraph (Fin 3)).IsContained (C.labelGraph c)}.Nonempty := by
  induction k with
  | zero =>
    exact ⟨2, fun C => Fin.elim0 (C.get 0 1 (by decide))⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨(k + 1) * M + 2, fun C => ?_⟩
    classical
    let v0 : Fin ((k + 1) * M + 2) := ⟨0, by omega⟩
    let U : Finset (Fin ((k + 1) * M + 2)) := Finset.univ.erase v0
    let col (u : Fin ((k + 1) * M + 2)) : Fin (k + 1) :=
      if h : v0 ≠ u then C.get v0 u h else ⟨0, Nat.succ_pos k⟩
    have hUcard : U.card = (k + 1) * M + 1 := by
      simp [U]
    have hsum : ∑ c : Fin (k + 1), (U.filter (fun u => col u = c)).card = (k + 1) * M + 1 := by
      rw [← Finset.card_biUnion]
      · convert hUcard
        ext u
        simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hex : ∃ c : Fin (k + 1), M < (U.filter (fun u => col u = c)).card := by
      by_contra h
      push Not at h
      have hle : ∑ c : Fin (k + 1), (U.filter (fun u => col u = c)).card ≤ (k + 1) * M := by
        calc ∑ c : Fin (k + 1), (U.filter (fun u => col u = c)).card
            ≤ ∑ _c : Fin (k + 1), M := Finset.sum_le_sum fun c _ => h c
          _ = (k + 1) * M := by simp
      omega
    obtain ⟨c, hc⟩ := hex
    let S := U.filter (fun u => col u = c)
    have hS : ∀ u ∈ S, ∃ h : v0 ≠ u, C.get v0 u h = c := by
      intro u hu
      have hmem := Finset.mem_filter.mp hu
      have hne : v0 ≠ u := (Finset.mem_erase.mp hmem.1).1.symm
      exact ⟨hne, by simpa [col, hne] using hmem.2⟩
    by_cases hmono : ∃ x ∈ S, ∃ y ∈ S, ∃ hxy : x ≠ y, C.get x y hxy = c
    · obtain ⟨x, hx, y, hy, hxy, cxy⟩ := hmono
      obtain ⟨h0x, c0x⟩ := hS x hx
      obtain ⟨h0y, c0y⟩ := hS y hy
      exact ⟨c, isContained_K3_of_edges h0x hxy h0y c0x cxy c0y⟩
    · push Not at hmono
      let eS : Fin M ↪ Fin ((k + 1) * M + 2) :=
        (Fin.castLEEmb (Nat.le_of_lt hc)).trans
          (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
      have heS_mem : ∀ a : Fin M, eS a ∈ S := fun a =>
        (S.equivFin.symm ⟨a.val, lt_of_lt_of_le a.isLt (Nat.le_of_lt hc)⟩).2
      let shrink : ∀ d : Fin (k + 1), d ≠ c → Fin k := fun d hd =>
        ⟨if d.val < c.val then d.val else d.val - 1, by
          have := d.isLt; have := c.isLt; have : d.val ≠ c.val := fun h => hd (Fin.ext h)
          split_ifs <;> omega⟩
      let unshrink (e : Fin k) : Fin (k + 1) :=
        ⟨if e.val < c.val then e.val else e.val + 1, by
          have := e.isLt; split_ifs <;> omega⟩
      have hunshrink : ∀ d (hd : d ≠ c), unshrink (shrink d hd) = d := by
        intro d hd
        apply Fin.ext
        have : d.val ≠ c.val := fun h => hd (Fin.ext h)
        dsimp [unshrink, shrink]
        split_ifs <;> omega
      let C' : TopEdgeLabeling (Fin M) (Fin k) :=
        EdgeLabeling.mk
          (fun a b hab => shrink (C.get (eS a) (eS b) (eS.injective.ne hab))
            (hmono (eS a) (heS_mem a) (eS b) (heS_mem b) (eS.injective.ne hab)))
          (fun a b hab => by
            apply Fin.ext
            dsimp [shrink]
            have hcomm : C.get (eS b) (eS a) (eS.injective.ne hab.symm) =
                C.get (eS a) (eS b) (eS.injective.ne hab) :=
              EdgeLabeling.get_comm (eS a) (eS b) (eS.injective.ne hab.symm)
            rw [hcomm])
      have hC'_get : ∀ a b (hab : a ≠ b),
          unshrink (C'.get a b hab) = C.get (eS a) (eS b) (eS.injective.ne hab) :=
        fun a b hab => hunshrink _ (hmono (eS a) (heS_mem a) (eS b) (heS_mem b) (eS.injective.ne hab))
      obtain ⟨e, he⟩ := hM C'
      obtain ⟨a, b, d, hab, hbd, had, cab, cbd, cad⟩ := edges_of_isContained_K3 he
      refine ⟨unshrink e, isContained_K3_of_edges (eS.injective.ne hab) (eS.injective.ne hbd)
        (eS.injective.ne had) ?_ ?_ ?_⟩
      · exact (hC'_get a b hab).symm.trans (congrArg unshrink cab)
      · exact (hC'_get b d hbd).symm.trans (congrArg unshrink cbd)
      · exact (hC'_get a d had).symm.trans (congrArg unshrink cad)

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R2.H1 := by
  intro i j _ _
  set a := multicolourGraphRamsey i (completeGraph (Fin 3)) - 1 with ha_def
  set b := multicolourGraphRamsey j (completeGraph (Fin 3)) - 1 with hb_def
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have ha_lt : a < multicolourGraphRamsey i (completeGraph (Fin 3)) := by omega
  have hb_lt : b < multicolourGraphRamsey j (completeGraph (Fin 3)) := by omega
  have ha_not : ¬ ∀ C : TopEdgeLabeling (Fin a) (Fin i),
      ∃ c, (completeGraph (Fin 3)).IsContained (C.labelGraph c) :=
    fun h => absurd
      (Nat.sInf_le (s := {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin i),
        ∃ c, (completeGraph (Fin 3)).IsContained (C.labelGraph c)}) h)
      (not_le_of_gt ha_lt)
  have hb_not : ¬ ∀ C : TopEdgeLabeling (Fin b) (Fin j),
      ∃ c, (completeGraph (Fin 3)).IsContained (C.labelGraph c) :=
    fun h => absurd
      (Nat.sInf_le (s := {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin j),
        ∃ c, (completeGraph (Fin 3)).IsContained (C.labelGraph c)}) h)
      (not_le_of_gt hb_lt)
  push Not at ha_not hb_not
  obtain ⟨C1, hC1⟩ := ha_not
  obtain ⟨C2, hC2⟩ := hb_not
  let eV : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let eK : Fin i ⊕ Fin j ≃ Fin (i + j) := finSumFinEquiv
  let prodColor : ∀ x y : Fin (a * b), x ≠ y → Fin (i + j) := fun x y hxy =>
    if hu : (eV x).1 ≠ (eV y).1 then
      eK (Sum.inl (C1.get (eV x).1 (eV y).1 hu))
    else
      eK (Sum.inr (C2.get (eV x).2 (eV y).2
        (fun hv => hxy (eV.injective (Prod.ext (not_ne_iff.mp hu) hv)))))
  let C : TopEdgeLabeling (Fin (a * b)) (Fin (i + j)) :=
    EdgeLabeling.mk prodColor (fun x y hxy => by
      dsimp only [prodColor]
      by_cases hu : (eV x).1 ≠ (eV y).1
      · rw [dif_pos hu, dif_pos hu.symm, EdgeLabeling.get_comm]
      · rw [dif_neg hu, dif_neg (fun h => hu h.symm), EdgeLabeling.get_comm])
  have hCfree : ∀ c, ¬ (completeGraph (Fin 3)).IsContained (C.labelGraph c) := by
    intro c hc
    obtain ⟨x, y, z, hxy, hyz, hxz, cxy, cyz, cxz⟩ := edges_of_isContained_K3 hc
    cases hs : eK.symm c with
    | inl r =>
      have hc_eq : c = eK (Sum.inl r) := by rw [← hs, Equiv.apply_symm_apply]
      have ext1 : ∀ {p q : Fin (a * b)} (hpq : p ≠ q), C.get p q hpq = c →
          ∃ h : (eV p).1 ≠ (eV q).1, C1.get (eV p).1 (eV q).1 h = r := by
        intro p q hpq heq
        change prodColor p q hpq = c at heq
        rw [hc_eq] at heq
        dsimp only [prodColor] at heq
        split_ifs at heq with hu
        · exact ⟨hu, Sum.inl.inj (eK.injective heq)⟩
        · exact absurd (eK.injective heq) (by simp)
      obtain ⟨h12, c12⟩ := ext1 hxy cxy
      obtain ⟨h23, c23⟩ := ext1 hyz cyz
      obtain ⟨h13, c13⟩ := ext1 hxz cxz
      exact (isContained_K3_of_edges h12 h23 h13 c12 c23 c13).elim (hC1 r).false
    | inr s =>
      have hc_eq : c = eK (Sum.inr s) := by rw [← hs, Equiv.apply_symm_apply]
      have ext2 : ∀ {p q : Fin (a * b)} (hpq : p ≠ q), C.get p q hpq = c →
          ∃ h : (eV p).2 ≠ (eV q).2, C2.get (eV p).2 (eV q).2 h = s := by
        intro p q hpq heq
        change prodColor p q hpq = c at heq
        rw [hc_eq] at heq
        dsimp only [prodColor] at heq
        split_ifs at heq with hu
        · exact absurd (eK.injective heq) (by simp)
        · exact ⟨_, Sum.inr.inj (eK.injective heq)⟩
      obtain ⟨h12, c12⟩ := ext2 hxy cxy
      obtain ⟨h23, c23⟩ := ext2 hyz cyz
      obtain ⟨h13, c13⟩ := ext2 hxz cxz
      exact (isContained_K3_of_edges h12 h23 h13 c12 c23 c13).elim (hC2 s).false
  have hlt : a * b < multicolourGraphRamsey (i + j) (completeGraph (Fin 3)) := by
    by_contra hle
    push Not at hle
    have hmem := Nat.sInf_mem (ramsey_nonempty (i + j))
    obtain ⟨c, hc⟩ := hmem (C.pullback (Fin.castLEEmb hle))
    obtain ⟨x, y, z, hxy, hyz, hxz, cxy, cyz, cxz⟩ := edges_of_isContained_K3 hc
    exact hCfree c (isContained_K3_of_edges ((Fin.castLEEmb hle).injective.ne hxy)
      ((Fin.castLEEmb hle).injective.ne hyz) ((Fin.castLEEmb hle).injective.ne hxz) cxy cyz cxz)
  omega

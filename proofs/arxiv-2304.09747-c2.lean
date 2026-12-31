import OMAStatements.S_arxiv_2304_09747_c2

namespace OMA.P_arxiv_2304_09747_c2

open OMA.S_arxiv_2304_09747_c2 Pointwise

/-- The Takasaki quandle of an abelian group: `x ◃ y = 2 x - y`. -/
abbrev tak (A : Type) [AddCommGroup A] : Quandle A where
  act x y := x + x - y
  self_distrib := by intros; abel
  invAct x y := x + x - y
  left_inv _ _ := sub_sub_cancel _ _
  right_inv _ _ := sub_sub_cancel _ _
  fix := add_sub_cancel_right _ _

/-- A subgroup with nontrivial divisible quotient has no complement in the Takasaki quandle. -/
theorem core {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (hdiv : ∀ n : ℤ, n ≠ 0 → ∀ a : A, ∃ b : A, ∃ h ∈ H, a = n • b + h)
    (C : Set A) (hC : ∀ x ∈ C, ∀ y ∈ C, x + x - y ∈ C) (hd : ∀ x ∈ C, x ∉ H)
    (hgen : ∀ B : AddSubgroup A, H ≤ B → C ⊆ B → ∀ a, a ∈ B) (a₀ : A) (ha₀ : a₀ ∉ H) : False := by
  obtain ⟨c, hc⟩ : C.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => ha₀ (hgen H le_rfl (by simp [h]) a₀)
  set E := (AddAction.stabilizer A C).comap (nsmulAddMonoidHom 2)
  have gen : ∀ u ∈ C, ∀ v ∈ C, ∀ x ∈ C, 2 • (u - v) + x ∈ C := fun u hu v hv x hx => by
    convert hC u hu _ (hC v hv x hx) using 1; abel
  have hCE : ∀ x ∈ C, x - c ∈ E := fun x hx => AddAction.mem_stabilizer_set.2 fun b =>
    ⟨fun h => by convert gen c hc x hx _ h using 1; simp [smul_sub]; abel, gen x hx c hc b⟩
  have h2 : ∀ n : ℤ, n ≠ 0 → ∃ k : ℤ, (1 - n * k) • c ∈ H ⊔ E := by
    intro n hn
    obtain ⟨b, h, hh, hb⟩ := hdiv n hn c
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hgen (H ⊔ E ⊔ .zmultiples c)
      (le_sup_left.trans le_sup_left) (fun x hx => by
        simpa using add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (hCE x hx)))
          (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples c))) b)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    refine ⟨k, ?_⟩
    rw [show (1 - n * k) • c = n • y + h by linear_combination (norm := module) hb]
    exact add_mem (zsmul_mem hy _) (AddSubgroup.mem_sup_left hh)
  have hcS : c ∈ H ⊔ E := by
    obtain ⟨k, h1⟩ := h2 2 two_ne_zero
    obtain ⟨l, h3⟩ := h2 (1 - 2 * k) (by omega)
    convert add_mem h3 (zsmul_mem h1 l) using 1; module
  obtain ⟨b, h, hh, hb⟩ := hdiv 2 two_ne_zero c
  obtain ⟨h', hh', e, he, rfl⟩ := AddSubgroup.mem_sup.1 (hgen (H ⊔ E) le_sup_left (fun x hx => by
    simpa using add_mem (AddSubgroup.mem_sup_right (hCE x hx)) hcS) b)
  refine hd _ ((AddAction.mem_stabilizer_set.1 (neg_mem he) c).2 hc) ?_
  convert add_mem (zsmul_mem hh' 2) hh using 1
  simp [hb]; module

/-- The reduction maps `ℤ/3^j → ℤ/3^i`. -/
def red (i j : ℕ) (h : i ≤ j) : ZMod (3 ^ j) →+* ZMod (3 ^ i) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ i))

/-- The inverse system of the Takasaki quandles of `ℤ/3^i`. -/
def sys : InverseSystem ℕ where
  Q i := ZMod (3 ^ i)
  quandle i := tak (ZMod (3 ^ i))
  finite i := inferInstanceAs (Finite (ZMod (3 ^ i)))
  map i j h :=
    letI := tak (ZMod (3 ^ i))
    letI := tak (ZMod (3 ^ j))
    { toFun := red i j h
      map_act' := by intros; exact (map_sub (red i j h) _ _).trans (by rw [map_add]; rfl) }
  map_id i := DFunLike.congr_fun (Subsingleton.elim (red i i le_rfl) (.id _))
  map_comp i j k hij hjk :=
    DFunLike.congr_fun (Subsingleton.elim ((red i j hij).comp (red j k hjk)) (red i k (hij.trans hjk)))

theorem prof : @IsProfinite ℤ_[3] (tak ℤ_[3]) := by
  letI := tak ℤ_[3]
  let g : ℤ_[3] → sys.Limit := fun x => ⟨fun i => PadicInt.toZModPow i x, fun i j h =>
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow i j h) x⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => PadicInt.ext_of_toZModPow.1 fun n => congrFun (congrArg Subtype.val h) n,
      fun ⟨y, hy⟩ => ?_⟩
    let R : Subring (∀ i, ZMod (3 ^ i)) :=
      ⨅ (i) (j) (h : i ≤ j), ((red i j h).comp (Pi.evalRingHom _ j)).eqLocus (Pi.evalRingHom _ i)
    have hR : ∀ x, x ∈ R ↔ ∀ i j (h : i ≤ j), red i j h (x j) = x i := by
      simp [R, Subring.mem_iInf]
    have hf : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow 3 hk) (ZMod (3 ^ k1))).comp
        ((Pi.evalRingHom _ k2).comp R.subtype) = (Pi.evalRingHom _ k1).comp R.subtype :=
      fun k1 k2 hk => RingHom.ext fun a => (hR _).1 a.2 k1 k2 hk
    exact ⟨PadicInt.lift hf ⟨y, (hR y).2 hy⟩,
      Subtype.ext (funext fun i => DFunLike.congr_fun (PadicInt.lift_spec hf i) _)⟩
  refine ⟨ℕ, inferInstance, inferInstance, sys, Equiv.ofBijective g hg, fun x y i => ?_⟩
  exact (map_sub (PadicInt.toZModPow i) _ _).trans (by rw [map_add]; rfl)

theorem divis (n : ℤ) (hn : n ≠ 0) (a : ℤ_[3]) :
    ∃ b : ℤ_[3], ∃ h ∈ (Int.castAddHom ℤ_[3]).range, a = n • b + h := by
  have hn' : (n : ℤ_[3]) ≠ 0 := Int.cast_ne_zero.2 hn
  have h := Ideal.mem_span_singleton.1 (a.appr_spec (n : ℤ_[3]).valuation)
  rw [← Units.mul_left_dvd (u := PadicInt.unitCoeff hn'), ← PadicInt.unitCoeff_spec hn'] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, _, ⟨_, Int.cast_natCast _⟩, by rw [zsmul_eq_mul, ← hb, sub_add_cancel]⟩

end OMA.P_arxiv_2304_09747_c2

open OMA.S_arxiv_2304_09747_c2 OMA.P_arxiv_2304_09747_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_09747_c2.main) := by
  intro H
  letI := tak ℤ_[3]
  let s (B : AddSubgroup ℤ_[3]) : Subquandle ℤ_[3] :=
    have mk : ∀ x ∈ B, ∀ y ∈ B, x + x - y ∈ B := fun x hx y hy => sub_mem (add_mem hx hx) hy
    ⟨B, mk, mk⟩
  obtain ⟨T, hT⟩ := (H ℤ_[3] prof).exists_isCompl (s (Int.castAddHom ℤ_[3]).range)
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (by norm_num : Nat.Coprime 3 2))).exists_right_inv
  refine core _ divis T.carrier T.act_mem (fun x hx hxH => ?_) (fun B hB hTB a => ?_) u ?_
  · let I : Subquandle ℤ_[3] := ⟨{x}, by rintro _ rfl _ rfl; exact Quandle.fix,
      by rintro _ rfl _ rfl; exact Quandle.fix_inv⟩
    have h1 : I ≤ ⊥ := hT.disjoint (fun y (h : y = x) => h ▸ hxH) (fun y (h : y = x) => h ▸ hx)
    exact h1.trans (bot_le (a := ⟨∅, by simp, by simp⟩)) rfl
  · have h1 : (⟨.univ, by simp, by simp⟩ : Subquandle ℤ_[3]) ≤ s B :=
      le_top.trans (hT.codisjoint hB hTB)
    exact h1 trivial
  · rintro ⟨k, rfl⟩
    have : 2 * k = 1 := Int.cast_injective (α := ℤ_[3]) (by simpa using hu)
    omega

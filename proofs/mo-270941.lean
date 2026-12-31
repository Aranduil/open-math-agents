import OMAStatements.S_mo_270941
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_270941

namespace OMA.P_mo_270941

variable {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]
variable (D : ReductiveGaloisData G Γ A V)

def torus (γ : Γ) (g : G) (h : IsConjPair D γ g) : MulAut D.T :=
  let e := MulAut.conj g * D.actG γ
  { toFun := fun t => ⟨e t, (h.2 t).mp t.2⟩
    invFun := fun t => ⟨e.symm t, (h.2 (e.symm t)).mpr (by change e (e.symm t) ∈ D.T; simpa)⟩
    left_inv := fun t => Subtype.ext (e.symm_apply_apply t)
    right_inv := fun t => Subtype.ext (e.apply_symm_apply t)
    map_mul' := fun t u => Subtype.ext (map_mul e (t : G) (u : G)) }

theorem torus_independent (γ : Γ) (g k : G) (hg : IsConjPair D γ g) (hk : IsConjPair D γ k) :
    torus D γ g hg = torus D γ k hk := by
  have normalize (S : Subgroup G)
      (hgS : ∀ x : G, x ∈ S ↔ g * D.actG γ x * g⁻¹ ∈ S)
      (hkS : ∀ x : G, x ∈ S ↔ k * D.actG γ x * k⁻¹ ∈ S) (y : G) :
      y ∈ S ↔ (g * k⁻¹) * y * (g * k⁻¹)⁻¹ ∈ S := by
    obtain ⟨x, hx⟩ := (D.actG γ).surjective (k⁻¹ * y * k)
    have hy : k * D.actG γ x * k⁻¹ = y := by rw [hx]; group
    rw [← hy]
    have he : (g * k⁻¹) * (k * D.actG γ x * k⁻¹) * (g * k⁻¹)⁻¹ =
        g * D.actG γ x * g⁻¹ := by group
    rw [he]
    exact (hkS x).symm.trans (hgS x)
  have h := D.N_B_inter_N_T_eq_T (g * k⁻¹) (normalize D.B hg.1 hk.1)
    (normalize D.T hg.2 hk.2)
  apply MulEquiv.ext
  intro t
  apply Subtype.ext
  change g * D.actG γ t * g⁻¹ = k * D.actG γ t * k⁻¹
  have hc := congrArg Subtype.val (D.T_comm ⟨g * k⁻¹, h⟩ (torus D γ k hk t))
  change (g * k⁻¹) * (k * D.actG γ t * k⁻¹) =
    (k * D.actG γ t * k⁻¹) * (g * k⁻¹) at hc
  calc
    _ = ((g * k⁻¹) * (k * D.actG γ t * k⁻¹)) * (g * k⁻¹)⁻¹ := by group
    _ = _ := by rw [hc]; group

theorem compose_pair (γ δ : Γ) (g k : G) (hg : IsConjPair D γ g) (hk : IsConjPair D δ k) :
    IsConjPair D (γ * δ) (g * D.actG γ k) ∧
      ∀ x : G, (g * D.actG γ k) * D.actG (γ * δ) x * (g * D.actG γ k)⁻¹ =
        g * D.actG γ (k * D.actG δ x * k⁻¹) * g⁻¹ := by
  have he (x : G) : (g * D.actG γ k) * D.actG (γ * δ) x * (g * D.actG γ k)⁻¹ =
      g * D.actG γ (k * D.actG δ x * k⁻¹) * g⁻¹ := by
    simp only [map_mul, map_inv, MulAut.mul_apply]
    group
  exact ⟨⟨fun x => by rw [he]; exact (hk.1 x).trans (hg.1 _),
    fun x => by rw [he]; exact (hk.2 x).trans (hg.2 _)⟩, he⟩

def chars (f : MulAut D.T) (a : MulAut A) : MulAut (CharGroup D) :=
  f.monoidHomCongrLeft.trans a.monoidHomCongrRight

theorem cochar_ext {l m : CocharGroup D} (h : ∀ a, l.toHom a = m.toHom a) : l = m := by
  cases l
  cases m
  congr 1
  exact MonoidHom.ext h

def cochars (f : MulAut D.T) (a : MulAut A) : MulAut (CocharGroup D) where
  toFun l := ⟨f.toMonoidHom.comp (l.toHom.comp a.symm.toMonoidHom)⟩
  invFun l := ⟨f.symm.toMonoidHom.comp (l.toHom.comp a.toMonoidHom)⟩
  left_inv := by
    intro l
    apply cochar_ext
    intro x
    change f.symm (f (l.toHom (a.symm (a x)))) = l.toHom x
    simp
  right_inv := by
    intro l
    apply cochar_ext
    intro x
    change f (f.symm (l.toHom (a (a.symm x)))) = l.toHom x
    simp
  map_mul' l m := by
    apply cochar_ext
    intro x
    exact map_mul f _ _

theorem transport (γ : Γ) (g : G) (h : IsConjPair D γ g) (α : CharGroup D) (v : V) :
    IsWeightVec D (chars D (torus D γ g h) (D.actA γ) α) (D.ad g (D.actV γ v)) ↔
      IsWeightVec D α v := by
  let f := torus D γ g h
  let w (v : V) := D.ad g (D.actV γ v)
  have transport_at (t : D.T) :
      D.ad (f t).val (w v) =
        D.smulV (chars D f (D.actA γ) α (f t)) (w v) ↔
      D.ad t.val v = D.smulV (α t) v := by
    have ha : (f t).val * g = g * D.actG γ t := by
      change (g * D.actG γ t * g⁻¹) * g = g * D.actG γ t
      group
    have hl : D.ad (f t).val (w v) = w (D.ad t.val v) := by
      simp only [w, ← D.ad_mul, ha]
      rw [D.ad_mul, D.actV_ad]
    have hr : D.smulV (chars D f (D.actA γ) α (f t)) (w v) =
        w (D.smulV (α t) v) := by
      change D.smulV (D.actA γ (α (f.symm (f t)))) (w v) = _
      rw [f.symm_apply_apply]
      simp only [w, D.actV_smul, D.ad_smul]
    rw [hl, hr]
    exact ((D.ad g).injective.comp (D.actV γ).injective).eq_iff
  exact ⟨fun hw t => (transport_at t).mp (hw (f t)), fun hw u => by
    obtain ⟨t, rfl⟩ := f.surjective u
    exact (transport_at t).mpr (hw t)⟩

end OMA.P_mo_270941

open OMA.P_mo_270941

theorem OMA.solution : type_of% @OMA.S_mo_270941.main := by
  intro G Γ A V _ _ _ _ D
  let g (γ : Γ) := (D.borel_torus_conj γ).choose
  have hg (γ : Γ) : IsConjPair D γ (g γ) := (D.borel_torus_conj γ).choose_spec
  let F : Γ →* MulAut D.T :=
    { toFun := fun γ => torus D γ (g γ) (hg γ)
      map_one' := by
        have h : IsConjPair D 1 1 := by constructor <;> intro x <;>
          simp [map_one, MulAut.one_apply]
        rw [torus_independent D 1 (g 1) 1 (hg 1) h]
        apply MulEquiv.ext
        intro t
        apply Subtype.ext
        change 1 * D.actG 1 t * (1 : G)⁻¹ = t.val
        simp
      map_mul' := fun γ δ => by
        obtain ⟨h, he⟩ := compose_pair D γ δ (g γ) (g δ) (hg γ) (hg δ)
        rw [torus_independent D (γ * δ) (g (γ * δ)) _ (hg (γ * δ)) h]
        apply MulEquiv.ext
        intro t
        exact Subtype.ext (he t) }
  have f_eq (γ : Γ) (k : G) (hk : IsConjPair D γ k) : F γ = torus D γ k hk :=
    torus_independent D γ (g γ) k (hg γ) hk
  let ν : Γ →* MulAut (CharGroup D) :=
    { toFun := fun γ => chars D (F γ) (D.actA γ)
      map_one' := by
        change chars D (F 1) (D.actA 1) = 1
        rw [map_one, map_one]
        rfl
      map_mul' := fun γ δ => by
        change chars D (F (γ * δ)) (D.actA (γ * δ)) = _
        rw [map_mul, map_mul]
        rfl }
  let μv : Γ →* MulAut (CocharGroup D) :=
    { toFun := fun γ => cochars D (F γ) (D.actA γ)
      map_one' := by
        apply MulEquiv.ext
        intro l
        apply cochar_ext
        intro a
        change F 1 (l.toHom ((D.actA 1).symm a)) = l.toHom a
        simp [MulAut.one_def]
      map_mul' := fun γ δ => by
        apply MulEquiv.ext
        intro l
        apply cochar_ext
        intro a
        change F (γ * δ) (l.toHom ((D.actA (γ * δ)).symm a)) =
          F γ (F δ (l.toHom ((D.actA δ).symm ((D.actA γ).symm a))))
        rw [map_mul, map_mul]
        rfl }
  let μ (γ : Γ) := ν γ⁻¹
  have mv (γ : Γ) (l : CocharGroup D) (a : A) :
      (μv γ l).toHom a = F γ (l.toHom ((D.actA γ).symm a)) := rfl
  have nv (γ : Γ) (α : CharGroup D) (t : D.T) :
      ν γ α t = D.actA γ (α ((F γ).symm t)) := rfl
  have mu (γ : Γ) (α : CharGroup D) (t : D.T) :
      μ γ α t = (D.actA γ)⁻¹ (α (F γ t)) := by
    change ν γ⁻¹ α t = _
    rw [nv, map_inv, map_inv]
    rfl
  have pair (γ : Γ) (α : CharGroup D) (l : CocharGroup D) (n : ℤ) :
      HasPairing D (ν γ α) (μv γ l) n ↔ HasPairing D α l n := by
    constructor
    · intro h a
      have he := h (D.actA γ a)
      rw [nv, mv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, ← map_zpow] at he
      exact (D.actA γ).injective he
    · intro h a
      change ν γ α ((μv γ l).toHom a) = _
      rw [nv, mv, MulEquiv.symm_apply_apply, h, map_zpow, MulEquiv.apply_symm_apply]
  have transpose (γ : Γ) (α : CharGroup D) (l : CocharGroup D) (n : ℤ) :
      HasPairing D (μ γ α) l n ↔ HasPairing D α (μv γ l) n := by
    have h := pair γ⁻¹ α (μv γ l) n
    rw [map_inv μv, MulAut.inv_apply_self] at h
    exact h
  have roots (γ : Γ) (α : CharGroup D) :
      IsRoot D (ν γ α) ↔ IsRoot D α := by
    let e := (D.actV γ).trans (D.ad (g γ))
    have hw (v : V) : IsWeightVec D (ν γ α) (e v) ↔ IsWeightVec D α v :=
      transport D γ (g γ) (hg γ) α v
    have hn (v : V) : e v ≠ 0 ↔ v ≠ 0 := by
      have he : e v ≠ e 0 ↔ v ≠ 0 := e.injective.ne_iff
      simpa only [e.map_zero] using he
    refine and_congr ?_ ?_
    · have he : ν γ α ≠ ν γ 1 ↔ α ≠ 1 := (ν γ).injective.ne_iff
      simpa only [map_one] using he
    · exact ⟨fun ⟨w, hnw, hww⟩ => by
        obtain ⟨v, rfl⟩ := e.surjective w
        exact ⟨v, (hn v).mp hnw, (hw v).mp hww⟩,
      fun ⟨v, hv, hwv⟩ => ⟨e v, (hn v).mpr hv, (hw v).mpr hwv⟩⟩
  have pos (γ : Γ) (α : CharGroup D) :
      IsPosRoot D (ν γ α) ↔ IsPosRoot D α := by
    let e := (D.actV γ).trans (D.ad (g γ))
    have hw (v : V) : IsWeightVec D (ν γ α) (e v) ↔ IsWeightVec D α v :=
      transport D γ (g γ) (hg γ) α v
    have hb (v : V) : D.VB v ↔ D.VB (e v) := D.VB_preserved γ (g γ) (hg γ).1 v
    have hn (v : V) : e v ≠ 0 ↔ v ≠ 0 := by
      have he : e v ≠ e 0 ↔ v ≠ 0 := e.injective.ne_iff
      simpa only [e.map_zero] using he
    refine and_congr (roots γ α) ⟨?_, ?_⟩
    · rintro ⟨w, hnw, hbw, hww⟩
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ⟨v, (hn v).mp hnw, (hb v).mpr hbw, (hw v).mp hww⟩
    · rintro ⟨v, hv, hbv, hwv⟩
      exact ⟨e v, (hn v).mpr hv, (hb v).mp hbv, (hw v).mpr hwv⟩
  have simple (γ : Γ) (α : CharGroup D) :
      IsSimpleRoot D (ν γ α) ↔ IsSimpleRoot D α := by
    refine and_congr (pos γ α) ⟨?_, ?_⟩
    · intro h β δ hb hd he
      exact h (ν γ β) (ν γ δ) ((pos γ β).mpr hb) ((pos γ δ).mpr hd)
        (by rw [← map_mul, he])
    · intro h β δ hb hd he
      obtain ⟨b, rfl⟩ := (ν γ).surjective β
      obtain ⟨d, rfl⟩ := (ν γ).surjective δ
      rw [← map_mul] at he
      exact h b d ((pos γ b).mp hb) ((pos γ d).mp hd) ((ν γ).injective he)
  have coro (γ : Γ) (α : CharGroup D) (l : CocharGroup D) :
      IsCorootOf D α l ↔ IsCorootOf D (ν γ α) (μv γ l) := by
    refine and_congr (roots γ α).symm (and_congr (pair γ α l 2).symm ⟨?_, ?_⟩)
    · intro h β hb n hn
      obtain ⟨b, rfl⟩ := (ν γ).surjective β
      rw [← map_zpow, ← map_mul, roots]
      exact h b ((roots γ b).mp hb) n ((pair γ b l n).mp hn)
    · intro h β hb n hn
      have he := h (ν γ β) ((roots γ β).mpr hb) n ((pair γ β l n).mpr hn)
      rwa [← map_zpow, ← map_mul, roots] at he
  refine ⟨μ, ν, μv, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, transpose, pair⟩, ?_⟩
  · intro γ k hk α t
    rw [mu, f_eq γ k hk]
    rfl
  · intro γ k hk α t
    change ν γ α t = _
    rw [nv, ← MulAut.inv_def, ← map_inv, f_eq γ⁻¹ k hk]
    rfl
  · intro γ k hk l a
    rw [mv, f_eq γ k hk]
    rfl
  · intro m hm
    funext γ
    apply MulEquiv.ext
    intro α
    apply MonoidHom.ext
    intro t
    rw [hm γ (g γ) (hg γ), mu]
    rfl
  · change ν (1 : Γ)⁻¹ = 1
    simp
  · intro γ δ
    change ν (δ * γ)⁻¹ = ν γ⁻¹ * ν δ⁻¹
    simp only [mul_inv_rev, map_mul]
  · intro γ
    exact ⟨by simp [μ], by simp [μ]⟩
  · intro γ
    refine ⟨roots γ⁻¹, roots γ, pos γ⁻¹, pos γ, simple γ⁻¹, simple γ, coro γ, ?_, ?_⟩
    · intro α l
      have he := coro γ⁻¹ α l
      rw [map_inv μv] at he
      exact he
    · intro l
      constructor
      · rintro ⟨α, ha, hc⟩
        obtain ⟨b, rfl⟩ := (ν γ).surjective α
        exact ⟨b, (simple γ b).mp ha, (coro γ b l).mpr hc⟩
      · rintro ⟨α, ha, hc⟩
        exact ⟨ν γ α, (simple γ α).mpr ha, (coro γ α l).mp hc⟩

import OMAStatements.S_arxiv_2603_15098

/-!
改写自 OpenAI 的 openai/math（Apache-2.0，0364b3e06d1c3b91010358658966a9ae79491f15）
中 OAI/Analysis/CircleDomains 的 ConditionalKoebe、NormalizedUniformization 和
FiniteJordanModelInput。这里将分支按平面延拓、分支压缩、有限模型和极限构造划分。
https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OMA.R_arxiv_2603_15098_R2
open Set Function OMA.S_arxiv_2603_15098
open scoped OnePoint

/-- 单位圆的平面嵌入可延拓成全平面的自同胚。 -/
def H1 : Prop :=
  ∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z

/-- 移动基点到无穷远，再将补集的每个连通分支各压缩成一点。
压缩保持域的拓扑，只有基点变换需要保持共形性。 -/
def H2 : Prop :=
  (∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z) →
  ∀ U : Set Sphere, IsOpen U → IsConnected U →
  ∃ (G : Set Sphere) (N : Sphere ≃ₜ Sphere) (π : Sphere → Sphere),
    G = N '' U ∧ IsOpen G ∧ IsConnected G ∧ ∞ ∈ G ∧
    (∀ V f, IsConformalEquivalence f G V → IsConformalEquivalence (f ∘ N) U V) ∧
    Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
    (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
    π ∞ = ∞ ∧ ∞ ∈ π '' G ∧ IsOpen (π '' G) ∧
    (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧ IsTotallyDisconnected (π '' G)ᶜ

/-- 将有限个互不相交的闭 Jordan 盘的补域圆域化，允许球面坐标预先发生拓扑变换。 -/
def H3 : Prop :=
  (∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z) →
  ∀ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
    let K := fun i => closure (H i '' Metric.ball (0 : ℂ) 1)
    Pairwise (Disjoint on K) → ∀ e : Sphere ≃ₜ Sphere,
      ∃ V f, IsCircleDomain V ∧ IsConformalEquivalence f
        (e '' (⋃ i, ((↑) : ℂ → Sphere) '' K i)ᶜ) V

/-- 有限模型到极限的步骤只需处理已经给出压缩映射且存在非单点补分支的域。 -/
def H4 : Prop :=
  (∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z) →
  (∀ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
    let K := fun i => closure (H i '' Metric.ball (0 : ℂ) 1)
    Pairwise (Disjoint on K) → ∀ e : Sphere ≃ₜ Sphere,
      ∃ V f, IsCircleDomain V ∧ IsConformalEquivalence f
        (e '' (⋃ i, ((↑) : ℂ → Sphere) '' K i)ᶜ) V) →
  ∀ G : Set Sphere, IsOpen G → IsConnected G → ∞ ∈ G →
    (∃ p ∈ Gᶜ, connectedComponentIn Gᶜ p ≠ {p}) →
    ∀ π : Sphere → Sphere, Continuous π → IsClosedMap π → Surjective π →
      (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) →
      π ∞ = ∞ → ∞ ∈ π '' G → IsOpen (π '' G) →
      (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) → IsTotallyDisconnected (π '' G)ᶜ →
      ∃ V f, IsCircleDomain V ∧ IsConformalEquivalence f G V

lemma identity_equivalence (G : Set Sphere) : IsConformalEquivalence id G G := by
  have h : IsConformalOn id G := by
    intro p _
    refine ⟨continuousAt_id, 1, one_ne_zero, ?_⟩
    have e : (fun z => chart (id p) (id (chartSymm p z))) = id := by
      funext z
      by_cases hp : p = ∞
      · subst p
        by_cases hz : z = 0 <;> simp [chart, chartSymm, finiteCoord, sphereInv, hz]
      · simp [chart, chartSymm, finiteCoord, hp]
    rw [e]
    exact hasDerivAt_id _
  exact ⟨h, fun _ hx => hx, id, h, fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_15098.main := by
  intro hsch hquot hfinite hlimit U ho hc
  obtain ⟨G, N, π, _, hG, hGc, hi, hpull, hπ, hcl, hsur, hr, hfix, hi', ho', he, hd⟩ :=
    hquot hsch U ho hc
  by_cases hn : ∃ p ∈ Gᶜ, connectedComponentIn Gᶜ p ≠ {p}
  · obtain ⟨V, f, hV, hf⟩ := hlimit hsch (hfinite hsch) G hG hGc hi hn π hπ hcl hsur
      hr hfix hi' ho' he hd
    exact ⟨V, f ∘ N, hV, hpull _ _ hf⟩
  · refine ⟨G, id ∘ N, ⟨hG, hGc, ?_⟩, hpull _ _ (identity_equivalence G)⟩
    intro p hp
    exact Or.inl ⟨p, Classical.byContradiction fun h => hn ⟨p, hp, h⟩⟩

end OMA.R_arxiv_2603_15098_R2

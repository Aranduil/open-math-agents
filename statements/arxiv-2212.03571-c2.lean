-- corrects: arxiv-2212.03571
import Mathlib

/-!
Abdi and Ghorbani, Minimum algebraic connectivity and maximum diameter: Aldous–Fill and
Guiduli–Mohar conjectures.
Source: https://arxiv.org/abs/2212.03571 (Conjecture 5.4 of the arXiv version)
Credit: @pankajarm

The site's problem text reads: "Prove or disprove: d-regular graphs (or graphs with minimum
degree δ = d) on n vertices whose algebraic connectivity μ is asymptotically the smallest possible
have asymptotically the maximum possible diameter (as n → ∞)." What counts as a solution there is
"a precise asymptotic statement (for each fixed d) with proof, or a family of graphs with
asymptotically minimal μ and diameter asymptotically smaller than the maximum". In the paper this
is Conjecture 5.4: for any d ≥ 3, if Γ_n is a sequence of graphs of δ = d (or a sequence of
d-regular graphs) with asymptotically minimum algebraic connectivity, then it has asymptotically
maximum diameter, that is (1 + o(1)) 3n/(d+1). The paper appeared in J. Combin. Theory Ser. B 167
(2024), 164-188.

The merged statement of arxiv-2212.03571 (@journeyseeker29-dotcom, pull request 134967) states
instead the Aldous–Fill conjecture of the abstract, that the maximum relaxation time of a connected
regular graph on n vertices divided by 3n²/(2π²) tends to 1 along all n. Its merged disproof
(@dynamicwebpaige) uses that at odd n every regular graph has even degree, which keeps the
relaxation time below about 1.45 n²/π². The review entry of 2026-12-13 flags it as a parity
artifact. This edition states the conjecture the site's text asks about.

Stated here: fix d ≥ 3. The two families are the connected simple graphs on Fin n of minimum
degree exactly d, and the connected d-regular graphs on Fin n, the latter through orders with nd
even. Algebraic connectivity mu is the second smallest eigenvalue, with multiplicity, of the real
Laplacian G.lapMatrix ℝ (Mathlib lists the eigenvalues in decreasing order, so it is the entry
with index n - 2). Diameter counts edges. For every ε > 0 there are δ > 0 and N such that at
every eligible order n ≥ N the family has an attained positive minimum m of mu and an attained
maximum diameter D ≤ 3n/(d+1), and every graph of the family with mu ≤ (1 + δ) m has diameter at
least (1 - ε) · 3n/(d+1) and at least (1 - ε) · D. For sequences this is exactly Conjecture 5.4:
mu(G_n)/m_n → 1 forces diam(G_n)/D_n → 1 and diam(G_n)/(3n/(d+1)) → 1.

Not stated here: the Aldous–Fill relaxation-time conjecture of the abstract, which the site
lists only under "Related conjectures" (it is proved for even n in Zhu's Theorem 1.4); the
structure of the minimisers (Guiduli–Mohar); the values of the minimum; and the converse
implication from diameter to algebraic connectivity, which the paper's Theorem 5.3 refutes for
d ≥ 5 regular and δ = d ≥ 4, and which holds for δ = 3 and for quartic graphs by Zhu's
Theorem 3.25.

Earlier work. The result is published and only this Lean statement and its Lean proof are
claimed here. Haoran Zhu, The maximum relaxation time of a random walk on regular graphs,
arXiv:2609.06818v2 (2026), Corollaries 1.3 and 3.24, proves it for both families and every
d ≥ 3, from Theorems 3.4, 3.6, 3.17, 3.20 and 3.23. Abdi and Ghorbani, Graphs with Minimum
Algebraic Connectivity I, arXiv:2609.26699 (2026), Theorem 1.5, prove it for the classes δ = d,
δ ≥ d and odd regular degree, and Part II, arXiv:2609.26700 (2026), Theorem 1.3, for even regular
degree d ≥ 6. The upper bound D ≤ 3n/(d+1) - 1 is classical (Erdős, Pach, Pollack and Tuza;
Caccetta and Smyth; the paper's Theorems 5.1 and 5.2). Upstream: review issue 228738
(@journeyseeker29-dotcom, 2026-12-08, comments by @CydeWeys, @mradon1337 and @NikolaACTesla),
pull requests 134967 (parent statement), 192452 and 230085 (@dynamicwebpaige, disproof); none
states the diameter conjecture. In Lean, spectral lower bounds such as μ ≥ 4/(n · diam) exist
(google-deepmind formal-papers, arXiv 2407.02535) and TauCeti has general Fiedler bounds; none
has the sharp constants or the stability needed here. For connected d-regular graphs the diameter bound
is in Lean as well: google-deepmind/formal-papers, PaperLib/Combinatorics/SpectralGraph/DiameterBounds.lean
(on main by 23 December 2026) proves diam ≤ 3n/d and (diam/3 + 1)·d ≤ n as public theorems, and
(diam/3 + 1)·(d + 1) ≤ n, which gives D ≤ 3n/(d+1) - 1, as a private lemma; minimum degree d without
regularity is not in that file.
-/

namespace OMA.S_arxiv_2212_03571_c2

open Classical

/-- The Hermitian eigenvalue list is in descending order, with multiplicity. -/
noncomputable def mu {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if h : 2 ≤ n then
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀
      ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  else 0

/-- The two families have the same connectivity and degree requirements,
with the additional regularity condition in the second family. -/
def family (d : ℕ) (regular : Bool) (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | G.Connected ∧ G.minDegree = d ∧
    (regular = true → G.IsRegularOfDegree d)}

def stability (d : ℕ) (regular : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → (regular = true → Even (n * d)) →
      ∃ m D : ℝ,
        IsLeast (mu '' family d regular n) m ∧
        IsGreatest ((fun G => (G.diam : ℝ)) '' family d regular n) D ∧
        0 < m ∧
        D ≤ 3 * (n : ℝ) / (d + 1 : ℝ) ∧
        ∀ G ∈ family d regular n, mu G ≤ (1 + δ) * m →
          (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ) ∧
          (1 - ε) * D ≤ (G.diam : ℝ)

theorem main : ∀ d : ℕ, 3 ≤ d → stability d false ∧ stability d true := by
  sorry

end OMA.S_arxiv_2212_03571_c2

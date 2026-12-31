import OMAStatements.S_oeis_a261176

/-!
# Certifying a strict improvement of a Delacorte upper bound

Developed by OpenAI Codex. The cost functional and the candidate values
are from the statement of OEIS A261176, formalized by @max-otc.
-/

namespace OMA.Check261176

open OMA.S_oeis_a261176

/-- Sum a function over an initial segment of natural numbers. -/
def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v + f i) n

lemma tally_eq (n : ℕ) (f : ℕ → ℕ) :
    tally n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally n f + f n = _
    rw [ih, Finset.sum_range_succ]

def foldAll (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => v && f i) n

lemma every {n : ℕ} {f : ℕ → Bool} (h : foldAll n f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (foldAll n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | he
    · exact ih h.1 hlt
    · exact he.symm ▸ h.2

abbrev Board := ℕ → ℕ → ℕ

def valid (n : ℕ) (f : Board) (r c : ℕ → ℕ) : Bool :=
  foldAll n fun i => foldAll n fun j =>
    let a := f i j
    decide (1 ≤ a) && decide (a ≤ n^2) && (r a == i) && (c a == j)

def delta (a b : ℕ) : ℕ := (a - b) + (b - a)

def cellCost (f : Board) (i j k l : ℕ) : ℕ :=
  Nat.gcd (f i j) (f k l) * (delta i k ^ 2 + delta j l ^ 2)

def rowCost (n : ℕ) (f : Board) (i : ℕ) : ℕ :=
  tally n fun j => tally n fun k => tally n fun l => cellCost f i j k l

def energy (n : ℕ) (f : Board) : ℕ := tally n (rowCost n f) / 2

def onGrid (n : ℕ) (f : Board) (p : Fin n × Fin n) : ℕ := f p.1.val p.2.val

lemma delta_int (a b : ℕ) :
    delta a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  unfold delta
  omega

lemma tally_fin (n : ℕ) (f : ℕ → ℕ) : tally n f = ∑ i : Fin n, f i.val := by
  rw [tally_eq, Fin.sum_univ_eq_sum_range]

lemma energy_eq (n : ℕ) (f : Board) : energy n f = cost n (onGrid n f) := by
  simp only [energy, rowCost, tally_fin, cost, Fintype.sum_prod_type, onGrid,
    cellCost, delta_int]

theorem upper_bound {n : ℕ} {f : Board} {r c : ℕ → ℕ} (h : valid n f r c = true) :
    a n ≤ energy n f := by
  have check (p : Fin n × Fin n) :
      ((1 ≤ onGrid n f p ∧ onGrid n f p ≤ n^2) ∧ r (onGrid n f p) = p.1.val) ∧
        c (onGrid n f p) = p.2.val := by
    unfold valid at h
    have hc := every (every h p.1.isLt) p.2.isLt
    simpa only [onGrid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hc
  rw [energy_eq]
  apply Nat.sInf_le
  refine ⟨onGrid n f, ?_, fun p => (check p).1.1, rfl⟩
  intro p q he
  exact Prod.ext (Fin.ext ((check p).1.2.symm.trans ((congrArg r he).trans (check q).1.2)))
    (Fin.ext ((check p).2.symm.trans ((congrArg c he).trans (check q).2)))

theorem refute {n : ℕ} {f : Board} {r c : ℕ → ℕ}
    (lo : 1 ≤ n) (hi : n ≤ 23) (ok : valid n f r c = true)
    (hs : energy n f < data.getD (n - 1) 0) :
    ¬ (type_of% @OMA.S_oeis_a261176.main) := by
  intro h
  exact (not_le_of_gt hs) ((h n lo hi).symm.trans_le (upper_bound ok))

/-- A compact table whose entries are packed into an integer. -/
def entry (a w i : ℕ) : ℕ := (a >>> (i*w)) % (1 <<< w)

end OMA.Check261176

namespace OMA.Check261176
open OMA.S_oeis_a261176

def grid : Board := fun i j => entry 0x161718041aa90396eae317bb750b4909da5dec578b96a3016fcaea41a6889cc4bb0717dd626a18be1b37b3b06ba8f5090468b6889d5261585130ee392f04673258385c9b1ea108dea4e6257d7d1d77595568d909b5f6fd171168acf4130cd0ea930707e983946979476d1ac16732e22934e7823413838152f5c9562a8cc4541329e442e6acc52684634ce276543f4c1fe664cc0e5ed6790dd70af31d7a528c691c150fc5533264448f80d9416899b94a42a531a302d705410f54882203609a99c432d916161b88484384b4b48736288a228b7a9a6f71554fa0a7d2c2c096961e2d090241b06cf35ca50942502cfd963225991901e1e3c240301204a50f63dc8d85314d9766cba078a0a0a060180300c0352148529a8a43e3e5b9f1f1170a572810040042052d66d31f2ce308f4f5637a24644e85741480200456103246da9a5c679991d1cd58e0e8e857024fac4d7564f1da929514d2f3d56d6a9d4f84c324ed4762c6c90b2b27a2c494ac3da6c7538768d3a43324d49f3b2ca0cfe1593d17198dc55d2bf51a7486b3b30d4043b8916512833fd2d6b5b 9 (i*19+j)
def rows : ℕ → ℕ := entry 0x248881e220e487ae05009849350a5462a1092502a46705c98bda538c436060c898cc1accc610a888d6713a04391e75bde30b82a2880c5020a12622140497848d61625605cb7a0a591de442e4793c628b8046b24d9252a8a649239291b0620ae2d714ab3ac270aa4f71e0603dae8990b2c00900448590437ae4b09146026060880d3358e1a04880c8880deb0b40a50649038850310539188806036b94b4a9e87058e231a75c4a68c0cd92409189ac199260bdf03a0481b1cb02a047148700e0d5a01069e478b9490b4c68c5077b58429c2e545267aa0591e05346466a144918e358240 5
def cols : ℕ → ℕ := entry 0x8902ca78224d4b62b041e6596460ba4873c43134c4139e62382a8a6454b42a0bc2d91246084ab789845a4040b44813cee0102b68e4e89d650204c31dac9194c11a292964703c4e48d8f248291988932a2c6c0068816980d0e18627381ea9298b704858016c8b04a60249820e34b8708302961d0e7ae26219c8809e3795ea491ca8b8660302248dc88406b13ca43b0ed234a819e2f1464a2a14c894090c0260296b0100d7280838e10628cf594880888b1ae06704478b2036b9c93c64a434898954d1bd471c5502200c5940668a2892de81b6478c90c294476a1e6940476964a0a600 5

set_option maxHeartbeats 2000000 in
theorem data_ok : valid 19 grid rows cols = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem energy_ok : energy 19 grid = 12622697 := by decide +kernel

theorem certified : a 19 ≤ 12622697 := energy_ok ▸ upper_bound data_ok
end OMA.Check261176

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261176.main) := by
  intro h
  have e := OMA.Check261176.certified
  rw [h 19 (by decide) (by decide)] at e
  exact (by decide +kernel : ¬ OMA.S_oeis_a261176.data.getD (19-1) 0 ≤ 12622697) e

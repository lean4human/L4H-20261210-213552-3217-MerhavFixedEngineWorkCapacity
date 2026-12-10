import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Finite-time information engines in Neri Merhav, arXiv:2611.33984v1,
Section 3 and Appendix D. The model definitions follow the fixed Trureturing formalization. -/

open scoped BigOperators Matrix

universe u

/-- A physical cycle with row transition probabilities and dimensionless endpoint energies. -/
structure MerhavCapacity.Cycle (X : Type*) [Fintype X] [DecidableEq X] where
  kernel : Matrix X X ℝ
  energy : X → ℝ
  stochastic : kernel ∈ Matrix.rowStochastic ℝ X

variable {X : Type*} [Fintype X] [DecidableEq X] in
/-- The sum of the endpoint increments is the extracted work in units of kT. -/
noncomputable def MerhavCapacity.Cycle.work (cycle : MerhavCapacity.Cycle X) (x y : X) : ℝ :=
  cycle.energy y - cycle.energy x

/-- A list of successor states, indexed by the number of cycles. -/
def MerhavCapacity.Path (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × MerhavCapacity.Path X n

variable {X : Type u} [Fintype X] in
instance MerhavCapacity.pathFintype : (n : ℕ) → Fintype (MerhavCapacity.Path X n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := MerhavCapacity.pathFintype n
    inferInstanceAs (Fintype (X × MerhavCapacity.Path X n))

variable {X : Type*} [Fintype X] [DecidableEq X] in
/-- The probability of a path conditional on its starting state. -/
noncomputable def MerhavCapacity.pathProbability : (cycles : List (MerhavCapacity.Cycle X)) → X → MerhavCapacity.Path X cycles.length → ℝ
  | [], _, _ => 1
  | cycle :: cycles, x, (y, path) =>
    cycle.kernel x y * MerhavCapacity.pathProbability cycles y path

variable {X : Type*} [Fintype X] [DecidableEq X] in
/-- The extracted work of a physical path, adding successive endpoint increments. -/
noncomputable def MerhavCapacity.pathWork : (cycles : List (MerhavCapacity.Cycle X)) → X → MerhavCapacity.Path X cycles.length → ℝ
  | [], _, _ => 0
  | cycle :: cycles, x, (y, path) => cycle.work x y + MerhavCapacity.pathWork cycles y path

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
/-- The deterministic zero-work switch exposes the next input block and retains all memory. -/
noncomputable def MerhavCapacity.loadBlock (b : B) : MerhavCapacity.Cycle (B × R) where
  kernel x y := if y = (b, x.2) then 1 else 0
  energy _ := 0
  stochastic := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun x y => by split <;> norm_num, fun x => by simp⟩

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
/-- The cycles in physical order. A load step has a single possible successor. -/
noncomputable def MerhavCapacity.tapeCycles (stages : List (MerhavCapacity.Cycle (B × R))) : List B → List (MerhavCapacity.Cycle (B × R))
  | [] => []
  | b :: tape => MerhavCapacity.loadBlock b :: stages ++ MerhavCapacity.tapeCycles stages tape

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
/-- The path law includes an arbitrary joint law on the retained memories. -/
noncomputable def MerhavCapacity.tapePathProbability (stages : List (MerhavCapacity.Cycle (B × R))) (tape : List B)
    (initialBlock : B) (μ : R → ℝ) (p : R × MerhavCapacity.Path (B × R) (MerhavCapacity.tapeCycles stages tape).length) :
    ℝ := μ p.1 * MerhavCapacity.pathProbability (MerhavCapacity.tapeCycles stages tape) (initialBlock, p.1) p.2

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
/-- Physical dimensionless work for the chosen tape and joint initial memory path. -/
noncomputable def MerhavCapacity.tapePathWork (stages : List (MerhavCapacity.Cycle (B × R))) (tape : List B) (initialBlock : B)
    (p : R × MerhavCapacity.Path (B × R) (MerhavCapacity.tapeCycles stages tape).length) : ℝ :=
  MerhavCapacity.pathWork (MerhavCapacity.tapeCycles stages tape) (initialBlock, p.1) p.2

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R] in
/-- The dimensionless mean work of the normalized physical finite path law. -/
noncomputable def MerhavCapacity.meanWork (stages : List (MerhavCapacity.Cycle (B × R))) (tape : List B) (initialBlock : B)
    (μ : R → ℝ) : ℝ :=
  ∑ p, MerhavCapacity.tapePathProbability stages tape initialBlock μ p *
    MerhavCapacity.tapePathWork stages tape initialBlock p

/-- An endpoint ratchet with Gibbs detailed balance and a positive diagonal floor. -/
structure MerhavCapacity.Ratchet (X : Type*) [Fintype X] [DecidableEq X] extends MerhavCapacity.Cycle X where
  balance : ∀ x y,
    kernel x y * Real.exp (-energy x) = kernel y x * Real.exp (-energy y)
  floor : ℝ
  floor_pos : 0 < floor
  floor_le_diagonal : ∀ x, floor ≤ kernel x x

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.square_balance (Q : MerhavCapacity.Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) (x z : X) :
    (Q.kernel * Q.kernel) x z * Real.exp (-Q.energy x) =
      (Q.kernel * Q.kernel) z x * Real.exp (-Q.energy z) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (Q.kernel x y * Real.exp (-Q.energy x)) * Q.kernel y z := by ring
    _ = Q.kernel y x * (Q.kernel y z * Real.exp (-Q.energy y)) := by
      rw [hQ x y]
      ring
    _ = _ := by rw [hQ y z]; ring

variable {X : Type*} [Fintype X] [DecidableEq X] in
private noncomputable def MerhavCapacity.gibbsWeight (Q : MerhavCapacity.Cycle X) (x : X) : ℝ :=
  Real.exp (-Q.energy x) / ∑ y, Real.exp (-Q.energy y)

variable {X : Type*} [Fintype X] [DecidableEq X] in
variable [Nonempty X] in
private theorem MerhavCapacity.gibbsWeight_pos (Q : MerhavCapacity.Cycle X) (x : X) : 0 < MerhavCapacity.gibbsWeight Q x :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.gibbsWeight_le_square_diagonal (Q : MerhavCapacity.Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) (x : X) :
    MerhavCapacity.gibbsWeight Q x ≤ (Q.kernel * Q.kernel) x x := by
  let g (y : X) := Real.exp (-Q.energy y)
  have hg (y : X) : 0 < g y := Real.exp_pos _
  have hCS := Finset.sq_sum_div_le_sum_sq_div Finset.univ (Q.kernel x)
    (fun y _ => hg y)
  rw [Matrix.sum_row_of_mem_rowStochastic Q.stochastic, one_pow] at hCS
  have hterm (y : X) : Q.kernel x y * Q.kernel y x =
      g x * (Q.kernel x y ^ 2 / g y) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (hg y).ne').2
    calc
      _ = Q.kernel x y * (Q.kernel y x * g y) := by ring
      _ = _ := by
        change Q.kernel x y * (Q.kernel y x * Real.exp (-Q.energy y)) = _
        rw [← hQ x y]
        change Q.kernel x y * (Q.kernel x y * g x) = _
        ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.mul_sum]
  change g x / (∑ y, g y) ≤ _
  rw [← mul_one_div (g x) (∑ y, g y)]
  exact mul_le_mul_of_nonneg_left hCS (hg x).le

variable {X : Type*} [Fintype X] [DecidableEq X] in
variable [Nonempty X] in
/-- Squaring the reversible half-time kernel gives a full-time endpoint ratchet with the
minimum normalized Gibbs probability as its uniform diagonal floor. -/
noncomputable def MerhavCapacity.Ratchet.ofHalfTime (Q : MerhavCapacity.Cycle X)
    (hQ : ∀ x y, Q.kernel x y * Real.exp (-Q.energy x) =
      Q.kernel y x * Real.exp (-Q.energy y)) : MerhavCapacity.Ratchet X := by
  let masses := Finset.univ.image (MerhavCapacity.gibbsWeight Q)
  have hmasses : masses.Nonempty := Finset.univ_nonempty.image _
  refine
    { kernel := Q.kernel * Q.kernel
      energy := Q.energy
      stochastic := (Matrix.rowStochastic ℝ X).mul_mem Q.stochastic Q.stochastic
      balance := MerhavCapacity.square_balance Q hQ
      floor := masses.min' hmasses
      floor_pos := ?_
      floor_le_diagonal := ?_ }
  · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.min'_mem masses hmasses)
    rw [← hx]
    exact MerhavCapacity.gibbsWeight_pos Q x
  · intro x
    exact (Finset.min'_le masses _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))).trans
      (MerhavCapacity.gibbsWeight_le_square_diagonal Q hQ x)

variable {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] in
variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y] in
/-- Lift a ratchet on the active coordinates by fixing the inactive memory coordinates. -/
noncomputable def MerhavCapacity.Ratchet.lift (stage : MerhavCapacity.Ratchet X) (split : (B × R) ≃ X × Y) : MerhavCapacity.Ratchet (B × R) where
  kernel x y := if (split x).2 = (split y).2 then stage.kernel (split x).1 (split y).1 else 0
  energy x := stage.energy (split x).1
  stochastic := by
    apply Matrix.mem_rowStochastic_iff_sum.mpr
    constructor
    · intro x y
      split
      · exact stage.stochastic.1 _ _
      · exact le_rfl
    · intro x
      let f (v : X × Y) := if (split x).2 = v.2 then stage.kernel (split x).1 v.1 else 0
      change (∑ y : B × R, f (split y)) = 1
      rw [split.sum_comp f, Fintype.sum_prod_type]
      simpa [f, eq_comm] using Matrix.sum_row_of_mem_rowStochastic stage.stochastic (split x).1
  balance := by
    intro x y
    by_cases h : (split x).2 = (split y).2
    · simpa [h] using stage.balance (split x).1 (split y).1
    · simp [h, Ne.symm h]
  floor := stage.floor
  floor_pos := stage.floor_pos
  floor_le_diagonal x := by simpa using stage.floor_le_diagonal (split x).1

open scoped Matrix.Norms.Operator

/-- A finite continuous-time generator at fixed dimensionless energies. -/
structure MerhavCapacity.Generator (X : Type*) [Fintype X] [DecidableEq X] where
  rates : Matrix X X ℝ
  energy : X → ℝ
  offDiagonal_nonneg : ∀ x y, x ≠ y → 0 ≤ rates x y
  rowSum_zero : ∀ x, ∑ y, rates x y = 0
  balance : ∀ x y,
    rates x y * Real.exp (-energy x) = rates y x * Real.exp (-energy y)

variable {X : Type*} [Fintype X] [DecidableEq X] in
theorem MerhavCapacity.exp_hasSum_entry (A : Matrix X X ℝ) (x y : X) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (A ^ n) x y) (NormedSpace.exp A x y) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hc : Continuous (Matrix.entryAddMonoidHom ℝ x y) :=
    continuous_id.matrix_elem x y
  have he := h.map (Matrix.entryAddMonoidHom ℝ x y) hc
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) x y)
    (NormedSpace.exp A x y) at he
  exact he

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.exp_entry_nonneg (A : Matrix X X ℝ) (hA : ∀ x y, 0 ≤ A x y) (x y : X) :
    0 ≤ NormedSpace.exp A x y := by
  have hpow (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  rw [← (MerhavCapacity.exp_hasSum_entry A x y).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (hpow n x y)

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.Generator.exp_nonneg (G : MerhavCapacity.Generator X) (t : ℝ) (ht : 0 ≤ t) (x y : X) :
    0 ≤ NormedSpace.exp (t • G.rates) x y := by
  let c : ℝ := ∑ z, |t * G.rates z z|
  let H : Matrix X X ℝ := t • G.rates + algebraMap ℝ (Matrix X X ℝ) c
  have hH (i j : X) : 0 ≤ H i j := by
    change 0 ≤ (t • G.rates + algebraMap ℝ (Matrix X X ℝ) c) i j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, smul_eq_mul, mul_one]
      have h := Finset.single_le_sum (f := fun z : X => |t * G.rates z z|)
        (fun z _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (t * G.rates i i)]
    · simpa [hij, smul_eq_mul] using mul_nonneg ht (G.offDiagonal_nonneg i j hij)
  have he := MerhavCapacity.exp_entry_nonneg H hH x y
  have hshift :
      NormedSpace.exp H = Real.exp c • NormedSpace.exp (t • G.rates) := by
    change NormedSpace.exp (t • G.rates + algebraMap ℝ (Matrix X X ℝ) c) = _
    have hmap (r : ℝ) :
        algebraMap ℝ (Matrix X X ℝ) r = Matrix.diagonal (fun _ : X => r) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    calc
      _ = NormedSpace.exp (t • G.rates) * NormedSpace.exp (algebraMap ℝ (Matrix X X ℝ) c) :=
        Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_left c (t • G.rates)).symm
      _ = NormedSpace.exp (t • G.rates) * algebraMap ℝ (Matrix X X ℝ) (Real.exp c) := by
        rw [hmap c, Matrix.exp_diagonal, hmap (Real.exp c), Real.exp_eq_exp_ℝ]
        congr 2
        funext i
        exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : X => ℝ) i)
          (continuous_apply i) (fun _ : X => c)
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
  rw [hshift, Matrix.smul_apply, smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he (Real.exp_pos c)

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.Generator.exp_rowSum (G : MerhavCapacity.Generator X) (t : ℝ) (x : X) :
    (∑ y, NormedSpace.exp (t • G.rates) x y) = 1 := by
  let A : Matrix X X ℝ := t • G.rates
  have hA : A *ᵥ (1 : X → ℝ) = 0 := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Matrix.smul_apply, ← Finset.mul_sum, G.rowSum_zero]
  have hpow (n : ℕ) : A ^ (n + 1) *ᵥ (1 : X → ℝ) = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  change (∑ y, NormedSpace.exp A x y) = 1
  simp_rw [← (MerhavCapacity.exp_hasSum_entry A x _).tsum_eq]
  rw [← Summable.tsum_finsetSum (fun y _ => (MerhavCapacity.exp_hasSum_entry A x y).summable)]
  rw [tsum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [← Finset.mul_sum]
    have h := congrFun (hpow n) x
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
    rw [h, mul_zero]

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.balance_pow (A : Matrix X X ℝ) (g : X → ℝ)
    (hA : ∀ x y, A x y * g x = A y x * g y) (n : ℕ) (x y : X) :
    (A ^ n) x y * g x = (A ^ n) y x * g y := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      rfl
    · simp [h, Ne.symm h]
  | succ n ih =>
    conv_lhs => rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    conv_rhs => rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    calc
      _ = (A x z * g x) * (A ^ n) z y := by ring
      _ = A z x * ((A ^ n) z y * g z) := by rw [hA]; ring
      _ = _ := by rw [ih]; ring

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.Generator.exp_balance (G : MerhavCapacity.Generator X) (t : ℝ) (x y : X) :
    NormedSpace.exp (t • G.rates) x y * Real.exp (-G.energy x) =
      NormedSpace.exp (t • G.rates) y x * Real.exp (-G.energy y) := by
  let A : Matrix X X ℝ := t • G.rates
  let g (i : X) := Real.exp (-G.energy i)
  have hA (i j : X) : A i j * g i = A j i * g j := by
    simp only [A, g, Matrix.smul_apply, smul_eq_mul, mul_assoc, G.balance i j]
  change NormedSpace.exp A x y * g x = NormedSpace.exp A y x * g y
  have hy := (MerhavCapacity.exp_hasSum_entry A y x).mul_right (g y)
  have hterm :
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) y x * g y) =
        (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) x y * g x) := by
    funext n
    rw [mul_assoc, mul_assoc, MerhavCapacity.balance_pow A g hA n x y]
  rw [hterm] at hy
  exact ((MerhavCapacity.exp_hasSum_entry A x y).mul_right (g x)).unique hy

variable {X : Type*} [Fintype X] [DecidableEq X] in
/-- The matrix exponential at a nonnegative interaction time defines a physical cycle. -/
noncomputable def MerhavCapacity.Generator.cycle (G : MerhavCapacity.Generator X) (t : ℝ) (ht : 0 ≤ t) : MerhavCapacity.Cycle X where
  kernel := NormedSpace.exp (t • G.rates)
  energy := G.energy
  stochastic := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨MerhavCapacity.Generator.exp_nonneg G t ht, MerhavCapacity.Generator.exp_rowSum G t⟩

variable {X : Type*} [Fintype X] [DecidableEq X] in
private theorem MerhavCapacity.exp_half_mul_exp_half (G : MerhavCapacity.Generator X) (t : ℝ) :
    NormedSpace.exp ((t / 2) • G.rates) * NormedSpace.exp ((t / 2) • G.rates) =
      NormedSpace.exp (t • G.rates) := by
  let A : Matrix X X ℝ := (t / 2) • G.rates
  change NormedSpace.exp A * NormedSpace.exp A = _
  rw [← Matrix.exp_add_of_commute A A (Commute.refl A)]
  congr 1
  simp [A, ← add_smul, show t / 2 + t / 2 = t by ring]

variable {X : Type*} [Fintype X] [DecidableEq X] in
variable [Nonempty X] in
/-- The finite-time ratchet has the source endpoint and the minimum Gibbs diagonal floor. -/
noncomputable def MerhavCapacity.Generator.ratchet (G : MerhavCapacity.Generator X) (t : ℝ) (ht : 0 ≤ t) : MerhavCapacity.Ratchet X := by
  let square := MerhavCapacity.Ratchet.ofHalfTime (G.cycle (t / 2) (by positivity))
    (MerhavCapacity.Generator.exp_balance G (t / 2))
  have hk : square.kernel = NormedSpace.exp (t • G.rates) := MerhavCapacity.exp_half_mul_exp_half G t
  exact
    { kernel := NormedSpace.exp (t • G.rates)
      energy := G.energy
      stochastic := (G.cycle t ht).stochastic
      balance := MerhavCapacity.Generator.exp_balance G t
      floor := square.floor
      floor_pos := square.floor_pos
      floor_le_diagonal := fun x => by rw [← hk]; exact square.floor_le_diagonal x }

variable {B : Type*} [Fintype B] [DecidableEq B] {L : ℕ} (S : Fin L → Type*) in
variable [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] in
noncomputable def MerhavCapacity.liftStages (stages : (r : Fin L) → MerhavCapacity.Ratchet (B × S r)) :
    List (MerhavCapacity.Ratchet (B × ((r : Fin L) → S r))) :=
  (List.finRange L).map fun r =>
    (stages r).lift
      ((Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt r S)).trans
        (Equiv.prodAssoc B (S r) ((j : { j // j ≠ r }) → S j)).symm)

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} in
/-- The ordered Merhav cascade has a separate finite continuous-time generator on each
block and active memory. Every other memory is retained in a cycle. -/
noncomputable def MerhavCapacity.finiteTimeStages [Nonempty A] {L : ℕ} (S : Fin L → Type*)
    [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)] [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → MerhavCapacity.Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r) :
    List (MerhavCapacity.Ratchet ((Fin m → A) × ((r : Fin L) → S r))) :=
  MerhavCapacity.liftStages S fun r => (G r).ratchet (τ r) (hτ r)

variable {A : Type*} in
/-- The first J aligned blocks of a deterministic one-sided tape. -/
def MerhavCapacity.alignedBlocks (tape : ℕ → A) (m J : ℕ) : List (Fin m → A) :=
  List.ofFn fun i : Fin J => fun j : Fin m => tape (m * i.val + j.val)

/-- A finite-time cascade with its joint initial memory law. -/
structure MerhavCapacity.Engine (A : Type u) [Fintype A] [DecidableEq A] (m : ℕ) where
  stageCount : ℕ
  memory : Fin stageCount → Type u
  [memoryFintype : ∀ r, Fintype (memory r)]
  [memoryDecidableEq : ∀ r, DecidableEq (memory r)]
  [memoryNonempty : ∀ r, Nonempty (memory r)]
  generator : (r : Fin stageCount) → MerhavCapacity.Generator ((Fin m → A) × memory r)
  time : Fin stageCount → ℝ
  time_nonneg : ∀ r, 0 ≤ time r
  initial : ((r : Fin stageCount) → memory r) → ℝ
  initial_nonneg : ∀ x, 0 ≤ initial x
  initial_sum : ∑ x, initial x = 1

variable {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ} in
instance MerhavCapacity.Engine.instMemoryFintype (E : MerhavCapacity.Engine A m) :
    ∀ r, Fintype (E.memory r) := E.memoryFintype

variable {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ} in
instance MerhavCapacity.Engine.instMemoryDecidableEq (E : MerhavCapacity.Engine A m) :
    ∀ r, DecidableEq (E.memory r) := E.memoryDecidableEq

variable {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ} in
instance MerhavCapacity.Engine.instMemoryNonempty (E : MerhavCapacity.Engine A m) :
    ∀ r, Nonempty (E.memory r) := E.memoryNonempty

/-- The class with block length m and product of memory sizes at most s. -/
noncomputable def MerhavCapacity.EngineClass (A : Type u) [Fintype A] [DecidableEq A] (m s : ℕ) :=
  {E : MerhavCapacity.Engine A m // Fintype.card ((r : Fin E.stageCount) → E.memory r) ≤ s}

variable {A : Type u} [Fintype A] [DecidableEq A] in
/-- Work in units of kT per input symbol on the first J whole blocks.
The initial block parameter is overwritten by the first load. -/
noncomputable def MerhavCapacity.Engine.workRate [Nonempty A] {m : ℕ} (E : MerhavCapacity.Engine A m) (tape : ℕ → A) (J : ℕ) : ℝ :=
  MerhavCapacity.meanWork ((MerhavCapacity.finiteTimeStages E.memory E.generator E.time E.time_nonneg).map MerhavCapacity.Ratchet.toCycle)
    (MerhavCapacity.alignedBlocks tape m J) (fun _ => Classical.choice ‹Nonempty A›) E.initial /
    ((m : ℝ) * (J : ℝ))

variable {A : Type u} [Fintype A] [DecidableEq A] in
/-- Definition 1 on aligned prefixes. The competitor may vary with J and the tape. -/
noncomputable def MerhavCapacity.classCapacity [Nonempty A] (tape : ℕ → A) (m s : ℕ) : EReal :=
  Filter.liminf (fun J : ℕ => ⨆ E : MerhavCapacity.EngineClass A m s, (E.val.workRate tape J : EReal))
    Filter.atTop

variable {A : Type u} [Fintype A] [DecidableEq A] in
/-- The outer supremum over positive block lengths and memory budgets. -/
noncomputable def MerhavCapacity.capacity [Nonempty A] (tape : ℕ → A) : EReal :=
  ⨆ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}), MerhavCapacity.classCapacity tape m s

/-- The Section 9 existential for one finite alphabet. -/
noncomputable def MerhavCapacity.AttainsCapacity (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] : Prop :=
  ∃ (m : {n : ℕ // 0 < n}) (s : {n : ℕ // 0 < n}) (E : MerhavCapacity.EngineClass A m s),
    ∀ tape : ℕ → A,
      Filter.liminf (fun J : ℕ => (E.val.workRate tape J : EReal)) Filter.atTop = MerhavCapacity.capacity tape

/-- Can one engine in one fixed resource class attain capacity on all tapes? -/
def wishpool_target_prop : Prop :=
  ∃ (A : Type) (f : Fintype A) (d : DecidableEq A) (n : Nonempty A),
    @Fintype.card A f > 1 ∧ @MerhavCapacity.AttainsCapacity A f d n

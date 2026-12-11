-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
import Mathlib.Data.List.Forall2

open scoped BigOperators Matrix

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation renaming
  Cycle → UpstreamCycle, Path → UpstreamPath, Cycle.work → upstreamCycleWork,
  pathProbability → upstreamPathProbability, pathWork → upstreamPathWork,
  tapeCycles → upstreamTapeCycles, meanWork → upstreamMeanWork,
  Generator → UpstreamGenerator, Ratchet → UpstreamRatchet,
  finiteTimeStages → upstreamFiniteTimeStages, alignedBlocks → upstreamAlignedBlocks,
  Engine → UpstreamEngine, Engine.workRate → upstreamWorkRate,
  EngineClass → UpstreamEngineClass, classCapacity → upstreamClassCapacity,
  capacity → upstreamCapacity, AttainsCapacity → UpstreamAttainsCapacity

private abbrev MerhavCapacity.SameCycle {X : Type*} [Fintype X] [DecidableEq X]
    (cycle : MerhavCapacity.Cycle X) (upstream : UpstreamCycle X) : Prop :=
  cycle.kernel = upstream.kernel ∧ cycle.energy = upstream.energy

private def MerhavCapacity.pathToUpstream (X : Type*) :
    (n : ℕ) → MerhavCapacity.Path X n ≃ UpstreamPath X n
  | 0 => Equiv.refl _
  | n + 1 => Equiv.prodCongr (Equiv.refl X) (MerhavCapacity.pathToUpstream X n)

private theorem MerhavCapacity.pathToUpstream_succ_cast {X : Type*} {n k : ℕ}
    (h : n = k) (y : X) (p : MerhavCapacity.Path X n) :
    cast (congrArg (UpstreamPath X) (congrArg Nat.succ h))
        (MerhavCapacity.pathToUpstream X (n + 1) (y, p)) =
      (y, cast (congrArg (UpstreamPath X) h) (MerhavCapacity.pathToUpstream X n p)) := by
  cases h
  rfl

private theorem MerhavCapacity.pathValues_eq {X : Type*} [Fintype X] [DecidableEq X]
    {cycles : List (MerhavCapacity.Cycle X)} {upstream : List (UpstreamCycle X)}
    (h : List.Forall₂ MerhavCapacity.SameCycle cycles upstream) :
    ∀ (x : X) (p : MerhavCapacity.Path X cycles.length),
      let q := cast (congrArg (UpstreamPath X) h.length_eq)
        (MerhavCapacity.pathToUpstream X cycles.length p)
      MerhavCapacity.pathProbability cycles x p = upstreamPathProbability upstream x q ∧
        MerhavCapacity.pathWork cycles x p = upstreamPathWork upstream x q := by
  induction h with
  | nil =>
    intro x p
    exact ⟨rfl, rfl⟩
  | @cons cycle upCycle cycles upstream hcycle hrest ih =>
    intro x p
    change X × MerhavCapacity.Path X cycles.length at p
    obtain ⟨y, tail⟩ := p
    let q := cast (congrArg (UpstreamPath X) (List.Forall₂.cons hcycle hrest).length_eq)
      (MerhavCapacity.pathToUpstream X (cycle :: cycles).length (y, tail))
    have hq : q = (y, cast (congrArg (UpstreamPath X) hrest.length_eq)
        (MerhavCapacity.pathToUpstream X cycles.length tail)) :=
      MerhavCapacity.pathToUpstream_succ_cast hrest.length_eq y tail
    change MerhavCapacity.pathProbability (cycle :: cycles) x (y, tail) =
        upstreamPathProbability (upCycle :: upstream) x q ∧
      MerhavCapacity.pathWork (cycle :: cycles) x (y, tail) =
        upstreamPathWork (upCycle :: upstream) x q
    rw [hq]
    obtain ⟨hprob, hwork⟩ := ih y tail
    constructor
    · simp only [MerhavCapacity.pathProbability, upstreamPathProbability, hcycle.1, hprob]
    · simp only [MerhavCapacity.pathWork, upstreamPathWork, MerhavCapacity.Cycle.work,
        upstreamCycleWork, hcycle.2, hwork]

private theorem MerhavCapacity.tapeCycles_rel
    {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    {stages : List (MerhavCapacity.Cycle (B × R))} {upstream : List (UpstreamCycle (B × R))}
    (h : List.Forall₂ MerhavCapacity.SameCycle stages upstream) (tape : List B) :
    List.Forall₂ MerhavCapacity.SameCycle
      (MerhavCapacity.tapeCycles stages tape) (upstreamTapeCycles upstream tape) := by
  induction tape with
  | nil => exact List.Forall₂.nil
  | cons b tape ih =>
    rw [MerhavCapacity.tapeCycles, upstreamTapeCycles]
    exact List.Forall₂.cons ⟨rfl, rfl⟩ (List.rel_append h ih)

/-- The path equivalence preserves both the joint law and the extracted work. -/
private theorem MerhavCapacity.meanWork_eq
    {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    {stages : List (MerhavCapacity.Cycle (B × R))} {upstream : List (UpstreamCycle (B × R))}
    (h : List.Forall₂ MerhavCapacity.SameCycle stages upstream)
    (tape : List B) (initialBlock : B) (μ : R → ℝ) :
    MerhavCapacity.meanWork stages tape initialBlock μ =
      upstreamMeanWork upstream tape initialBlock μ := by
  let hcycles := MerhavCapacity.tapeCycles_rel h tape
  let paths := (MerhavCapacity.pathToUpstream (B × R)
    (MerhavCapacity.tapeCycles stages tape).length).trans
      (Equiv.cast (congrArg (UpstreamPath (B × R)) hcycles.length_eq))
  unfold MerhavCapacity.meanWork upstreamMeanWork
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl R) paths) _ _ ?_
  rintro ⟨r, p⟩
  obtain ⟨hprob, hwork⟩ := MerhavCapacity.pathValues_eq hcycles (initialBlock, r) p
  change (μ r * MerhavCapacity.pathProbability (MerhavCapacity.tapeCycles stages tape)
      (initialBlock, r) p) *
        MerhavCapacity.pathWork (MerhavCapacity.tapeCycles stages tape) (initialBlock, r) p =
      (μ r * upstreamPathProbability (upstreamTapeCycles upstream tape)
        (initialBlock, r) (paths p)) *
          upstreamPathWork (upstreamTapeCycles upstream tape) (initialBlock, r) (paths p)
  exact congrArg₂ (· * ·) (congrArg (μ r * ·) hprob) hwork

private def MerhavCapacity.generatorToUpstream {X : Type*} [Fintype X] [DecidableEq X]
    (G : MerhavCapacity.Generator X) : UpstreamGenerator X where
  rates := G.rates
  energy := G.energy
  offDiagonal_nonneg := G.offDiagonal_nonneg
  rowSum_zero := G.rowSum_zero
  balance := G.balance

private def MerhavCapacity.generatorFromUpstream {X : Type*} [Fintype X] [DecidableEq X]
    (G : UpstreamGenerator X) : MerhavCapacity.Generator X where
  rates := G.rates
  energy := G.energy
  offDiagonal_nonneg := G.offDiagonal_nonneg
  rowSum_zero := G.rowSum_zero
  balance := G.balance

private theorem MerhavCapacity.stageCycles_rel
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m L : ℕ}
    (S : Fin L → Type*) [∀ r, Fintype (S r)] [∀ r, DecidableEq (S r)]
    [∀ r, Nonempty (S r)]
    (G : (r : Fin L) → MerhavCapacity.Generator ((Fin m → A) × S r))
    (τ : Fin L → ℝ) (hτ : ∀ r, 0 ≤ τ r) :
    List.Forall₂ MerhavCapacity.SameCycle
      ((MerhavCapacity.finiteTimeStages S G τ hτ).map (fun stage => stage.toCycle))
      ((upstreamFiniteTimeStages S (fun r => MerhavCapacity.generatorToUpstream (G r)) τ hτ).map
        (fun stage => stage.toCycle)) := by
  let B := Fin m → A
  let split (r : Fin L) :
      (B × ((i : Fin L) → S i)) ≃ (B × S r) × ((j : { j // j ≠ r }) → S j) :=
    (Equiv.prodCongr (Equiv.refl B) (Equiv.piSplitAt r S)).trans
      (Equiv.prodAssoc B (S r) ((j : { j // j ≠ r }) → S j)).symm
  change List.Forall₂ MerhavCapacity.SameCycle
    (((List.finRange L).map (fun r => ((G r).ratchet (τ r) (hτ r)).lift (split r))).map
      (fun (stage : MerhavCapacity.Ratchet _) => stage.toCycle))
    (((List.finRange L).map (fun r =>
      ((MerhavCapacity.generatorToUpstream (G r)).ratchet (τ r) (hτ r)).lift (split r))).map
        (fun (stage : UpstreamRatchet _) => stage.toCycle))
  simp only [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro r _
  exact ⟨rfl, rfl⟩

universe u

private def MerhavCapacity.engineToUpstream
    {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ}
    (E : MerhavCapacity.Engine A m) : UpstreamEngine A m where
  stageCount := E.stageCount
  memory := E.memory
  memoryFintype := E.memoryFintype
  memoryDecidableEq := E.memoryDecidableEq
  memoryNonempty := E.memoryNonempty
  generator r := MerhavCapacity.generatorToUpstream (E.generator r)
  time := E.time
  time_nonneg := E.time_nonneg
  initial := E.initial
  initial_nonneg := E.initial_nonneg
  initial_sum := E.initial_sum

private def MerhavCapacity.engineFromUpstream
    {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ}
    (E : UpstreamEngine A m) : MerhavCapacity.Engine A m where
  stageCount := E.stageCount
  memory := E.memory
  memoryFintype := E.memoryFintype
  memoryDecidableEq := E.memoryDecidableEq
  memoryNonempty := E.memoryNonempty
  generator r := MerhavCapacity.generatorFromUpstream (E.generator r)
  time := E.time
  time_nonneg := E.time_nonneg
  initial := E.initial
  initial_nonneg := E.initial_nonneg
  initial_sum := E.initial_sum

private theorem MerhavCapacity.engine_roundtrip
    {A : Type u} [Fintype A] [DecidableEq A] {m : ℕ} (E : UpstreamEngine A m) :
    MerhavCapacity.engineToUpstream (MerhavCapacity.engineFromUpstream E) = E := by
  cases E
  rfl

private theorem MerhavCapacity.workRate_eq
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ}
    (E : MerhavCapacity.Engine A m) (tape : ℕ → A) (J : ℕ) :
    E.workRate tape J = upstreamWorkRate (MerhavCapacity.engineToUpstream E) tape J := by
  have h := MerhavCapacity.stageCycles_rel E.memory E.generator E.time E.time_nonneg
  have hmean := MerhavCapacity.meanWork_eq h (MerhavCapacity.alignedBlocks tape m J)
    (fun _ => Classical.choice ‹Nonempty A›) E.initial
  exact congrArg (fun work : ℝ => work / ((m : ℝ) * (J : ℝ))) hmean

/-- In both directions the engine conversion preserves the joint memory bound. -/
private theorem MerhavCapacity.classCapacity_eq
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (tape : ℕ → A) (m s : ℕ) :
    MerhavCapacity.classCapacity tape m s = upstreamClassCapacity tape m s := by
  unfold MerhavCapacity.classCapacity upstreamClassCapacity
  refine congrArg (fun rates : ℕ → EReal => Filter.liminf rates Filter.atTop) ?_
  funext J
  apply le_antisymm
  · apply iSup_le
    intro E
    let F : UpstreamEngineClass A m s :=
      ⟨MerhavCapacity.engineToUpstream E.val, E.property⟩
    exact le_iSup_of_le F (le_of_eq (congrArg (fun w : ℝ => (w : EReal))
      (MerhavCapacity.workRate_eq E.val tape J)))
  · apply iSup_le
    intro F
    let E : MerhavCapacity.EngineClass A m s :=
      ⟨MerhavCapacity.engineFromUpstream F.val, F.property⟩
    have hrate := MerhavCapacity.workRate_eq E.val tape J
    have hround : MerhavCapacity.engineToUpstream E.val = F.val :=
      MerhavCapacity.engine_roundtrip F.val
    rw [hround] at hrate
    exact le_iSup_of_le E (le_of_eq (congrArg (fun w : ℝ => (w : EReal)) hrate.symm))

private theorem MerhavCapacity.capacity_eq
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A] (tape : ℕ → A) :
    MerhavCapacity.capacity tape = upstreamCapacity tape := by
  unfold MerhavCapacity.capacity upstreamCapacity
  exact iSup_congr fun m => iSup_congr fun s => MerhavCapacity.classCapacity_eq tape m s

private theorem MerhavCapacity.attainsCapacity_toUpstream
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (h : MerhavCapacity.AttainsCapacity A) : UpstreamAttainsCapacity A := by
  rcases h with ⟨m, s, E, hE⟩
  let F : UpstreamEngineClass A m s :=
    ⟨MerhavCapacity.engineToUpstream E.val, E.property⟩
  refine ⟨m, s, F, fun tape => ?_⟩
  have hrate (J : ℕ) : E.val.workRate tape J = upstreamWorkRate F.val tape J :=
    MerhavCapacity.workRate_eq E.val tape J
  simpa only [hrate, MerhavCapacity.capacity_eq] using hE tape

/-- The answer to Merhav's fixed-engine attainment question is negative. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation.result
  rcases h with ⟨A, f, d, n, hA, hE⟩
  exact ⟨A, f, d, n, hA, @MerhavCapacity.attainsCapacity_toUpstream A f d n hE⟩

-- trureturing-ref: 6f26302efe1eebff1dffa3247566146fd76a0698
import Target
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
Four-arm tree counterexample for the frozen statement.
Adapted from D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol.lean
at 6f26302efe1eebff1dffa3247566146fd76a0698.
-/

private abbrev KowalVertex := Fin 9
private abbrev KowalArm := Fin 4

private def kowalCenter : KowalVertex := 0

private def kowalMiddle (a : KowalArm) : KowalVertex := ⟨2 * a.val + 1, by omega⟩

private def kowalTip (a : KowalArm) : KowalVertex := ⟨2 * a.val + 2, by omega⟩

private def kowalParent (v : KowalVertex) : KowalVertex :=
  if v.val % 2 = 1 then 0 else ⟨v.val - 1, by omega⟩

/-- The four length-two arms are indexed A, B, C, D. -/
private def kowalTree : SimpleGraph KowalVertex where
  Adj u v := u ≠ v ∧ (kowalParent u = v ∨ kowalParent v = u)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel kowalTree.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (kowalParent u = v ∨ kowalParent v = u)))

private def OnArm (a : KowalArm) (v : KowalVertex) : Prop := v = kowalMiddle a ∨ v = kowalTip a

private instance (a : KowalArm) (v : KowalVertex) : Decidable (OnArm a v) :=
  inferInstanceAs (Decidable (v = kowalMiddle a ∨ v = kowalTip a))

private abbrev KowalMove := kowalGraphMove kowalTree

private instance (u v : KowalVertex) : Decidable (KowalMove u v) :=
  inferInstanceAs (Decidable (u = v ∨ kowalTree.Adj u v))

/-- The robber first moves from `u` to `v` with the cop at `c`, then the cop moves to `d`. -/
private def SurvivesRound (c d u v : KowalVertex) : Prop := KowalMove u v ∧ v ≠ c ∧ v ≠ d

private instance (c d u v : KowalVertex) : Decidable (SurvivesRound c d u v) :=
  inferInstanceAs (Decidable (KowalMove u v ∧ v ≠ c ∧ v ≠ d))

private theorem sweep_first :
    ∀ (a : KowalArm) (u v : KowalVertex), OnArm a u →
      SurvivesRound kowalCenter (kowalMiddle a) u v → v = kowalTip a := by decide

private theorem sweep_second :
    ∀ (a : KowalArm) (v : KowalVertex), ¬ SurvivesRound (kowalMiddle a) (kowalTip a) (kowalTip a) v := by decide

private theorem cleared_before_return :
    ∀ (u v : KowalVertex), SurvivesRound (kowalTip 1) (kowalMiddle 1) u v → ¬ OnArm 1 v := by decide

private theorem cleared_at_return :
    ∀ (u v : KowalVertex), ¬ OnArm 1 u → SurvivesRound (kowalMiddle 1) kowalCenter u v →
      ¬ OnArm 1 v := by decide

private theorem arm_after_return :
    ∀ v : KowalVertex, v ≠ kowalCenter → ¬ OnArm 1 v → OnArm 3 v ∨ OnArm 0 v ∨ OnArm 2 v := by
  decide

/-- A choice encodes the two fair bits in the order D, A, A, C by their final arm labels.
The first bit selects the B occurrence. -/
private abbrev KowalChoice := Fin 4

private def firstTip (q : KowalChoice) : ℕ := if q.val < 2 then 6 else 14

private def lastTip (q : KowalChoice) : ℕ := if q = 0 then 2 else if q = 3 then 18 else 10

private def lastArm (q : KowalChoice) : KowalArm := if q = 0 then 3 else if q = 3 then 2 else 0

private def approach (start dest t : ℕ) : ℕ :=
  if start ≤ dest then min (start + t) dest else max (start - t) dest

/-- Patrol indices of a trial, padded by stays at index 10 to fill 16 moves. -/
private def trialIndex (q : KowalChoice) (t : ℕ) : ℕ :=
  if t ≤ 4 then approach 10 (firstTip q) t
  else if t ≤ 8 then approach (firstTip q) (lastTip q) (t - 4)
  else approach (lastTip q) 10 (t - 8)

/-- The fixed excursion walk D, B, A, B, C, starting and ending at the centre. -/
private def kowalPatrol (i : ℕ) : KowalVertex :=
  if i % 4 = 0 then kowalCenter
  else
    let a : KowalArm := if i < 4 then 3 else if i < 8 then 1 else if i < 12 then 0
      else if i < 16 then 1 else 2
    if i % 4 = 2 then kowalTip a else kowalMiddle a

/-- The physical cop vertex, which is public. -/
private def trialCop (q : KowalChoice) (t : ℕ) : KowalVertex := kowalPatrol (trialIndex q t)

private theorem trial_prefix :
    ∀ (q q' : KowalChoice) (t : Fin 7), trialCop q t.val = trialCop q' t.val := by decide

private theorem trial_turns :
    ∀ q : KowalChoice, trialCop q 4 = kowalTip 1 ∧ trialCop q 5 = kowalMiddle 1 ∧
      trialCop q 6 = kowalCenter ∧ trialCop q 7 = kowalMiddle (lastArm q) ∧
      trialCop q 8 = kowalTip (lastArm q) := by decide

private abbrev KowalStrategy := kowalObservedStrategy KowalVertex

private theorem history_eq {V : Type*} (σ : kowalObservedStrategy V) (c d : ℕ → V)
    (h : List V × List V) {n : ℕ} (heq : ∀ t ≤ n, c t = d t) :
    kowalHistory σ c h n = kowalHistory σ d h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kowalHistory, kowalHistory, heq _ (Nat.le_refl _)]
    rw [ih fun t ht => heq t (Nat.le_trans ht (Nat.le_succ _))]

/-- Every observed history has at least one completion of the two cop choices for
which the robber cannot survive the first eight rounds. -/
private theorem trial_has_capture (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) :
    ∃ q : KowalChoice, ¬ ∀ t < 8,
      SurvivesRound (trialCop q t) (trialCop q (t + 1))
        (kowalRobberAt σ (trialCop q) h t) (kowalRobberAt σ (trialCop q) h (t + 1)) := by
  let r (q : KowalChoice) := kowalRobberAt σ (trialCop q) h
  by_contra! hall
  have hsame (q : KowalChoice) : r q 6 = r 0 6 := by
    unfold r kowalRobberAt
    rw [history_eq _ _ _ _ (fun t ht => trial_prefix q 0 ⟨t, by omega⟩),
      show trialCop q 0 = trialCop 0 0 from trial_prefix q 0 0]
  have turns := trial_turns (0 : KowalChoice)
  have h4 := hall 0 4 (by decide)
  have h5 := hall 0 5 (by decide)
  change SurvivesRound (trialCop 0 4) (trialCop 0 5) (r 0 4) (r 0 5) at h4
  change SurvivesRound (trialCop 0 5) (trialCop 0 6) (r 0 5) (r 0 6) at h5
  rw [turns.1, turns.2.1] at h4
  rw [turns.2.1, turns.2.2.1] at h5
  have hb := cleared_at_return _ _ (cleared_before_return _ _ h4) h5
  have hcatch (q : KowalChoice) (ha : OnArm (lastArm q) (r 0 6)) : False := by
    have h6 := hall q 6 (by decide)
    have h7 := hall q 7 (by decide)
    change SurvivesRound (trialCop q 6) (trialCop q 7) (r q 6) (r q 7) at h6
    change SurvivesRound (trialCop q 7) (trialCop q 8) (r q 7) (r q 8) at h7
    have hq := (trial_turns q).2.2
    rw [hq.1, hq.2.1] at h6
    rw [hq.2.1, hq.2.2] at h7
    rw [sweep_first _ _ _ (hsame q ▸ ha) h6] at h7
    exact sweep_second _ _ h7
  rcases arm_after_return _ h5.2.2 hb with hd | ha | hc
  · exact hcatch 0 hd
  · exact hcatch 1 ha
  · exact hcatch 3 hc

private def Survives (σ : KowalStrategy) (c : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (n : ℕ) : Prop :=
  ∀ t < n, SurvivesRound (c t) (c (t + 1)) (kowalRobberAt σ c h t) (kowalRobberAt σ c h (t + 1))

private def SurvivesTrial (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) (q : KowalChoice) : Prop :=
  Survives σ (trialCop q) h 16

private def SurvivesTrials (σ : KowalStrategy) :
    (h : List KowalVertex × List KowalVertex) → (n : ℕ) → (Fin n → KowalChoice) → Prop
  | _, 0, _ => True
  | h, n + 1, qs => SurvivesTrial σ h (qs 0) ∧
      SurvivesTrials σ (kowalHistory σ (trialCop (qs 0)) h 16) n (Fin.tail qs)

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter

private noncomputable def goodTrialPrefixes (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex)
    (n : ℕ) : Finset (Fin n → KowalChoice) :=
  by classical exact Finset.univ.filter (SurvivesTrials σ h n)

private theorem good_card (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) (n : ℕ) :
    (goodTrialPrefixes σ h n).card ≤ 3 ^ n := by
  classical
  rw [goodTrialPrefixes, ← Fintype.card_subtype]
  induction n generalizing h with
  | zero => exact (Fintype.card_subtype_le _).trans (by simp)
  | succ n ih =>
    let Heads := {q // SurvivesTrial σ h q}
    let Tails (q : Heads) := {w // SurvivesTrials σ (kowalHistory σ (trialCop q.val) h 16) n w}
    have embed : Fintype.card {w // SurvivesTrials σ h (n + 1) w} ≤
        Fintype.card (Σ q : Heads, Tails q) := by
      apply Fintype.card_le_of_injective
        (fun w => ⟨⟨w.val 0, w.property.1⟩, ⟨Fin.tail w.val, w.property.2⟩⟩)
      intro u v huv
      have hw := congrArg
        (fun x : Σ q : Heads, Tails q =>
          Fin.cons (α := fun _ : Fin (n + 1) => KowalChoice) x.1.val x.2.val) huv
      exact Subtype.ext (by simpa only [Fin.cons_self_tail] using hw)
    have heads : Fintype.card Heads ≤ 3 := by
      obtain ⟨q, hq⟩ := trial_has_capture σ h
      have hbad : ¬ SurvivesTrial σ h q := fun hs => hq fun t ht => hs t (by omega)
      have hlt := Fintype.card_subtype_lt hbad
      change Fintype.card Heads < Fintype.card KowalChoice at hlt
      simp only [Fintype.card_fin] at hlt
      omega
    calc
      _ ≤ Fintype.card (Σ q : Heads, Tails q) := embed
      _ = ∑ q : Heads, Fintype.card (Tails q) := Fintype.card_sigma
      _ ≤ ∑ _q : Heads, 3 ^ n := Finset.sum_le_sum (fun q _ => ih _)
      _ ≤ 3 ^ (n + 1) := by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left (3 ^ n) heads

/-- Each coordinate represents a pair of independent fair bits. -/
private noncomputable def kowalLaw : Measure (ℕ → KowalChoice) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set KowalChoice))

private instance : IsProbabilityMeasure kowalLaw := by
  unfold kowalLaw
  infer_instance

private def trialCylinder {n : ℕ} (w : Fin n → KowalChoice) : Set (ℕ → KowalChoice) :=
  (↑(Finset.range n) : Set ℕ).pi (fun i => if hi : i < n then {w ⟨i, hi⟩} else Set.univ)

private theorem kowal_trial_mem_cylinder {n : ℕ} (w : Fin n → KowalChoice) (ω : ℕ → KowalChoice) :
    ω ∈ trialCylinder w ↔ (fun i : Fin n => ω i.val) = w := by
  constructor
  · intro h
    funext i
    have hi := h i.val (Finset.mem_range.mpr i.isLt)
    simpa only [dite_eq_left i.isLt, Set.mem_singleton_iff] using hi
  · intro h i hi
    have hi' := Finset.mem_range.mp hi
    simpa only [dite_eq_left hi', Set.mem_singleton_iff] using congrFun h ⟨i, hi'⟩

private theorem law_cylinder {n : ℕ} (w : Fin n → KowalChoice) :
    kowalLaw (trialCylinder w) = (1 / 4 : ℝ≥0∞) ^ n := by
  have hm (i : ℕ) (hi : i ∈ Finset.range n) :
      MeasurableSet (if hi : i < n then ({w ⟨i, hi⟩} : Set KowalChoice) else Set.univ) := by
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    exact measurableSet_singleton _
  rw [kowalLaw, trialCylinder, Measure.infinitePi_pi _ hm]
  calc
    _ = ∏ _i ∈ Finset.range n, (1 / 4 : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      have h := uniformOn_apply_finset (s := (Finset.univ : Finset KowalChoice))
        (t := {w ⟨i, Finset.mem_range.mp hi⟩})
      simpa using h
    _ = _ := by simp

private def TrialSurvivalEvent (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex)
    (n : ℕ) : Set (ℕ → KowalChoice) :=
  {ω | SurvivesTrials σ h n (fun i => ω i.val)}

private theorem survival_event_eq (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) (n : ℕ) :
    TrialSurvivalEvent σ h n = ⋃ w ∈ goodTrialPrefixes σ h n, trialCylinder w := by
  classical
  ext ω
  simp only [TrialSurvivalEvent, Set.mem_ofPred_eq, Set.mem_iUnion, kowal_trial_mem_cylinder,
    goodTrialPrefixes, Finset.mem_filter_univ]
  constructor
  · intro hw
    exact ⟨_, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw

private theorem survival_probability (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) (n : ℕ) :
    kowalLaw (TrialSurvivalEvent σ h n) ≤ (3 / 4 : ℝ≥0∞) ^ n := by
  rw [survival_event_eq]
  calc
    _ ≤ ∑ w ∈ goodTrialPrefixes σ h n, kowalLaw (trialCylinder w) := measure_biUnion_finset_le _ _
    _ = (↑(goodTrialPrefixes σ h n).card : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n := by
      simp only [law_cylinder, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 / 4 : ℝ≥0∞) ^ n := by
      rw [show (3 / 4 : ℝ≥0∞) = 3 * (1 / 4) by simp [div_eq_mul_inv], mul_pow]
      exact mul_le_mul' (by exact_mod_cast good_card σ h n) le_rfl

private theorem trials_almostSure (σ : KowalStrategy) (h : List KowalVertex × List KowalVertex) :
    ∀ᵐ ω ∂kowalLaw, ∃ n, ω ∉ TrialSurvivalEvent σ h n := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have ht : Tendsto (fun n : ℕ => (3 / 4 : ℝ≥0∞) ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.div_lt_iff]; all_goals norm_num)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  apply Eventually.of_forall
  intro n
  refine le_trans (measure_mono ?_) (survival_probability σ h n)
  intro ω hω
  by_contra hn
  exact hω ⟨n, hn⟩

private def PatrolStep := kowalIndexStep 20

/-- The finite walk is fixed before the robber chooses its initial vertex. -/
private theorem patrol_walk : ∀ i : Fin 20, kowalTree.Adj (kowalPatrol i.val) (kowalPatrol (i.val + 1)) := by
  decide

private theorem trial_legal :
    ∀ (q : KowalChoice) (t : Fin 16), PatrolStep (trialIndex q t.val) (trialIndex q (t.val + 1)) := by
  unfold PatrolStep kowalIndexStep
  decide

private theorem trial_endpoints : ∀ q : KowalChoice, trialIndex q 0 = 10 ∧ trialIndex q 16 = 10 := by
  decide

/-- Walk forward to A before beginning the trials. -/
private def initialCop (t : ℕ) : KowalVertex := kowalPatrol t

private def initialHistory (r : KowalVertex) : List KowalVertex × List KowalVertex := ([kowalPatrol 0], [r])

private def LegalStrategy := kowalLegalStrategyFor kowalTree

private theorem patrol_moves {V : Type*} {G : SimpleGraph V} {length : ℕ}
    {walk : ℕ → V} {indices : ℕ → ℕ}
    (hw : ∀ i < length, G.Adj (walk i) (walk (i + 1)))
    (hi : kowalFollowsPatrol length indices) :
    ∀ t, kowalGraphMove G ((walk ∘ indices) t) ((walk ∘ indices) (t + 1)) := by
  intro t
  obtain ⟨hcur, hnext, hstay | hfwd | hbwd⟩ := hi.2 t
  · exact Or.inl (congrArg walk hstay.symm)
  · exact Or.inr (by simpa only [Function.comp_apply, hfwd] using hw (indices t) (by omega))
  · exact Or.inr (by simpa only [Function.comp_apply, hbwd] using
      (hw (indices (t + 1)) (by omega)).symm)

private theorem robber_moves (σ : KowalStrategy) (hσ : LegalStrategy σ) (c : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (hn : h.2 ≠ []) (t : ℕ) :
    KowalMove (kowalRobberAt σ c h t) (kowalRobberAt σ c h (t + 1)) := by
  have hn' : (kowalHistory σ c h t).2 ≠ [] := by
    cases t with
    | zero => exact hn
    | succ t => simp [kowalHistory, kowalRobberStep]
  generalize hh : kowalHistory σ c h t = p at hn' ⊢
  rcases p with ⟨cs, rs⟩
  cases rs with
  | nil => exact (hn' rfl).elim
  | cons r rs =>
    have eq : kowalHistory σ c h (t + 1) =
        kowalRobberStep σ (c (t + 1)) (cs, r :: rs) := by rw [kowalHistory, hh]
    simpa only [kowalRobberAt, hh, eq, kowalRobberStep, List.headD_cons] using hσ cs rs r

/-- A collision is evaluated after the robber's move and after the cop's move. -/
private def Collision (σ : KowalStrategy) (c : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (n : ℕ) : Prop :=
  ∃ t < n, kowalRobberAt σ c h (t + 1) = c t ∨ kowalRobberAt σ c h (t + 1) = c (t + 1)

private theorem collision_iff (σ : KowalStrategy) (hσ : LegalStrategy σ) (c : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (hn : h.2 ≠ []) (n : ℕ) :
    Collision σ c h n ↔ ¬ Survives σ c h n := by
  constructor
  · rintro ⟨t, ht, hc | hc⟩ hs
    · exact (hs t ht).2.1 hc
    · exact (hs t ht).2.2 hc
  · intro hsurvive
    by_contra hcollision
    apply hsurvive
    intro t ht
    exact ⟨robber_moves σ hσ c h hn t,
      fun hc => hcollision ⟨t, ht, Or.inl hc⟩, fun hc => hcollision ⟨t, ht, Or.inr hc⟩⟩

private def CollisionTrials (σ : KowalStrategy) :
    (h : List KowalVertex × List KowalVertex) → (n : ℕ) → (Fin n → KowalChoice) → Prop
  | _, 0, _ => False
  | h, n + 1, qs => Collision σ (trialCop (qs 0)) h 16 ∨
      CollisionTrials σ (kowalHistory σ (trialCop (qs 0)) h 16) n (Fin.tail qs)

private theorem collisionTrials_iff (σ : KowalStrategy) (hσ : LegalStrategy σ)
    (h : List KowalVertex × List KowalVertex) (hn : h.2 ≠ []) (n : ℕ) (qs : Fin n → KowalChoice) :
    CollisionTrials σ h n qs ↔ ¬ SurvivesTrials σ h n qs := by
  induction n generalizing h with
  | zero => simp [CollisionTrials, SurvivesTrials]
  | succ n ih =>
    rw [CollisionTrials, SurvivesTrials, SurvivesTrial, collision_iff σ hσ _ _ hn,
      ih _ (by simp [kowalHistory, kowalRobberStep]), not_and_or]

/-- Capture before completion of the first `n` trials, within `10 + 16 * n` cop moves.
The history includes the initial placement and every move of both players. -/
private def CapturedThrough (σ : KowalStrategy) (r : KowalVertex) (n : ℕ) (ω : ℕ → KowalChoice) : Prop :=
  r = kowalPatrol 0 ∨ Collision σ initialCop (initialHistory r) 10 ∨
    CollisionTrials σ (kowalHistory σ initialCop (initialHistory r) 10) n (fun i => ω i.val)

/-- A finite instance of capture, including capture on placement. -/
private def Captured (σ : KowalStrategy) (r : KowalVertex) (ω : ℕ → KowalChoice) : Prop :=
  ∃ n, CapturedThrough σ r n ω

private theorem capturedThrough_of_failure (σ : KowalStrategy) (hσ : LegalStrategy σ)
    (r : KowalVertex) (n : ℕ) (ω : ℕ → KowalChoice)
    (hn : ω ∉ TrialSurvivalEvent σ (kowalHistory σ initialCop (initialHistory r) 10) n) :
    CapturedThrough σ r n ω :=
  Or.inr (Or.inr ((collisionTrials_iff σ hσ _ (by simp [kowalHistory, kowalRobberStep]) n _).mpr hn))

private theorem almostSure_capture (σ : KowalStrategy) (hσ : LegalStrategy σ) (r : KowalVertex) :
    ∀ᵐ ω ∂kowalLaw, Captured σ r ω := by
  filter_upwards [trials_almostSure σ (kowalHistory σ initialCop (initialHistory r) 10)] with ω hω
  obtain ⟨n, hn⟩ := hω
  exact ⟨n, capturedThrough_of_failure σ hσ r n ω hn⟩

/-- The strategy's patrol starts at index zero, has twenty edges, and each
sixteen-move trial starts and ends at index ten. -/
private def LegalPatrol : Prop :=
    (∀ i < 20, kowalTree.Adj (kowalPatrol i) (kowalPatrol (i + 1))) ∧
    (∀ t < 10, PatrolStep t (t + 1)) ∧
    (∀ q, trialIndex q 0 = 10 ∧ trialIndex q 16 = 10 ∧
      ∀ t < 16, PatrolStep (trialIndex q t) (trialIndex q (t + 1)))

private theorem legal_fixed_patrol : LegalPatrol := by
  refine ⟨fun i hi => patrol_walk ⟨i, hi⟩, ?_, ?_⟩
  · intro t ht
    exact ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩
  · exact fun q => ⟨(trial_endpoints q).1, (trial_endpoints q).2,
      fun t ht => trial_legal q ⟨t, ht⟩⟩


private theorem root_routes : ∀ v : KowalVertex,
    v = kowalCenter ∨ kowalTree.Adj v kowalCenter ∨ (kowalTree.Adj v (kowalParent v) ∧ kowalTree.Adj (kowalParent v) kowalCenter) := by
  decide

private theorem far_unique_neighbor : ∀ u v : KowalVertex,
    u ≠ kowalCenter → ¬ kowalTree.Adj u kowalCenter → kowalTree.Adj u v → v = kowalParent u := by decide

private theorem tree_connected : kowalTree.Connected := by
  have root (v : KowalVertex) : kowalTree.Reachable v kowalCenter := by
    rcases root_routes v with hv | hv | ⟨h₁, h₂⟩
    · subst v
      rfl
    · exact hv.reachable
    · exact h₁.reachable.trans h₂.reachable
  exact ⟨fun u v => (root u).trans (root v).symm⟩

private theorem tree_isTree : kowalTree.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨tree_connected, ?_⟩
  have hc : kowalTree.edgeFinset.card = 8 := by decide
  rw [Nat.card_eq_fintype_card (α := KowalVertex), Nat.card_eq_fintype_card (α := kowalTree.edgeSet),
    ← SimpleGraph.edgeFinset_card, hc, Fintype.card_fin]

private abbrev degreeIn := kowalInducedDegree kowalTree

private theorem degreeIn_eq {s : Finset KowalVertex} (v : (s : Set KowalVertex)) :
    (kowalTree.induce (s : Set KowalVertex)).degree v = degreeIn s v := by
  unfold SimpleGraph.degree degreeIn kowalInducedDegree
  calc
    _ = (((kowalTree.induce (s : Set KowalVertex)).neighborFinset v).map
        (Function.Embedding.subtype (· ∈ (s : Set KowalVertex)))).card := by rw [Finset.card_map]
    _ = _ := by
      congr 1
      ext w
      simp [and_comm]

private theorem origin_is_center {s : Finset KowalVertex} {o : (s : Set KowalVertex)}
    (h : (kowalTree.induce (s : Set KowalVertex)).degree o = 3) : o.val = kowalCenter := by
  have hle : degreeIn s o.val ≤ degreeIn Finset.univ o.val :=
    Finset.card_le_card fun _ hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← degreeIn_eq o, h] at hle
  exact (show ∀ v : KowalVertex, 3 ≤ degreeIn Finset.univ v → v = kowalCenter by decide) _ hle

private theorem far_parent_mem {s : Finset KowalVertex} (hc : kowalCenter ∈ s)
    (ht : (kowalTree.induce (s : Set KowalVertex)).Connected) (v : (s : Set KowalVertex))
    (hv : v.val ≠ kowalCenter) (hna : ¬ kowalTree.Adj v.val kowalCenter) : kowalParent v.val ∈ s := by
  obtain ⟨p⟩ := ht v ⟨kowalCenter, hc⟩
  have hne : v ≠ (⟨kowalCenter, hc⟩ : (s : Set KowalVertex)) :=
    fun e => hv (congrArg Subtype.val e)
  have he := far_unique_neighbor v.val p.snd.val hv hna (p.adj_snd (p.not_nil_of_ne hne))
  rw [← he]
  exact p.snd.property

private theorem induced_dist_le_two {s : Finset KowalVertex} (o v : (s : Set KowalVertex))
    (ho : o.val = kowalCenter) (ht : (kowalTree.induce (s : Set KowalVertex)).Connected) :
    (kowalTree.induce (s : Set KowalVertex)).dist o v ≤ 2 := by
  rcases root_routes v.val with hv | ha | ⟨ha, hb⟩
  · have eq : v = o := Subtype.ext (hv.trans ho.symm)
    simp [eq]
  · have ha' : (kowalTree.induce (s : Set KowalVertex)).Adj v o := by simpa [ho] using ha
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha'.symm]
    decide
  · by_cases hnear : v.val = kowalCenter ∨ kowalTree.Adj v.val kowalCenter
    · rcases hnear with hv | hvc
      · have eq : v = o := Subtype.ext (hv.trans ho.symm)
        simp [eq]
      · have ha' : (kowalTree.induce (s : Set KowalVertex)).Adj v o := by simpa [ho] using hvc
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha'.symm]
        decide
    · push Not at hnear
      let w : (s : Set KowalVertex) :=
        ⟨kowalParent v.val, far_parent_mem (ho ▸ o.property) ht v hnear.1 hnear.2⟩
      have hvw : (kowalTree.induce (s : Set KowalVertex)).Adj v w := ha
      have hwo : (kowalTree.induce (s : Set KowalVertex)).Adj w o := by simpa [w, ho] using hb
      exact SimpleGraph.dist_le (.cons hwo.symm (.cons hvw.symm .nil))

private abbrev IsTriod := kowalGraphTriod kowalTree

private abbrev TriodSize := kowalGraphTriodSize kowalTree

private abbrev TriodEccentricity := kowalGraphTriodEccentricity kowalTree

private theorem missing_arm {s : Finset KowalVertex} (hd : degreeIn s kowalCenter = 3) :
    ∃ a : KowalArm, kowalMiddle a ∉ s := by
  by_contra! h
  have hmid : ∀ a : KowalArm, kowalTree.Adj kowalCenter (kowalMiddle a) := by decide
  have hs : (Finset.univ.image kowalMiddle) ⊆ s.filter (kowalTree.Adj kowalCenter) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨h a, hmid a⟩
  have hl := Finset.card_le_card hs
  change (Finset.univ.image kowalMiddle).card ≤ degreeIn s kowalCenter at hl
  rw [hd, show (Finset.univ.image kowalMiddle).card = 4 by decide] at hl
  omega

private theorem tip_neighbors : ∀ (a : KowalArm) (v : KowalVertex),
    KowalMove (kowalTip a) v → v = kowalMiddle a ∨ v = kowalTip a := by decide

private theorem ambient_dist_le_two (v : KowalVertex) : kowalTree.dist v kowalCenter ≤ 2 := by
  rcases root_routes v with rfl | h | ⟨ha, hb⟩
  · simp
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
    decide
  · exact SimpleGraph.dist_le (.cons ha (.cons hb .nil))

private theorem triod_eccentricity_two {s : Finset KowalVertex} {o : (s : Set KowalVertex)}
    (ht : IsTriod s o) : TriodEccentricity s 2 := by
  have ho := origin_is_center ht.2.1
  have hc : kowalCenter ∈ s := ho ▸ o.property
  have hd := (degreeIn_eq o).symm.trans ht.2.1
  rw [ho] at hd
  obtain ⟨a, ha⟩ := missing_arm hd
  have hf : ∀ a : KowalArm, kowalTip a ≠ kowalCenter ∧ ¬kowalTree.Adj (kowalTip a) kowalCenter ∧
      kowalParent (kowalTip a) = kowalMiddle a := by decide
  have htip : kowalTip a ∉ s := by
    intro h
    have hp := far_parent_mem hc ht.1.connected ⟨kowalTip a, h⟩ (hf a).1 (hf a).2.1
    exact ha ((hf a).2.2 ▸ hp)
  refine ⟨fun u => ⟨kowalCenter, hc, ambient_dist_le_two u⟩, kowalTip a, ?_⟩
  intro v hv
  have hnm : ¬ KowalMove (kowalTip a) v := by
    intro hm
    rcases tip_neighbors a v hm with rfl | rfl
    · exact ha hv
    · exact htip hv
  exact tree_connected.one_lt_dist_of_ne_of_not_adj
    (fun eq => hnm (Or.inl eq)) (fun hadj => hnm (Or.inr hadj))

private def threeArms : Finset KowalVertex := {0, 1, 2, 3, 4, 5, 6}

private def threeOrigin : (threeArms : Set KowalVertex) := ⟨kowalCenter, by decide⟩

private theorem three_connected : (kowalTree.induce (threeArms : Set KowalVertex)).Connected := by
  have hclosed : ∀ v : KowalVertex, v ∈ threeArms → kowalParent v ∈ threeArms := by decide
  have root (v : (threeArms : Set KowalVertex)) :
      (kowalTree.induce (threeArms : Set KowalVertex)).Reachable v threeOrigin := by
    rcases root_routes v.val with hv | ha | ⟨ha, hb⟩
    · have eq : v = threeOrigin := Subtype.ext hv
      rw [eq]
    · exact SimpleGraph.Adj.reachable (G := kowalTree.induce _) ha
    · let w : (threeArms : Set KowalVertex) := ⟨kowalParent v.val, hclosed v.val v.property⟩
      have hvw : (kowalTree.induce (threeArms : Set KowalVertex)).Adj v w := ha
      have hwo : (kowalTree.induce (threeArms : Set KowalVertex)).Adj w threeOrigin := hb
      exact hvw.reachable.trans hwo.reachable
  let _ : Nonempty (threeArms : Set KowalVertex) := ⟨threeOrigin⟩
  exact ⟨fun v w => (root v).trans (root w).symm⟩

private theorem three_isTriod : IsTriod threeArms threeOrigin := by
  refine ⟨⟨three_connected, tree_isTree.isAcyclic.induce _⟩, ?_, ?_, ?_⟩
  · rw [degreeIn_eq]
    decide
  · intro v hv
    exact Subtype.ext (origin_is_center hv)
  · decide

private theorem three_size_two : TriodSize threeArms threeOrigin 2 := by
  have hleaf : ∀ v : KowalVertex, v ∈ threeArms → degreeIn threeArms v = 1 →
      kowalCenter ≠ v ∧ ¬ kowalTree.Adj kowalCenter v := by decide
  have hl (v : (threeArms : Set KowalVertex))
      (hv : (kowalTree.induce (threeArms : Set KowalVertex)).degree v = 1) :
      2 ≤ (kowalTree.induce (threeArms : Set KowalVertex)).dist threeOrigin v := by
    rw [degreeIn_eq] at hv
    have hc := hleaf v.val v.property hv
    exact three_connected.one_lt_dist_of_ne_of_not_adj (fun he => hc.1 (congrArg Subtype.val he))
      hc.2
  refine ⟨hl, ?_⟩
  let leaf : (threeArms : Set KowalVertex) := ⟨kowalTip 0, by decide⟩
  have hd : (kowalTree.induce (threeArms : Set KowalVertex)).degree leaf = 1 := by
    rw [degreeIn_eq]
    decide
  exact ⟨leaf, hd, le_antisymm (induced_dist_le_two threeOrigin leaf rfl three_connected) (hl _ hd)⟩

private abbrev ExactTriodParameters := kowalHasTriodParameters kowalTree

private theorem triod_parameters : ExactTriodParameters 2 2 := by
  refine ⟨⟨threeArms, threeOrigin, three_isTriod, three_size_two,
    triod_eccentricity_two three_isTriod⟩, ?_, ?_⟩
  · rintro s o k ht ⟨_, v, _, hdist⟩
    rw [← hdist]
    exact induced_dist_le_two o v (origin_is_center ht.2.1) ht.1.connected
  · intro s o k ht _ he
    obtain ⟨u, hu⟩ := (triod_eccentricity_two ht).2
    obtain ⟨v, hv, hle⟩ := he.1 u
    exact (hu v hv).trans hle

/-- Each row lists sufficient subsets of reachable robber positions. The robber
uses only the centre and the first three arms, while the cop can use all four. -/
private def survivalMasks (c : KowalVertex) : List (Finset KowalVertex) :=
  ![[{1, 2, 4}, {1, 2, 6}, {2, 3, 4}, {2, 5, 6}, {3, 4, 6}, {4, 5, 6}],
    [{0, 3, 4, 5}, {0, 3, 5, 6}, {2, 3, 4}, {2, 5, 6}, {3, 4, 5, 6}],
    [{0, 3, 4}, {0, 5, 6}],
    [{0, 1, 2, 5}, {0, 1, 5, 6}, {1, 2, 4}, {1, 2, 5, 6}, {4, 5, 6}],
    [{0, 1, 2}, {0, 5, 6}],
    [{0, 1, 2, 3}, {0, 1, 3, 4}, {1, 2, 3, 4}, {1, 2, 6}, {3, 4, 6}],
    [{0, 1, 2}, {0, 3, 4}],
    [{1, 2, 3, 4}, {1, 2, 5, 6}, {3, 4, 5, 6}],
    [{0, 1, 2, 3, 4}, {0, 1, 2, 5, 6}, {0, 3, 4, 5, 6}]] c

private def nextSurvivors (c d : KowalVertex) (s : Finset KowalVertex) : Finset KowalVertex :=
  Finset.univ.filter fun v => ∃ u ∈ s, SurvivesRound c d u v

private theorem survivalMasks_initial :
    ∀ c : KowalVertex, ∃ s ∈ survivalMasks c, s ⊆ Finset.univ.erase c := by
  have checked (c : KowalVertex) :
      (survivalMasks c).any (fun s => decide (s ⊆ Finset.univ.erase c)) = true := by
    fin_cases c <;> decide
  intro c
  obtain ⟨s, hs, hsub⟩ := List.any_eq_true.mp (checked c)
  exact ⟨s, hs, of_decide_eq_true hsub⟩

private theorem survivalMasks_nonempty :
    ∀ c : KowalVertex, ∀ s ∈ survivalMasks c, s.Nonempty := by
  have checked (c : KowalVertex) :
      (survivalMasks c).all (fun s => decide s.Nonempty) = true := by
    fin_cases c <;> decide
  intro c s hs
  exact of_decide_eq_true (List.all_eq_true.mp (checked c) s hs)

-- Only the masks in the two listed rows enter the closure check.
private abbrev SurvivalMasksStep (c d : KowalVertex) : Prop :=
  KowalMove c d →
    (survivalMasks c).all (fun s =>
      (survivalMasks d).any (fun s' => decide (s' ⊆ nextSurvivors c d s))) = true

-- The centre has the most destinations, so check its legal moves separately.
private theorem survivalMasks_step_0_0 : SurvivalMasksStep 0 0 := by decide

private theorem survivalMasks_step_0_1 : SurvivalMasksStep 0 1 := by decide

private theorem survivalMasks_step_0_3 : SurvivalMasksStep 0 3 := by decide

private theorem survivalMasks_step_0_5 : SurvivalMasksStep 0 5 := by decide

private theorem survivalMasks_step_0_7 : SurvivalMasksStep 0 7 := by decide

private theorem survivalMasks_step_0 (d : KowalVertex) : SurvivalMasksStep 0 d := by
  fin_cases d
  · exact survivalMasks_step_0_0
  · exact survivalMasks_step_0_1
  · decide
  · exact survivalMasks_step_0_3
  · decide
  · exact survivalMasks_step_0_5
  · decide
  · exact survivalMasks_step_0_7
  · decide

private theorem survivalMasks_step_1 (d : KowalVertex) : SurvivalMasksStep 1 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_2 (d : KowalVertex) : SurvivalMasksStep 2 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_3 (d : KowalVertex) : SurvivalMasksStep 3 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_4 (d : KowalVertex) : SurvivalMasksStep 4 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_5 (d : KowalVertex) : SurvivalMasksStep 5 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_6 (d : KowalVertex) : SurvivalMasksStep 6 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_7 (d : KowalVertex) : SurvivalMasksStep 7 d := by
  fin_cases d <;> decide

private theorem survivalMasks_step_8 (d : KowalVertex) : SurvivalMasksStep 8 d := by
  fin_cases d <;> decide

private theorem survivalMasks_closed :
    ∀ c d : KowalVertex, KowalMove c d → ∀ s ∈ survivalMasks c,
      ∃ s' ∈ survivalMasks d, s' ⊆ nextSurvivors c d s := by
  have checked (c d : KowalVertex) : SurvivalMasksStep c d := by
    fin_cases c
    · exact survivalMasks_step_0 d
    · exact survivalMasks_step_1 d
    · exact survivalMasks_step_2 d
    · exact survivalMasks_step_3 d
    · exact survivalMasks_step_4 d
    · exact survivalMasks_step_5 d
    · exact survivalMasks_step_6 d
    · exact survivalMasks_step_7 d
    · exact survivalMasks_step_8 d
  intro c d hmove s hs
  have h := List.all_eq_true.mp (checked c d hmove) s hs
  obtain ⟨s', hs', hsub⟩ := List.any_eq_true.mp h
  exact ⟨s', hs', of_decide_eq_true hsub⟩

private def FiniteEvasion (c r : ℕ → KowalVertex) (n : ℕ) : Prop :=
  r 0 ≠ c 0 ∧ ∀ t < n, SurvivesRound (c t) (c (t + 1)) (r t) (r (t + 1))

private theorem finite_evasion (c : ℕ → KowalVertex) (hc : ∀ t, KowalMove (c t) (c (t + 1))) :
    ∀ n, ∃ r, FiniteEvasion c r n := by
  have hall (n : ℕ) :
      ∃ s ∈ survivalMasks (c n), ∀ v ∈ s, ∃ r, FiniteEvasion c r n ∧ r n = v := by
    induction n with
    | zero =>
      obtain ⟨s, hs, hsub⟩ := survivalMasks_initial (c 0)
      exact ⟨s, hs, fun v hv => ⟨fun _ => v, ⟨(Finset.mem_erase.mp (hsub hv)).1,
        fun t ht => (Nat.not_lt_zero t ht).elim⟩, rfl⟩⟩
    | succ n ih =>
      obtain ⟨s, hs, hr⟩ := ih
      obtain ⟨s', hs', hsub⟩ := survivalMasks_closed _ _ (hc n) s hs
      refine ⟨s', hs', fun v hv => ?_⟩
      obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp (hsub hv)).2
      obtain ⟨r, ⟨hzero, hr⟩, heq⟩ := hr u hu
      refine ⟨Function.update r (n + 1) v, ⟨?_, ?_⟩, by simp⟩
      · simpa [Function.update] using hzero
      · intro t ht
        by_cases htn : t = n
        · subst t
          simpa [Function.update, heq] using huv
        · have hlt : t < n := by omega
          simpa [Function.update, show t ≠ n + 1 by omega,
            htn] using hr t hlt
  intro n
  obtain ⟨s, hs, h⟩ := hall n
  obtain ⟨v, hv⟩ := survivalMasks_nonempty _ _ hs
  exact (h v hv).imp fun _ => And.left

private def Extendible (c : ℕ → KowalVertex) (t : ℕ) (u : KowalVertex) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ r : ℕ → KowalVertex, r t = u ∧
    ∀ k, t ≤ k → k < n → SurvivesRound (c k) (c (k + 1)) (r k) (r (k + 1))

private theorem extendible_step {c : ℕ → KowalVertex} {t : ℕ} {u : KowalVertex}
    (hu : Extendible c t u) :
    ∃ v, SurvivesRound (c t) (c (t + 1)) u v ∧ Extendible c (t + 1) v := by
  have hn : ∃ᶠ n : ℕ in atTop, ∃ v : KowalVertex,
      SurvivesRound (c t) (c (t + 1)) u v ∧
      ∃ r : ℕ → KowalVertex, r (t + 1) = v ∧
        ∀ k, t + 1 ≤ k → k < n → SurvivesRound (c k) (c (k + 1)) (r k) (r (k + 1)) := by
    apply (hu.and_eventually (eventually_gt_atTop t)).mono
    intro n hn
    obtain ⟨⟨r, heq, hr⟩, hlt⟩ := hn
    exact ⟨r (t + 1), (by simpa only [heq] using hr t le_rfl hlt), r, rfl,
      fun k hk => hr k (Nat.le_of_succ_le hk)⟩
  obtain ⟨v, hv⟩ := frequently_exists.mp hn
  exact ⟨v, (hv.mono fun _ h => h.1).exists.choose_spec, hv.mono fun _ h => h.2⟩

private theorem infinite_evasion (c : ℕ → KowalVertex) (hc : ∀ t, KowalMove (c t) (c (t + 1))) :
    ∃ r : ℕ → KowalVertex, r 0 ≠ c 0 ∧
      ∀ t, SurvivesRound (c t) (c (t + 1)) (r t) (r (t + 1)) := by
  have hn : ∃ᶠ n : ℕ in atTop, ∃ u : KowalVertex, u ≠ c 0 ∧
      ∃ r, FiniteEvasion c r n ∧ r 0 = u :=
    Frequently.of_forall fun n => by
      obtain ⟨r, hr⟩ := finite_evasion c hc n
      exact ⟨r 0, hr.1, r, hr, rfl⟩
  obtain ⟨u, hu⟩ := frequently_exists.mp hn
  have hne : u ≠ c 0 := (hu.mono fun _ h => h.1).exists.choose_spec
  have hstart : Extendible c 0 u := hu.mono fun _ ⟨_, r, hr, heq⟩ =>
    ⟨r, heq, fun k _ hk => hr.2 k hk⟩
  let next (t : ℕ) (v : {v // Extendible c t v}) :=
    Classical.choose (extendible_step v.property)
  have hnext (t : ℕ) (v : {v // Extendible c t v}) :=
    Classical.choose_spec (extendible_step v.property)
  let r : (t : ℕ) → {v // Extendible c t v} :=
    Nat.rec ⟨u, hstart⟩ fun t v => ⟨next t v, (hnext t v).2⟩
  exact ⟨fun t => (r t).val, hne, fun t => (hnext t (r t)).1⟩

/-- Follow the selected evasive path at the appropriate turn. On every other
history the proposed move is used only if it is legal. -/
private def replay (r : ℕ → KowalVertex) : KowalStrategy := fun _ rs =>
  match rs with
  | [] => r 0
  | v :: rest => if KowalMove v (r (rest.length + 1)) then r (rest.length + 1) else v

private theorem replay_legal (r : ℕ → KowalVertex) : LegalStrategy (replay r) := by
  intro cs rs v
  change KowalMove v (if KowalMove v (r (rs.length + 1)) then r (rs.length + 1) else v)
  split
  · assumption
  · exact Or.inl rfl

private theorem replay_positions (c r : ℕ → KowalVertex)
    (hr : ∀ t, KowalMove (r t) (r (t + 1))) (t : ℕ) :
    kowalRobberAt (replay r) c ([c 0], [r 0]) t = r t := by
  have h (t : ℕ) : ∃ rs : List KowalVertex,
      (kowalHistory (replay r) c ([c 0], [r 0]) t).2 = r t :: rs ∧ rs.length = t := by
    induction t with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ t ih =>
      obtain ⟨rs, hrs, hlen⟩ := ih
      exact ⟨r t :: rs, by simp [kowalHistory, kowalRobberStep, hrs, replay, hlen, hr t],
        by simp [hlen]⟩
  obtain ⟨rs, hrs, _⟩ := h t
  simp [kowalRobberAt, hrs]

private theorem no_sure_zero : ¬ kowalSureAt kowalTree 0 := by
  rintro ⟨length, walk, indices, hw, hi, hwin⟩
  let c := walk ∘ indices
  obtain ⟨r, hzero, hr⟩ := infinite_evasion c (patrol_moves hw hi)
  obtain ⟨n, hcap⟩ := hwin (replay r) (replay_legal r) (r 0)
  rcases hcap with h | ⟨t, _, h | h⟩
  · exact hzero ((tree_connected.dist_eq_zero_iff.mp (Nat.le_zero.mp h)).symm)
  · exact (hr t).2.1 (by
      rw [← replay_positions c r (fun t => (hr t).1) (t + 1)]
      exact (tree_connected.dist_eq_zero_iff.mp (Nat.le_zero.mp h)).symm)
  · exact (hr t).2.2 (by
      rw [← replay_positions c r (fun t => (hr t).1) (t + 1)]
      exact (tree_connected.dist_eq_zero_iff.mp (Nat.le_zero.mp h)).symm)

private def shortPatrol (i : ℕ) : KowalVertex :=
  if i % 2 = 0 then kowalCenter else kowalMiddle ⟨(i / 2) % 4, Nat.mod_lt _ (by decide)⟩

private theorem shortPatrol_walk :
    ∀ i : Fin 8, kowalTree.Adj (shortPatrol i.val) (shortPatrol (i.val + 1)) := by decide

private def radiusOneSurvivors : ℕ → Finset KowalVertex
  | 0 => Finset.univ.filter (fun v => ¬ KowalMove (shortPatrol 0) v)
  | t + 1 =>
    let previous := radiusOneSurvivors t
    Finset.univ.filter fun v => ¬ KowalMove (shortPatrol t) v ∧
      ¬ KowalMove (shortPatrol (t + 1)) v ∧ ∃ u ∈ previous, KowalMove u v

private theorem radiusOneSurvivors_empty : radiusOneSurvivors 8 = ∅ := by decide

private theorem dist_le_one_of_move {u v : KowalVertex} : KowalMove u v → kowalTree.dist u v ≤ 1 := by
  rintro (rfl | h)
  · simp
  · exact kowalTree.dist_le (.cons h .nil)

private theorem sure_one : kowalSureAt kowalTree 1 := by
  let indices (t : ℕ) := min t 8
  refine ⟨8, shortPatrol, indices, fun i hi => shortPatrol_walk ⟨i, hi⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro t
    unfold kowalIndexStep indices
    omega
  intro σ hσ r
  refine ⟨8, ?_⟩
  by_contra hn
  let c := shortPatrol ∘ indices
  let h : List KowalVertex × List KowalVertex := ([c 0], [r])
  have hc (i : ℕ) (hi : i ≤ 8) : c i = shortPatrol i :=
    congrArg shortPatrol (min_eq_left hi)
  have hs (i : ℕ) (hi : i ≤ 8) : kowalRobberAt σ c h i ∈ radiusOneSurvivors i := by
    induction i with
    | zero =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => hn (Or.inl ?_)⟩
      exact dist_le_one_of_move hm
    | succ t ih =>
      have hlt : t < 8 := by omega
      have hr := robber_moves σ hσ c h (by simp [h]) t
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, _, ih (by omega), hr⟩
      · intro hm
        apply hn
        exact Or.inr ⟨t, hlt, Or.inl (dist_le_one_of_move (by
          change KowalMove (c t) (kowalRobberAt σ c h (t + 1))
          rwa [hc t (by omega)]))⟩
      · intro hm
        apply hn
        exact Or.inr ⟨t, hlt, Or.inr (dist_le_one_of_move (by
          change KowalMove (c (t + 1)) (kowalRobberAt σ c h (t + 1))
          rwa [hc (t + 1) hi]))⟩
  have hlast := hs 8 le_rfl
  simp only [radiusOneSurvivors_empty, Finset.notMem_empty] at hlast

private def copIndex (ω : ℕ → KowalChoice) (t : ℕ) : ℕ :=
  if t < 10 then t else trialIndex (ω ((t - 10) / 16)) ((t - 10) % 16)

private theorem copIndex_initial (ω : ℕ → KowalChoice) (t : ℕ) (ht : t ≤ 10) :
    copIndex ω t = t := by
  rcases lt_or_eq_of_le ht with ht | rfl
  · simp [copIndex, ht]
  · simpa [copIndex] using (trial_endpoints (ω 0)).1

private theorem copIndex_block (ω : ℕ → KowalChoice) (n t : ℕ) (ht : t ≤ 16) :
    copIndex ω (10 + 16 * n + t) = trialIndex (ω n) t := by
  unfold copIndex
  rw [ite_eq_right (by omega)]
  rcases lt_or_eq_of_le ht with ht | rfl
  · rw [show (10 + 16 * n + t - 10) / 16 = n by omega,
        show (10 + 16 * n + t - 10) % 16 = t by omega]
  · rw [show (10 + 16 * n + 16 - 10) / 16 = n + 1 by omega,
        show (10 + 16 * n + 16 - 10) % 16 = 0 by omega,
        (trial_endpoints (ω (n + 1))).1, (trial_endpoints (ω n)).2]

private theorem copIndex_legal (ω : ℕ → KowalChoice) : kowalFollowsPatrol 20 (copIndex ω) := by
  refine ⟨rfl, fun t => ?_⟩
  by_cases ht : t < 10
  · rw [copIndex_initial ω t (by omega), copIndex_initial ω (t + 1) (by omega)]
    exact legal_fixed_patrol.2.1 t ht
  · let n := (t - 10) / 16
    let i := (t - 10) % 16
    have hi : i < 16 := Nat.mod_lt _ (by decide)
    have he : t = 10 + 16 * n + i := by dsimp [n, i]; omega
    rw [he, copIndex_block ω n i hi.le, Nat.add_assoc,
      copIndex_block ω n (i + 1) (by omega)]
    exact (legal_fixed_patrol.2.2 (ω n)).2.2 i hi

private theorem copIndex_measurable : Measurable copIndex := by
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases ht : t < 10
  · simpa only [copIndex, ite_eq_left ht] using measurable_const (a := t)
  · simp only [copIndex, ite_eq_right ht]
    exact (measurable_of_countable (f := fun q : KowalChoice => trialIndex q ((t - 10) % 16))).comp
      (measurable_pi_apply ((t - 10) / 16))

private theorem history_segment (σ : KowalStrategy) (c d : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (a t : ℕ) (hd : ∀ j ≤ t, c (a + j) = d j) :
    kowalHistory σ c h (a + t) = kowalHistory σ d (kowalHistory σ c h a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hnext : c (a + t + 1) = d (t + 1) := hd (t + 1) le_rfl
    rw [show a + (t + 1) = (a + t) + 1 from rfl, kowalHistory, kowalHistory,
      hnext, ih (fun j hj => hd j (Nat.le_succ_of_le hj))]

private theorem collision_segment (σ : KowalStrategy) (c d : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (a b n : ℕ)
    (hd : ∀ j ≤ b, c (a + j) = d j) (hab : a + b ≤ n)
    (hcol : Collision σ d (kowalHistory σ c h a) b) : Collision σ c h n := by
  obtain ⟨t, ht, hcol⟩ := hcol
  have hpos : kowalRobberAt σ c h (a + t + 1) =
      kowalRobberAt σ d (kowalHistory σ c h a) (t + 1) := by
    change σ (kowalHistory σ c h (a + t)).1 (kowalHistory σ c h (a + t)).2 =
      σ (kowalHistory σ d (kowalHistory σ c h a) t).1 (kowalHistory σ d (kowalHistory σ c h a) t).2
    rw [history_segment σ c d h a t (fun j hj => hd j (hj.trans ht.le))]
  exact ⟨a + t, by omega, by
    rw [hpos, hd t ht.le, Nat.add_assoc, hd (t + 1) (by omega)]
    exact hcol⟩

private theorem collision_trials_global (σ : KowalStrategy) (c : ℕ → KowalVertex)
    (h : List KowalVertex × List KowalVertex) (a n : ℕ) (qs : Fin n → KowalChoice)
    (hc : ∀ j : Fin n, ∀ t ≤ 16, c (a + 16 * j.val + t) = trialCop (qs j) t)
    (hcol : CollisionTrials σ (kowalHistory σ c h a) n qs) : Collision σ c h (a + 16 * n) := by
  induction n generalizing a with
  | zero => exact False.elim hcol
  | succ n ih =>
    have hd : ∀ t ≤ 16, c (a + t) = trialCop (qs 0) t := by
      simpa using hc 0
    rcases hcol with hf | ht
    · exact collision_segment σ c _ h a 16 _ hd (by omega) hf
    · rw [← history_segment σ c _ h a 16 hd] at ht
      have htail (j : Fin n) (t : ℕ) (ht : t ≤ 16) :
          c (a + 16 + 16 * j.val + t) = trialCop (Fin.tail qs j) t := by
        have heq : a + 16 + 16 * j.val + t = a + 16 * j.succ.val + t := by
          simp only [Fin.val_succ, Nat.mul_succ]
          omega
        rw [heq]
        exact hc j.succ t ht
      have hresult := ih (a + 16) (Fin.tail qs) htail ht
      rwa [show a + 16 * (n + 1) = a + 16 + 16 * n by omega]

private theorem captures_of_capturedThrough (σ : KowalStrategy) (r : KowalVertex)
    (n : ℕ) (ω : ℕ → KowalChoice) (hcap : CapturedThrough σ r n ω) :
    kowalCapturesWithin kowalTree 0 σ (kowalPatrol ∘ copIndex ω) r (10 + 16 * n) := by
  let c := kowalPatrol ∘ copIndex ω
  let h : List KowalVertex × List KowalVertex := ([c 0], [r])
  have hp : ∀ t ≤ 10, c (0 + t) = initialCop t := by
    intro t ht
    simpa only [Nat.zero_add, c, Function.comp_apply, initialCop] using
      congrArg kowalPatrol (copIndex_initial ω t ht)
  have hlift : r = kowalPatrol 0 ∨ Collision σ c h (10 + 16 * n) := by
    rcases hcap with hzero | hpref | htrials
    · exact Or.inl hzero
    · exact Or.inr (collision_segment σ c initialCop h 0 10 _ hp (by omega) hpref)
    · apply Or.inr
      refine collision_trials_global σ c h 10 n (fun i => ω i.val) ?_ ?_
      · intro j t ht
        exact congrArg kowalPatrol (copIndex_block ω j.val t ht)
      · rw [history_segment σ c initialCop h 0 10 hp]
        exact htrials
  rcases hlift with rfl | hcollision
  · exact Or.inl (by change kowalTree.dist (kowalPatrol 0) (kowalPatrol 0) ≤ 0; simp)
  obtain ⟨t, ht, hcol | hcol⟩ := hcollision
  · exact Or.inr ⟨t, ht, Or.inl (by
      change kowalTree.dist (c t) (kowalRobberAt σ c h (t + 1)) ≤ 0
      rw [hcol]
      simp)⟩
  · exact Or.inr ⟨t, ht, Or.inr (by
      change kowalTree.dist (c (t + 1)) (kowalRobberAt σ c h (t + 1)) ≤ 0
      rw [hcol]
      simp)⟩

private theorem almostSure_zero : kowalAlmostSureAt kowalTree 0 := by
  refine ⟨20, kowalPatrol, legal_fixed_patrol.1, ℕ → KowalChoice, inferInstance, kowalLaw, copIndex,
    inferInstance, copIndex_measurable, copIndex_legal, ?_⟩
  intro σ hσ r
  filter_upwards [almostSure_capture σ hσ r] with ω hω
  obtain ⟨n, hn⟩ := hω
  exact ⟨10 + 16 * n, captures_of_capturedThrough σ r n ω hn⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsure : IsLeast {k | kowalSureAt kowalTree k} 1 := by
    refine ⟨sure_one, ?_⟩
    intro k hk
    by_contra h
    have hk0 : k = 0 := by omega
    exact no_sure_zero (hk0 ▸ hk)
  have halmostSure : IsLeast {k | kowalAlmostSureAt kowalTree k} 0 :=
    ⟨almostSure_zero, fun _ _ => Nat.zero_le _⟩
  exact Nat.zero_ne_one (h KowalVertex kowalTree 2 2 1 0 tree_isTree (Or.inr triod_parameters) rfl
    hsure halmostSure)

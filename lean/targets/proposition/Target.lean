import Mathlib

open MeasureTheory

def kowalGraphMove {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

abbrev kowalObservedStrategy (V : Type*) := List V → List V → V

def kowalRobberStep {V : Type*} (σ : kowalObservedStrategy V) (c' : V)
    (h : List V × List V) : List V × List V :=
  (c' :: h.1, σ h.1 h.2 :: h.2)

def kowalHistory {V : Type*} (σ : kowalObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) : ℕ → List V × List V
  | 0 => h
  | t + 1 => kowalRobberStep σ (c (t + 1)) (kowalHistory σ c h t)

def kowalRobberAt {V : Type*} (σ : kowalObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) (t : ℕ) : V :=
  (kowalHistory σ c h t).2.headD (c 0)

def kowalIndexStep (length i j : ℕ) : Prop :=
  i ≤ length ∧ j ≤ length ∧ (j = i ∨ j = i + 1 ∨ i = j + 1)

def kowalLegalStrategyFor {V : Type*} (G : SimpleGraph V) (σ : kowalObservedStrategy V) : Prop :=
  ∀ (cs rs : List V) (r : V), kowalGraphMove G r (σ cs (r :: rs))

def kowalFollowsPatrol (length : ℕ) (indices : ℕ → ℕ) : Prop :=
  indices 0 = 0 ∧ ∀ t, kowalIndexStep length (indices t) (indices (t + 1))

def kowalCapturesWithin {V : Type*} (G : SimpleGraph V) (radius : ℕ)
    (σ : kowalObservedStrategy V) (c : ℕ → V) (r : V) (n : ℕ) : Prop :=
  G.dist (c 0) r ≤ radius ∨
    ∃ t < n, let v := kowalRobberAt σ c ([c 0], [r]) (t + 1)
      G.dist (c t) v ≤ radius ∨ G.dist (c (t + 1)) v ≤ radius

def kowalSureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V) (indices : ℕ → ℕ),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧ kowalFollowsPatrol length indices ∧
    ∀ σ, kowalLegalStrategyFor G σ → ∀ r,
      ∃ n, kowalCapturesWithin G radius σ (walk ∘ indices) r n

def kowalAlmostSureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧
    ∃ (Ω : Type) (m : MeasurableSpace Ω), by
      letI := m
      exact ∃ (μ : Measure Ω) (indices : Ω → ℕ → ℕ),
        IsProbabilityMeasure μ ∧ Measurable indices ∧
        (∀ ω, kowalFollowsPatrol length (indices ω)) ∧
        ∀ σ, kowalLegalStrategyFor G σ → ∀ r,
          ∀ᵐ ω ∂μ, ∃ n, kowalCapturesWithin G radius σ (walk ∘ indices ω) r n

def kowalInducedDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

def kowalGraphTriod {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) : Prop :=
  (G.induce (s : Set V)).IsTree ∧ (G.induce (s : Set V)).degree o = 3 ∧
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 3 → v = o) ∧
  (s.filter (fun v => kowalInducedDegree G s v = 1)).card = 3

def kowalGraphTriodSize {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) (k : ℕ) : Prop :=
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 →
    k ≤ (G.induce (s : Set V)).dist o v) ∧
  ∃ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 ∧
    (G.induce (s : Set V)).dist o v = k

def kowalGraphTriodEccentricity {V : Type*} (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  (∀ u : V, ∃ v ∈ s, G.dist u v ≤ k) ∧
  ∃ u : V, ∀ v ∈ s, k ≤ G.dist u v

def kowalHasTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (∃ s o, kowalGraphTriod G s o ∧ kowalGraphTriodSize G s o size ∧ kowalGraphTriodEccentricity G s ecc) ∧
  (∀ s o k, kowalGraphTriod G s o → kowalGraphTriodSize G s o k → k ≤ size) ∧
  (∀ s o k, kowalGraphTriod G s o → kowalGraphTriodSize G s o size → kowalGraphTriodEccentricity G s k →
    ecc ≤ k)

def kowalGraphTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (size = 0 ∧ ecc = 0 ∧ ¬ ∃ s o, kowalGraphTriod G s o) ∨ kowalHasTriodParameters G size ecc

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc sure almostSure : ℕ),
    G.IsTree → kowalGraphTriodParameters G size ecc → ecc / 2 = size / 2 →
    IsLeast {k | kowalSureAt G k} sure → IsLeast {k | kowalAlmostSureAt G k} almostSure →
    almostSure = sure

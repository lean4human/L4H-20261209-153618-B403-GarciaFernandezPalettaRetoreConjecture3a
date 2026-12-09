import Mathlib

/-- The support of a two-site gate on bond j, with one-based site indices. -/
def depth3aBulkSites (j : ℕ) : Finset ℕ := {j, j + 1}

/-- The gate supports of t(κ) in application order, from Lemmas 1 and 2.
The descending pass omits −κ sites and the ascending pass retains −κ and ρ sites. -/
def depth3aCircuit (N : ℕ) (minusSites rhoSites : Finset ℕ) : List (Finset ℕ) :=
  let bonds := List.range' 1 (N - 1)
  let descending := (bonds.filter fun j => j ∉ minusSites).reverse.map depth3aBulkSites
  let ascending := (bonds.filter fun j => j ∈ minusSites ∨ j ∈ rhoSites).map depth3aBulkSites
  let middle := descending ++ [{1}] ++ ascending
  if N ∈ minusSites then middle ++ [{N}] else [{N}] ++ middle

/-- The −κ and ρ positions are disjoint, and site N can carry κ or −κ. -/
def depth3aAdmissible (N m r : ℕ) (minusSites rhoSites : Finset ℕ) : Prop :=
  minusSites ⊆ Finset.Icc 1 N ∧ rhoSites ⊆ Finset.Icc 1 (N - 1) ∧
    Disjoint minusSites rhoSites ∧ minusSites.card = m ∧ rhoSites.card = r

/-- Gate occurrences sharing a site keep their order in the layer assignment. -/
def depth3aRunsIn (gates : List (Finset ℕ)) (layers : ℕ) : Prop :=
  ∃ layer : ℕ → ℕ,
    (∀ i < gates.length, layer i < layers) ∧
    ∀ j < gates.length, ∀ i < j,
      (gates.getD i ∅ ∩ gates.getD j ∅).Nonempty → layer i < layer j

/-- Conjecture 3a, equation (75). The prescribed placement attains the
four-layer lower bound over all admissible placements with the same counts. -/
def wishpool_target_prop : Prop :=
  ∀ m r : ℕ, 1 ≤ m → 1 ≤ r → r ≤ m →
    let N := 3 * m
    let minusSites := (Finset.range m).image fun j => 3 * j + 2
    let rhoSites := (Finset.range r).image fun j => 3 * j + 1
    depth3aAdmissible N m r minusSites rhoSites ∧
      depth3aRunsIn (depth3aCircuit N minusSites rhoSites) 4 ∧
      ∀ (otherMinus otherRho : Finset ℕ) (layers : ℕ),
        depth3aAdmissible N m r otherMinus otherRho →
        depth3aRunsIn (depth3aCircuit N otherMinus otherRho) layers → 4 ≤ layers

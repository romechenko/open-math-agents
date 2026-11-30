import Mathlib

/-!
# Maximum matchings in a greedy total-coloring construction

Source: https://mathoverflow.net/questions/324422

In the proposed construction, a vertex color is extended to a
largest available matching whose edges avoid vertices of that
color. The four-cycle shows that the edge count alone does not
guarantee that the remaining edges are a matching. Two ways to
break maximum-matching ties for the same vertex coloring give
different outcomes.
-/

namespace OMA.S_mo_324422

abbrev Edge := Fin 4
abbrev Color := Fin 3

def endpoints (e : Edge) : Finset (Fin 4) := {e, e + 1}

def vertexColor (v : Fin 4) : Color :=
  if v = 1 then 1 else if v = 3 then 2 else 0

def matching (S : Finset Edge) : Prop :=
  ∀ e : Edge, e ∈ S → ∀ f : Edge, f ∈ S →
    e ≠ f → Disjoint (endpoints e) (endpoints f)

def eligible (i : Color) (R S : Finset Edge) : Prop :=
  S ⊆ R ∧ matching S ∧
    ∀ e : Edge, e ∈ S → ∀ v : Fin 4, v ∈ endpoints e → vertexColor v ≠ i

def remaining (A : Color → Finset Edge) (i : Color) : Finset Edge :=
  Finset.univ \ ((Finset.univ.filter (fun j : Color => j < i)).biUnion A)

def greedy (A : Color → Finset Edge) : Prop :=
  ∀ i : Color, eligible i (remaining A i) (A i) ∧
    ∀ S : Finset Edge, eligible i (remaining A i) S → S.card ≤ (A i).card

def leftover (A : Color → Finset Edge) : Finset Edge :=
  Finset.univ \ (Finset.univ.biUnion A)

def badChoice (i : Color) : Finset Edge :=
  if i = 0 then ∅ else if i = 1 then {2} else {1}

def goodChoice (i : Color) : Finset Edge :=
  if i = 0 then ∅ else if i = 1 then {2} else {0}

theorem main :
    (∀ e : Edge, vertexColor e ≠ vertexColor (e + 1)) ∧
    greedy badChoice ∧ ¬ matching (leftover badChoice) ∧
    greedy goodChoice ∧ matching (leftover goodChoice) := by
  sorry

end OMA.S_mo_324422

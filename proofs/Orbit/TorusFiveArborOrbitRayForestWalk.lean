import TorusFiveArborOrbitRayForestTrial
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

structure Route (α:Type) (h:ℕ) where
  go:Fin h → α → α
  back:∀i x,go i (go i x)=x

abbrev Time (α:Type) (h:ℕ):=α → Fin h

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

def skip (i:Fin h):Finset (Fin h):=univ.erase i

theorem skip_mem:j∈skip i ↔ j≠i:=by simp [skip]

theorem skip_count (i:Fin h):(skip i).card=h-1:=by simp [skip]

def chosen (G:Route α h) (s:Time α h):ℕ → α → Finset (Fin h) → Prop
 | 0,_,_=>False
 | n+1,x,I=>chosen G s n x I ∨ ((s x).val=n ∧
     ∀i∈I, ¬(chosen G s n (G.go i x) (skip i) ∨ (s (G.go i x)).val=n))

def hit (G:Route α h) (s:Time α h) (n:ℕ) (x:α) (i:Fin h):Prop:=
  chosen G s n (G.go i x) (skip i) ∨ (s (G.go i x)).val=n

theorem wins (V:chosen G s n x I):(s x).val<n:=by
  induction n with
  | zero=>exact (show False from V).elim
  | succ n ih=>
    rw [chosen] at V
    rcases V with V|⟨E,_⟩
    · exact lt_trans (ih V) (Nat.lt_succ_self _)
    omega

theorem criterion :chosen G s n x I ↔ (s x).val<n ∧ ∀i∈I,¬hit G s (s x).val x i:=by
  induction n with
  | zero=>simp [chosen]
  | succ n ih=>
    rw [chosen,ih]
    by_cases U:(s x).val=n
    · simp [U,hit]
    simp only [U,false_and,or_false]
    exact and_congr (by omega) Iff.rfl

theorem reduce (L:J⊆I) (V:chosen G s n x I):chosen G s n x J:=by
  obtain ⟨B,C⟩:=criterion.mp V
  exact criterion.mpr ⟨B,fun _ E=>C _ (L E)⟩

theorem conflict (P:chosen G s n x univ) (Q:chosen G s n (G.go i x) univ):False:=by
  obtain ⟨B,C⟩:=criterion.mp P
  obtain ⟨D,E⟩:=criterion.mp Q
  rcases Nat.lt_trichotomy (s x).val (s (G.go i x)).val with L|L|L
  · apply E i (mem_univ _)
    rw [hit,G.back]
    exact .inl (criterion.mpr ⟨L,fun _ _=>C _ (mem_univ _)⟩)
  · exact C i (mem_univ _) (.inr L.symm)
  exact C i (mem_univ _) (.inl (criterion.mpr ⟨L,fun _ _=>E _ (mem_univ _)⟩))

end
end Torus.Duplex.Forest

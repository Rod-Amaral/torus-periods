import TorusFiveArborChordEdge
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

theorem line_labels (D:p≠q) (H:Ordered G) (K:Big n q) (L:Idx G→ZMod p):
    Avoids (lines q q p 1 0 (point p q G)) L ↔ Proper G (fun i=>L (.inl i)):=by
  rw [avoidsLines]
  simp only [pow_one,zero_add]
  constructor
  · intro A e W
    have I:Sum.inl e.val.1≠(Sum.inl e.val.2:Idx G):=
      fun U=>(H _ e.property).ne (Sum.inl.inj U)
    have J:Sum.inl e.val.1≠(Sum.inr e:Idx G):=by simp
    have M:Sum.inl e.val.2≠(Sum.inr e:Idx G):=by simp
    have N:=(on_cubic D H K I J M).mpr (by simp [code])
    exact A _ _ _ I J M N ((chord D L _ _ e).mpr W)
  intro C x y z I J M N
  exact separation D C _ _ _ ((on_cubic D H K I J M).mp N)

theorem lift_iff (D:p≠q) (H:Ordered G) (K:Big n q):
    Lifts q q p 1 0 (point p q G) ↔ ∃c:Fin n→ZMod p,Proper G c:=by
  have P:=(Nat.coprime_primes (Fact.out:q.Prime) (Fact.out:p.Prime)).mpr D.symm
  rw [lifts_iff (P.mul_left P)]
  constructor
  · rintro ⟨L,Q⟩
    exact ⟨_,(line_labels D H K L).mp Q⟩
  rintro ⟨c,C⟩
  exact ⟨Sum.elim c (fun _=>0),(line_labels D H K _).mpr C⟩

theorem columns (D:p≠q) (H:Ordered G) (K:Big n q):
    Function.Injective (fun i:Idx G=>((point p q G i).1:ZMod q)):=by
  intro i j E
  have V:((point p q G i).1:ZMod q)=((point p q G j).1:ZMod q):=E
  rw [first,first] at V
  exact distinct H K (mul_left_cancel₀ (nz D) V)

theorem realization (D:p≠q) (H:Ordered G) (K:24*((n:ℤ)+1)^3<q):
    ∃g:Idx G→Point,Function.Injective (fun i=>((g i).1:ZMod q)) ∧
      (∀L:Idx G→ZMod p,Avoids (lines q q p 1 0 g) L ↔ Proper G (fun i=>L (.inl i))) ∧
      (Lifts q q p 1 0 g ↔ ∃c:Fin n→ZMod p,Proper G c):=by
  have B:Big n q:=by
    unfold Big width base
    convert K using 1
    ring
  exact ⟨_,columns D H B,line_labels D H B,lift_iff D H B⟩

end Chord

end Torus.Compression.Repair

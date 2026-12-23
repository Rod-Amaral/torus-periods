import TorusFiveArborChordGraph
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

variable {A:Finset (Idx G)} {c:Fin n→ZMod p}

def EQ (p:ℕ) (e:↥G):Event (Idx G) p:=
  {L|L (.inl e.val.1)=L (.inl e.val.2)}

def okAt (A:Finset (Idx G)) (c:Fin n→ZMod p):Prop:=
  ∀e:↥G,Sum.inl e.val.1∈A → Sum.inl e.val.2∈A → Sum.inr e∈A → c e.val.1≠c e.val.2

theorem bad (D:p≠q) (X:Sum.inl i∈A) (Y:Sum.inl j∈A) (Z:Sum.inr e∈A)
    (Q:tag i+tag j=tag e.val.1+tag e.val.2)
    (M:Line p p (slot q G L (.inl i)) (slot q G L (.inl j)) (slot q G L (.inr e))):
    ∃f:↥G,Sum.inl f.val.1∈A ∧ Sum.inl f.val.2∈A ∧ Sum.inr f∈A ∧ L∈EQ p f:=by
  have E:=(chord D L i j e).mp M
  rcases sidon Q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e,X,Y,Z,E⟩
  exact ⟨e,Y,X,Z,E.symm⟩

theorem failed (D:p≠q) (X:x∈A) (Y:y∈A) (Z:z∈A)
    (N:code G x+code G y+code G z=0)
    (M:Line p p (slot q G L x) (slot q G L y) (slot q G L z)):
    ∃f:↥G,Sum.inl f.val.1∈A ∧ Sum.inl f.val.2∈A ∧ Sum.inr f∈A ∧ L∈EQ p f:=by
  rcases x with i|e <;>rcases y with j|f <;>rcases z with k|g <;>simp only [code] at N
  · exact (none₁ i j k N).elim
  · exact bad D X Y Z (by linear_combination N) M
  · exact bad D Z X Y (by linear_combination N) (cycle (cycle M))
  · exact (none₂ i f g N).elim
  · exact bad D Y Z X (by linear_combination N) (cycle M)
  · exact (none₂ j e g (by linear_combination N)).elim
  · exact (none₂ k e f (by linear_combination N)).elim
  exact (none₃ e f g N).elim

theorem small_lift (D:p≠q) (H:Ordered G) (K:Big n q) (C:okAt A c):
    Lifts q q p 1 0 (fun i:↥A=>point p q G i.val):=by
  have P:=(Nat.coprime_primes (Fact.out:q.Prime) (Fact.out:p.Prime)).mpr D.symm
  let L:Idx G→ZMod p:=Sum.elim c (fun _=>0)
  rw [lifts_iff (P.mul_left P)]
  refine ⟨fun i=>L i.val,avoidsLines.mpr ?_⟩
  intro i j k I J U V W
  have N:=(on_cubic D H K (x:=i.val) (y:=j.val) (z:=k.val)
    (fun E=>I (Subtype.ext E)) (fun E=>J (Subtype.ext E)) (fun E=>U (Subtype.ext E))).mp V
  simp only [zero_add,pow_one] at W
  obtain ⟨e,X,Y,Z,E⟩:=failed (L:=L) D i.property j.property k.property N W
  exact C _ X Y Z E

end Chord

end Torus.Compression.Repair

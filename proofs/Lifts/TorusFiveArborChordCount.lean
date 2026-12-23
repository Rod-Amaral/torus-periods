import TorusFiveArborChordLocal
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

variable {A:Finset (Idx G)}

theorem restrict_iff (D:p≠q) (H:Ordered G) (K:Big n q):
    Lifts q q p 1 0 (fun i:↥A=>point p q G i.val) ↔ ∃c:Fin n→ZMod p,okAt A c:=by
  refine ⟨?_,fun ⟨_,C⟩=>small_lift D H K C⟩
  have P:=(Nat.coprime_primes (Fact.out:q.Prime) (Fact.out:p.Prime)).mpr D.symm
  rw [lifts_iff (P.mul_left P)]
  rintro ⟨V,U⟩
  let L:Idx G→ZMod p:=fun x=>if Q:x∈A then V ⟨x,Q⟩ else 0
  refine ⟨fun i=>L (.inl i),?_⟩
  intro e X Y Z E
  let i:↥A:=⟨_,X⟩
  let j:↥A:=⟨_,Y⟩
  let k:↥A:=⟨_,Z⟩
  have I:i.val≠j.val:=fun N=>(H _ e.property).ne (Sum.inl.inj N)
  have J:i.val≠k.val:=by simp [i,k]
  have M:j.val≠k.val:=by simp [j,k]
  have N:=(on_cubic D H K I J M).mpr (by simp [code,i,j,k])
  have W:=(chord D L _ _ e).mpr E
  apply avoidsLines.mp U i j k (fun Q=>I (congrArg Subtype.val Q))
    (fun Q=>J (congrArg Subtype.val Q)) (fun Q=>M (congrArg Subtype.val Q)) N
  simp only [zero_add,pow_one]
  simpa only [slot,L,dite_eq_left X,dite_eq_left Y,dite_eq_left Z,i,j,k] using W

noncomputable def paints (p:ℕ) [Fact p.Prime] (G:Finset (Fin n × Fin n)):Finset (Fin n→ZMod p):=
  univ.filter (Proper G)

noncomputable def choices (p q:ℕ) [Fact p.Prime] (G:Finset (Fin n × Fin n)):
    Finset (Idx G→ZMod p):=univ.filter (Avoids (lines q q p 1 0 (point p q G)))

theorem count (D:p≠q) (H:Ordered G) (K:Big n q):
    (choices p q G).card=(paints p G).card*p^G.card:=by
  let B:=paints p G ×ˢ (univ:Finset (↥G→ZMod p))
  let entry:((Fin n→ZMod p) × (↥G→ZMod p))→Idx G→ZMod p:=fun b=>Sum.elim b.1 b.2
  have I:Function.Injective entry:=by
    intro x y E
    exact Prod.ext (funext fun i=>congrFun E (.inl i)) (funext fun e=>congrFun E (.inr e))
  have C:choices p q G=B.image entry:=by
    ext L
    simp only [choices,mem_filter,mem_univ,true_and,line_labels D H K,mem_image]
    constructor
    · intro A
      exact ⟨(fun i=>L (.inl i),fun e=>L (.inr e)),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,A⟩,mem_univ _⟩,
        funext fun x=>by cases x <;>rfl⟩
    rintro ⟨w,T,rfl⟩
    exact (mem_filter.mp (mem_product.mp T).1).2
  rw [C,card_image_of_injective _ I]
  simp [B,ZMod.card]

end Chord

end Torus.Compression.Repair

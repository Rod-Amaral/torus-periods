import TorusFiveArborRepairCore
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

def Lifts (r s p a b:ℕ) (g:ι→Point):Prop:=
  ∃Y:ι→ℤ,(∀i,Y i≡(g i).2 [ZMOD (s*p^b:ℕ)]) ∧
    Cap (r*p^a) (s*p^(b+1)) (fun i=>((g i).1,Y i))

theorem lifts_iff [Fintype ι] (co:(r*s).Coprime p):
    Lifts r s p a b g ↔ ∃x,Avoids (lines r s p a b g) x:=by
  constructor
  · rintro ⟨Y,T,H⟩
    obtain ⟨x,W⟩:=digits T
    exact ⟨_,(W.cap co).mp H⟩
  rintro ⟨x,H⟩
  obtain ⟨Y,W⟩:=realize co b g x
  exact ⟨_,W.oldY,(W.cap co).mpr H⟩

theorem fails [Fintype ι] (co:(r*s).Coprime p):
    ¬Lifts r s p a b g ↔ ∃G⊆lines r s p a b g,Core G:=by
  rw [lifts_iff co]
  exact core_iff (fun _ T=>affineLines T)

theorem sparse [Fintype ι] (co:(r*s).Coprime p)
    (P:Peels (lines r s p a b g)):Lifts r s p a b g:=
  (lifts_iff co).mpr (solve (fun _ T=>affineLines T) P)

theorem amp (hr:0<r) (hs:0<s) (co:(r*s).Coprime p):
    tau (r*p^a) (s*p^(b+1))=p^a*tau r s ↔
      ∃g:Fin (p^a*tau r s)→Point,∃x,Avoids (lines r s p a b g) x:=by
  constructor
  · intro J
    have H:=tau_spec (Nat.mul_pos hr (Nat.pow_pos (prime p).pos (n:=a)))
      (Nat.mul_pos hs (Nat.pow_pos (prime p).pos (n:=b+1)))
    rw [J] at H
    obtain ⟨g,G⟩:=H
    exact ⟨g,(lifts_iff co).mp ⟨fun i=>(g i).2,fun _=>Int.ModEq.refl _,G⟩⟩
  rintro ⟨g,X⟩
  obtain ⟨_,_,G⟩:=(lifts_iff co).mpr X
  exact le_antisymm (amplify_bound (prime p) hr hs co _ _)
    (le_tau (Nat.mul_pos hr (Nat.pow_pos (prime p).pos)) ⟨_,G⟩)

theorem period_iff (hr:0<r) (co:r.Coprime p) (ha:0<a):
    (exactFormula (r*p^a)).factorization p≤b+1 ↔
      ∀s∈(Torus.period r).divisors,
      ∃g:Fin (p^a*tau r s)→Point,∃x,Avoids (lines r s p a b g) x:=by
  have M:1<r*p^a:=(Nat.one_lt_pow ha.ne' (prime p).one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  obtain ⟨L,J⟩:=formula_period _ M
  rw [←amplification_iff (prime p) hr ha co M L.1 J]
  exact forall_congr' fun s=>forall_congr' fun T=>amp hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp T).1 (period_pos r))
      (divisor_coprime (prime p) co T)

#print axioms lifts_iff
#print axioms fails
#print axioms sparse
#print axioms period_iff

end Repair

end Torus.Compression

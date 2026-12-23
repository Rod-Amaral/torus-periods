import TorusFiveArborOrbitRayDirectTrit
namespace Torus.Near.Twin
open Finset Tall Digits Duplex Ovals
open scoped Classical
variable {a b d t p N u v r s:ℕ} {I J:Type}

abbrev Combo (u v:ℕ):=Fin u×Fin 2 ⊕ Fin v

def mark:Combo u v→Fin u⊕Fin v
  | .inl x=>.inl x.1
  | .inr y=>.inr y

def axis:Combo u v→Fin 2
  | .inl x=>x.2
  | .inr _=>0

def level (H:u<2^a):Combo u v→Fin (2^a)
  | .inl x=>⟨x.1.val,x.1.isLt.trans H⟩
  | .inr _=>⟨u,H⟩

def paint (H:u<2^a) (i:Combo u v):Point:=pack 2 a (axis i) (level H i) 0

theorem clean (H:u<2^a) (i j k:Combo u v) (E:i≠j) (V:i≠k) (U:j≠k) (D:mark i=mark j)
    (L:Line 2 (2^a) (paint H i) (paint H j) (paint H k)):False:=by
  rcases i with ⟨i,x⟩|i <;>rcases j with ⟨j,y⟩|j <;>simp [mark] at D
  case inr.inr=>exact E (by rw [D])
  subst j
  have B:x≠y:=fun e=>E (by rw [e])
  unfold paint at L
  have T:=code Nat.prime_two (le_refl a) (flat L) B
  rcases k with ⟨k,z⟩|k
  · have R:i=k:=Fin.ext (congrArg (fun x:Fin (2^a)=>x.val) T)
    subst k
    rcases (show z=x ∨ z=y by omega) with rfl|rfl
    · exact V rfl
    exact U rfl
  have R:i.val=u:=congrArg (fun x:Fin (2^a)=>x.val) T
  omega

theorem paint_pair (H:u<2^a) (D:u+v≤t) (L:N≤2*u+v):Paint 2 (2^a) t N:=by
  obtain ⟨e⟩:Nonempty (Fin N ↪ Combo u v):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Combo,mul_comm] using L
  obtain ⟨w⟩:Nonempty ((Fin u⊕Fin v) ↪ Fin t):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa using D
  refine ⟨paint H ∘ e,w ∘ mark ∘ e,?_⟩
  intro i j k ij ik jk Y
  have E:=e.injective.ne ij
  have V:=e.injective.ne ik
  have U:=e.injective.ne jk
  have T:=flat Y
  exact ⟨fun C=>clean H _ _ _ E V U (w.injective C) Y,
    fun C=>clean H _ _ _ V E U.symm (w.injective C) T.swap.line,
    fun C=>clean H _ _ _ U E.symm V.symm (w.injective C) T.rotate.line⟩

theorem product (X:0<r) (Y:0<s) (C:Nat.Coprime 2 (r*s)) (H:u<2^a) (D:u≤tau r s):
    tau r s+u≤tau (2*r) (2^a*s):=by
  have B:=paint_pair (v:=tau r s-u) (t:=tau r s) (N:=tau r s+u) H (by omega) (by omega)
  exact B.move (by decide) X Y (C.mul_left (C.pow_left _))

theorem prime_lower (P:p.Prime) (D:2<p) (V:2^a≤p+1):
    p+2^a≤tau (2*p) (2^a*p):=by
  have E:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have :=Nat.pow_pos Nat.prime_two.pos (n:=a)
  have T:=product P.pos P.pos (E.mul_right E) (u:=2^a-1) (a:=a) (by omega)
    (by rw [plane p P D];omega)
  rw [plane p P D] at T
  omega

end Torus.Near.Twin

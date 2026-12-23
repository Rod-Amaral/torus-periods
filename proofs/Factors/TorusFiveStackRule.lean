import TorusFiveStackRigid
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}

def Same (a b : ℕ) (x y : Point) :=
    x.1 ≡ y.1 [ZMOD a] ∧ x.2 ≡ y.2 [ZMOD b]

def Uniform (a b : ℕ) (f : I→Point) :=
    Fintype.card I=2*a ∧ Cap a b f

structure Rule (a b p : ℕ) (f : I→Point) : Prop where
  copy : ∀ i:I, ∀ r:ZMod p, ∃ k:I, (f k).1 ≡ (f i).1 [ZMOD a] ∧
    low p (f k)=low p (f i) ∧ col p (f k)=r
  stable : ∀ i j:I, (f i).1 ≡ (f j).1 [ZMOD a] → low p (f i)=low p (f j) →
    Same a b (f i) (f j)
  unique : ∀ i j:I, (f i).1 ≡ (f j).1 [ZMOD a] → low p (f i)=low p (f j) →
    col p (f i)=col p (f j) → i=j

def Rigid (a b p : ℕ) :=
    ∀ {I : Type} [Fintype I] {f : I→Point}, Uniform (a*p) (b*p^2) f → Rule a b p f

theorem digits {q : ℕ} {A B : Point} (e:low q A=low q B) (g:high q A=high q B) :
    A.2 ≡ B.2 [ZMOD (q^2:ℕ)] := by
  have t : A.2 % q=B.2 % q := (ZMod.intCast_eq_intCast_iff _ _ q).mp e
  have h : A.2/q ≡ B.2/q [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ q).mp g
  rw [Nat.cast_pow,pow_two]
  have u : A.2 % q + q*(A.2/q) ≡ A.2 % q + q*(B.2/q) [ZMOD (q:ℤ)*q] := h.mul_left'.add_left (A.2 % q)
  conv at u => rhs; rw [t]
  simpa only [Int.emod_add_mul_ediv] using u

theorem rigid_prime [Fact q.Prime] [Fact p.Prime] (big:43≤q) (lt:q<p) :
    Rigid q (q^2) p := by
  intro I _ f u
  have co:=(Nat.coprime_primes (Tree.prime q) (Tree.prime p)).mpr lt.ne
  have c:=co.mul_right (co.pow_right 2)
  have h:Grid q p f:=⟨by omega,by omega,u.1,fun i j k ij ik jk L R =>
    u.2 i j k ij ik jk ((Torus.split (c.mul_left (c.pow_left 2)) _ _ _).mpr ⟨L,R⟩)⟩
  constructor
  · intro i r
    obtain ⟨k,x,z,y⟩:=h.copy big lt i r
    exact ⟨k,(ZMod.intCast_eq_intCast_iff _ _ q).mp x,z,y⟩
  · exact fun _ _ x z => ⟨x,digits (h.read big lt z).2 (h.frozen big lt z)⟩
  exact fun _ _ _ z r => h.single (h.read big lt z).1 (h.read big lt z).2 r

theorem merge (h : m.Coprime n) {x y : ℤ}
    (hm : x ≡ y [ZMOD m]) (hn : x ≡ y [ZMOD n]) : x ≡ y [ZMOD (m*n : ℕ)] := by
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)).mp ⟨hm,hn⟩

#print axioms rigid_prime
end Torus.Stack

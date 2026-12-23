import TorusFiveStackBinary
import TorusFiveInterleaveMax
namespace Torus.Stack
open Paired Distribution
variable {a p n:ℕ} {l:List ℕ}

theorem binary (a:ℕ) : Basis (2^a) (2^(2*a-1)) := by
  cases a with
  | zero => simpa using one
  | succ a =>
    have pos:0<a+1:=Nat.succ_pos _
    refine ⟨by positivity,by positivity,?_,?_⟩
    · rw [power_full_iff Nat.prime_two pos,formula_binary _ pos,
        Nat.factorization_pow_self Nat.prime_two]
    intro p hp big
    let _ : Fact p.Prime:=⟨hp⟩
    have co:=(Nat.coprime_primes Nat.prime_two hp).mpr (show 2<p by omega).ne
    rw [show 2*(a+1)-1=a+1+a by omega]
    exact ⟨(co.pow_left _).mul_left (co.pow_left _),binary_rigid (by omega)⟩

theorem two_needed (a:ℕ) : Mandatory (2^a) (2^(2*a-1)) := by
  by_cases ha:0<a
  · intro n hn eq
    exact Interleave.needed ha Nat.one_pos hn (by simpa only [mul_one] using eq)
  obtain rfl:a=0:=by omega
  simp [Mandatory]

def width (a:ℕ) (l:List ℕ) := 2^a*l.prod
def level (a:ℕ) (l:List ℕ) := 2^(2*a-1)*l.prod^2

theorem minimum (ord:Ordered l) (big:1<width a l) :
    firstFull (width a l)=level a l ↔ Spaced (2^a) l :=
  (binary a).first_iff (two_needed a) ord big

theorem full_at (a:ℕ) (ord:Ordered l) :
    tau (width a l) (level a l)=2*width a l ↔ Spaced (2^a) l :=
  (binary a).test_iff ord

theorem all_heights (ord:Ordered l) (big:1<width a l) (sp:Spaced (2^a) l) (hn:0<n) :
    HasSet (width a l) n (2*width a l) ↔ level a l ∣ n :=
  (binary a).heights (two_needed a) ord big sp hn

theorem last_iff (ord:Ordered (p::l)) (prev:Spaced (2^a) l) :
    (exactFormula (width a (p::l))).factorization p=2 ↔ 2*width a l≤p :=
  (binary a).last ord prev

theorem last_power (ord:Ordered (p::l)) (prev:Spaced (2^a) l)
    (room:l≠[] ∨ 2*2^a≤p^2) :
    (exactFormula (width a (p::l))).factorization p=if 2*width a l≤p then 2 else 3 :=
  (binary a).outer ord prev room

#print axioms minimum
#print axioms all_heights
#print axioms last_iff
#print axioms last_power
end Torus.Stack

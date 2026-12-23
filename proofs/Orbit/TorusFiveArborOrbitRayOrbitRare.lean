import TorusFiveArborOrbitRayOrbitStream
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem tandem (F:∀q∈S,q.Prime) (W:0<w) (N:ℕ):
    ∃y:ℕ,N<y ∧ ∀q∈S,∃j:ℕ,close w y (q^j):=by
  let b₀:=∏q∈S,q
  have B:0<b₀:=prod_pos (fun q U=>(F q U).pos)
  obtain ⟨k,G,H⟩:=matching B W Nat.prime_two.pos N
  refine ⟨2^k,G.trans (Nat.lt_pow_self Nat.prime_two.one_lt),fun q U=>?_⟩
  exact H q (Nat.mem_primeFactors.mpr ⟨F q U,dvd_prod_of_mem _ U,B.ne'⟩)

theorem scales (F:∀q∈S,q.Prime):
    ∃y:ℕ,2<y ∧ ∃j:ℕ→ℕ,∀q∈S,close 1 y (q^(j q+1)):=by
  obtain ⟨y,Y,U⟩:=tandem F Nat.one_pos 2
  have J:∀q∈S,∃j:ℕ,close 1 y (q^(j+1)):=by
    intro q X
    obtain ⟨i,B⟩:=U q X
    cases i with
    | zero=>rw [close,pow_zero] at B;omega
    | succ i=>exact ⟨i,B⟩
  choose! j D using J
  exact ⟨y,Y,j,D⟩

theorem simultaneous (R:2≤r) (F:∀q∈S,Blocked r q):
    ∃y z:ℕ,0<z ∧ ∃j:ℕ→ℕ,∀q∈S,∃u v l:ℕ,Obstruction r y z (q^(j q+1)) u v l:=by
  have U:∀q∈S,q.Prime:=fun q X=>(F q X).1
  obtain ⟨y,Y,j,L⟩:=scales U
  choose! m B using fun q h=>stream R Y (F q h) (L q h)
  obtain ⟨z,Z,G⟩:=tandem U (by omega:0<32*y) (S.sup m)
  refine ⟨y,z,by omega,j,fun q H=>?_⟩
  obtain ⟨i,E⟩:=G q H
  exact B q H z ((le_sup H).trans_lt Z) i E

theorem rare (R:2≤r) (F:∀q∈S,Blocked r q):
    S.card≤(guard r).divisors.card:=by
  obtain ⟨y,z,Z,j,H⟩:=simultaneous R F
  choose! u v l U using H
  apply card_le_card_of_injOn l (fun q h=>(U q h).2.1)
  intro x X w W L
  by_contra D
  have B:¬x∣w^(j w+1):=(F x X).1.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes (F x X).1 (F w W).1).mpr D).pow_right _)
  have E:x^(j x+1)≠w^(j w+1):=by
    intro A
    exact B (by rw [←A];exact dvd_pow_self _ (by omega))
  exact compatible R Z E (U x X) (U w W) L
end Torus.High

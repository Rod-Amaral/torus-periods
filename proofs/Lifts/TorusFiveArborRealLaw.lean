import TorusFiveArborRealOdd
import TorusFiveArborRealEven
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Box Box.Cycle Box.Cycle.Pattern

def Secure (m d:ℕ) :=
  ∀(α:Type) (F:α→Point) (n:ℕ),0<n → Cap m n F → ∀V:Finset α, 2*m≤V.card+d →
    ∀u,Local m u → (pick m u F V).card≤2

def Partitions (m d:ℕ) :=
  ∀(α:Type) (F:α→Point) (n:ℕ),0<n → Cap m n F → ∀V:Finset α, 2*m≤V.card+d →
    Pair m F V

def Restores (m d:ℕ) :=
  ∀(α:Type) (F:α→Point) (n:ℕ),0<n → Cap m n F → ∀V:Finset α, 2*m≤V.card+d →
    FullCount m 2 F V

theorem Partitions.secure (A:Partitions m d):Secure m d:=
  fun _ _ _ N H _ B _ L=>pair_safe (A _ _ _ N H _ B) L

theorem Restores.partitions (hm:0<m) (A:Restores m d) (D:m.primeFactors.card≤2):
    Partitions m d:=fun _ _ _ N H _ B=>((A _ _ _ N H _ B).layers hm D).pair hm

theorem Restores.secure (hm:0<m) (A:Restores m d):Secure m d:=
  fun _ _ _ N H _ B _ L=>(A _ _ _ N H _ B).safe hm L

theorem from_works (hm:0<m) (A:Works m 2 d):Restores m d:=by
  intro α F n _ H V B
  obtain ⟨κ,g,U,W,_,T⟩:=A.finish hm (f:=F) (V:=V) ⟨cap_bound hm H,by rwa [mul_comm]⟩
  exact ⟨κ,g,U,W,T⟩

theorem guaranteed (hp:p.Prime) (ha:0<a) (D:p^a=2 ∨ d<edge p a):Restores (p^a) d:=by
  rcases D with D|D
  · rw [D]
    exact from_works (by decide) (binary 2 d)
  by_cases Q:a=1
  · subst a
    rw [edge_one] at D
    exact from_works (Nat.pow_pos hp.pos) (power_two hp (by omega) _)
  intro α F n _ H V B
  exact complete_split hp (at_power hp (by omega) H (by omega))

theorem necessary (hp:p.Prime) (ha:0<a) (A:Secure (p^a) d):
    p^a=2 ∨ d<edge p a:=by
  by_contra! R
  have P:=hp.two_le.trans (Nat.le_self_pow ha.ne' p)
  obtain ⟨n,N,α,I,F,H,J,u,L,T⟩:=fails hp ha (by omega)
  exact T.not_ge (A α F n N H univ (by rw [card_univ];omega) u L)

theorem power_laws (hp:p.Prime) (ha:0<a) (d:ℕ):
    (Restores (p^a) d ↔ p^a=2 ∨ d<edge p a) ∧
    (Partitions (p^a) d ↔ p^a=2 ∨ d<edge p a) ∧
    (Secure (p^a) d ↔ p^a=2 ∨ d<edge p a):=by
  have M:=Nat.pow_pos hp.pos (n:=a)
  have D:(p^a).primeFactors.card≤2:=by
    simp [Nat.primeFactors_pow _ ha.ne',Nat.Prime.primeFactors hp]
  exact ⟨⟨fun A=>necessary hp ha (A.secure M),guaranteed hp ha⟩,
    ⟨fun A=>necessary hp ha A.secure,fun L=>(guaranteed hp ha L).partitions M D⟩,
    ⟨necessary hp ha,fun L=>(guaranteed hp ha L).secure M⟩⟩

end Genuine

end Torus.Projection.Energy.Fill

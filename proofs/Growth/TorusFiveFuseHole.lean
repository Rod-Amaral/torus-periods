import TorusFiveFuseBudgeted
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

namespace Group
variable (G:Group z a p)

theorem hole (cap:FitsSlots 3 4 4 z) (i j:K) (e:G.slope i j=0):
    ∃s,skips G.e G.f i j s:=by
  obtain ⟨r,R⟩:=G.third4 e
  have E (k l:K) (n:k≠i) (v:G.e k l=G.e i j):G.f k l≠G.f i j+r*(k-i):=by
    intro h
    have H:=G.first4 false n v h
    have T:=exclude cap (G.small i j false) (G.small i j true) R le_rfl (Or.inr rfl)
      (G.small k l false) (G.separate _ _ _ _ _ _ n)
    omega
  refine ⟨r,fun l h=>?_,fun l h=>?_⟩
  · simpa using E _ l (trio i).2.1.symm h
  · simpa [sub_eq_add_neg] using E _ l (trio i).2.2.1.symm h

theorem ledger (cap:FitsSlots 3 4 4 z) :
    Ledger G.e G.f G.slope (bill z a p) (bill z a p 0) :=
  ⟨G.three cap,G.four cap,G.hole cap⟩

theorem every (cap:FitsSlots 3 4 4 z) (nz:r≠0) (hot:9<bill z a p (-r))
    (lots:27≤bill z a p 0) (extra:bill z a p r=0→27<bill z a p 0)
    (v:K) : ∃i j,G.e i j=v:=paints (G.ledger cap) nz hot lots extra v

#print axioms every
end Group

end Torus.Pencil.Fuse

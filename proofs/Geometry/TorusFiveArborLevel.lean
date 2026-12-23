import TorusFiveArborRegister
import TorusFiveWingFocus
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem choices (cap:Plan z B C) (g:d≤B)
    (H:blocks (arr z h i p d)) (B:hits z h i p (d+2)=9):
    Listed (tag z h i p (d+2)):=by
  have W:=full B
  have F:=canPay cap h i p g
  have S:space (arr z h i p d) 3 3:=by
    intro j u L
    have G:=F j u L
    exact ⟨G.1.trans (roomAt_le _ _ _ _ _ _ _),G.2.trans (roomAt_le _ _ _ _ _ _ _)⟩
  obtain ⟨a,b,c,E⟩:=block_code H (fun j=>(W j).le)
  rw [←show span (arr z h i p d)=tag z h i p (d+2) from funext (col_count z h i p d),E]
  rw [E] at W S
  exact full_case a b c W S


structure Level (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ):Prop where
  site : Site 3 4 B z C
  high : 2<B
  funds : Intact 3 4 3 C
  pre : Prefix 3 4 2 z
  base : SameBase z p

theorem Level.fixed (H:Level z B C p) (u:K) (g:d≤2) (n:r≠0):
    fund z C (augment p 2 u) d r=27:=by
  have E:=(hit_all (d:=0) (H.base.fixed 0 0 u) 0 0).of_dvd (pow_dvd_pow _ g)
  rw [account_at H.site.state (lt 0 0 0 0) (g.trans H.high.le) (.inl n) E]
  exact H.funds _ (lt _ _ _ _) _ (by omega) _ n

theorem Level.expense (H:Level z B C p) (u:K):
    paid z C (augment p 2 u) 3=162:=by
  rw [pay_next,pay_next,pay_next,H.fixed _ (by decide) (by decide),H.fixed _ (by decide) (by decide),
    H.fixed _ (by decide) (by decide),H.fixed _ (by decide) (by decide),
    H.fixed _ (by decide) (by decide),H.fixed _ (by decide) (by decide)]
  rfl

theorem Level.rows (H:Level z B C p) (h u:K):
    LegalRows (tokens (counts z h p 2) u) (layout z C h (augment p 2 u) 1):=by
  intro i
  have V:=registerRow H.site (common H.site.ok.lip H.pre h) (by have:=H.high;omega)
    (H.base.fixed h i u)
  unfold roomAt at V
  rw [H.base.charge _ _ _ _ (by decide),H.base.charge _ _ _ _ (by decide),
    H.fixed _ (by decide) (by decide),H.fixed _ (by decide) (by decide)] at V
  exact V

#print axioms Level.rows

end Torus.Pencil.Fuse.Arbor

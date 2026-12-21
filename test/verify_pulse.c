/* The extracted Pulse verifier (dist/LeanVm.c, LeanVm_Verifier_verify) behind one call. The caller's buffers are
 * allocated here once, at the sizes `vscr` states; the flags the scratch predicates require (`all_true`,
 * `all_false`) are set once and kept by every step. The two buffers whose size follows the bytecode (the IV's
 * preimage, the bytecode fold's table) are reallocated when the bytecode's length changes. */

#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#include "LeanVm.c"

#define P_CAP ((size_t)1 << 20)

typedef LeanVm_Field_e fe;

static void *z(size_t n, size_t sz) { return calloc(n ? n : 1, sz); }
static bool *ones(size_t n) { bool *b = z(n, 1); memset(b, 1, n); return b; }

static LeanVm_Verifier_vbufs vb;
static size_t vb_len = (size_t)-1;

static void p_alloc(void) {
  vb.strm = z(P_CAP, sizeof(fe)); vb.cap = P_CAP;
  vb.pm = z(48, 4); vb.widx = z(2048, 8); vb.lv = z(131072, 8); vb.sbb = z(2097152, 1);
  vb.pos = z(256, 8); vb.leaves = z(16384, 8); vb.lvl = z(256, 8); vb.ck = z(256, 8); vb.nk = z(256, 8);
  vb.pk = z(256, 8); vb.nh = z(8192, 1); vb.phh = z(8192, 1); vb.sh = z(8192, 1); vb.paths = z(262144, 1);
  vb.dpair = z(64, 1); vb.dnode = z(32, 1); vb.dbuf2 = z(512, 1);
  vb.st = z(25, 8); vb.meta = z(4, 8); vb.rb = z(256, 1); vb.rh = z(8, 8); vb.rw = z(8, 8);
  vb.pair = z(2, sizeof(fe)); vb.wwords = z(4, 8); vb.dbuf = z(32, 1); vb.node = z(32, 1); vb.buf = z(512, 1);
  vb.ivout = z(32, 1); vb.ivw = z(4, 8);
  vb.ann = z(8, sizeof(fe)); vb.heights = z(6, 4); vb.rows = z(6, 8); vb.kap = z(158, 4); vb.lsz = z(158, 4);
  vb.loff = z(158, 8); vb.com = z(158, 1); vb.vars = z(158, 4); vb.lidx = z(158, 8); vb.z = z(32, sizeof(fe));
  vb.s.cv = z(256, sizeof(fe)); vb.s.cp = z(16384, sizeof(fe)); vb.s.cl = z(256, 4); vb.s.cvc = z(256, 4);
  vb.s.ci = z(256, 8);
  /* WHIR */
  vb.wb.pt = z(30, sizeof(fe)); vb.wb.bpt = z(30, sizeof(fe)); vb.wb.lam = z(5, sizeof(fe));
  vb.wb.oz = z(150, sizeof(fe)); vb.wb.gq = z(1536, 8); vb.wb.ra = z(6, sizeof(fe)); vb.wb.rb = z(6, sizeof(fe));
  vb.wb.hi = z(6, sizeof(fe)); vb.wb.fo = z(64, sizeof(fe)); vb.wb.mle = z(32, sizeof(fe));
  vb.wb.vals = z(5, sizeof(fe)); vb.wb.flags = z(5, 1);
  vb.wb.ks.roots = z(31, 8); vb.wb.ks.invs = z(31, 8); vb.wb.ks.what = z(31, 8); vb.wb.ks.basis = z(128, 8);
  vb.wb.ks.layer = z(30, 8); vb.wb.ks.lanes = z(64, sizeof(fe)); vb.wb.ks.row = z(64, 8);
  /* Keccak and ring switching */
  LeanVm_KeccakGkr_kbuf *k = &vb.kb.k;
  k->lb.prod = z(47, sizeof(fe)); k->lb.pfl = ones(27); k->lb.loc = z(11, sizeof(fe)); k->lb.lfl = z(11, 1);
  k->lb.lvl = z(11, sizeof(fe)); k->lb.eq = z(2048, sizeof(fe)); k->lb.t = z(3, sizeof(fe));
  k->lb.pw = z(24, sizeof(fe)); k->lb.nw = z(1600, sizeof(fe)); k->lb.g = z(1600, sizeof(fe));
  k->lb.cols = z(320, sizeof(fe));
  k->ob.tab = z(4096, sizeof(fe)); k->ob.slot = z(6, sizeof(fe)); k->ob.ofl = z(6, 1); k->ob.ovl = z(6, sizeof(fe));
  k->fb.sg = z(1, sizeof(fe)); k->fb.lp = z(5, sizeof(fe)); k->fb.lanes = z(32, sizeof(fe)); k->fb.p4 = z(4, sizeof(fe));
  k->ib.m16 = z(16, sizeof(fe)); k->ib.low = z(4, sizeof(fe)); k->ib.ifl = z(4, 1); k->ib.ivl = z(4, sizeof(fe));
  k->mu = z(16, sizeof(fe)); k->pt = z(27, sizeof(fe)); k->cw = z(1600, sizeof(fe)); k->npt = z(27, sizeof(fe));
  k->fw = z(1600, sizeof(fe));
  vb.kb.kout = z(36, sizeof(fe)); vb.kb.kin = z(36, sizeof(fe)); vb.kb.ksl = z(64, sizeof(fe));
  vb.kb.rf = z(8, sizeof(fe)); vb.kb.rg = z(8, sizeof(fe)); vb.kb.rimg = z(64, sizeof(fe));
  vb.kb.rpow = z(8, sizeof(fe)); vb.kb.rco = z(64, sizeof(fe)); vb.kb.scales = z(256, sizeof(fe));
  vb.kb.weights = z(256, sizeof(fe)); vb.kb.frob = z(64, sizeof(fe));
  vb.pb.pp = z(64, sizeof(fe)); vb.pb.lcur = z(2, sizeof(fe)); vb.pb.lpt = z(1, sizeof(fe));
  /* The bus and the table sumcheck */
  vb.bb.rb.sizes = z(54, 4); vb.bb.rb.offs = z(54, 8);
  vb.bb.rb.g.vals = z(3, sizeof(fe)); vb.bb.rb.g.pt = z(63, sizeof(fe)); vb.bb.rb.g.x = z(63, sizeof(fe));
  vb.bb.rb.g.flags = ones(63); vb.bb.rb.g.ch = z(12, sizeof(fe)); vb.bb.rb.g.y = z(2, sizeof(fe));
  vb.bb.rb.g.prods = z(3, sizeof(fe));
  vb.bb.rb.wts = z(16, sizeof(fe)); vb.bb.rb.mem = z(2, sizeof(fe)); vb.bb.rb.slot = z(4, sizeof(fe));
  vb.bb.rb.sfl = z(4, 1); vb.bb.rb.svl = z(4, sizeof(fe)); vb.bb.rb.kern = z(16, sizeof(fe));
  vb.bb.tb.tsizes = z(54, 4); vb.bb.tb.toffs = z(54, 8); vb.bb.tb.fp = z(3, sizeof(fe)); vb.bb.tb.prow = z(92, sizeof(fe));
  vb.bb.sb.ch = z(30, sizeof(fe)); vb.bb.sb.tpt = z(30, sizeof(fe)); vb.bb.sb.tfl = z(30, 1);
  vb.bb.sb.tvl = z(30, sizeof(fe)); vb.bb.sb.ev = z(153, sizeof(fe));
  vb.bb.sp = z(34, sizeof(fe)); vb.bb.sel = z(153, sizeof(fe)); vb.bb.tot = z(3, sizeof(fe)); vb.bb.xp = z(5, sizeof(fe));
  vb.ivbuf = NULL; vb.bb.cur = NULL;
}

static void p_size(size_t len) {
  if (vb.strm == NULL) p_alloc();
  if (len == vb_len) return;
  free(vb.ivbuf);
  free(vb.bb.cur);
  vb.ivbuf = z(9 + 8 * len, 1);
  vb.bb.cur = z(len / 2, sizeof(fe));
  vb_len = len;
}

bool p_verify(const uint64_t *words, size_t len, const uint64_t public_input[4], const uint8_t *wire, size_t wlen) {
  p_size(len);
  uint64_t pub[4] = { public_input[0], public_input[1], public_input[2], public_input[3] };
  return LeanVm_Verifier_verify(vb, (uint64_t *)words, len, pub, (uint8_t *)wire, wlen);
}

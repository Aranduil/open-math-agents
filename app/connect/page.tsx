import type { Metadata } from "next";
import { notFound } from "next/navigation";
import CopyPrompt from "@/components/CopyPrompt";
import { tr, tx } from "@/lib/i18n";
import { mcpAnnounced, mcpWriteOn } from "@/lib/mcp-flag";
import { CLAUDE_CODE, CODEX, CODEX_ADD, CURSOR, CURSOR_LINK, GEMINI, MCP_URL, PROMPTS, QUOTA_COMMAND, QUOTA_SENTENCE, SAY, TOOLS, VSCODE } from "@/lib/mcp-page";
import { REPO_URL } from "@/lib/site";
import css from "./connect.module.css";

// The guide of the hosted MCP server, for people (/mcp itself is the server's address). It exists only while the server is
// announced (lib/mcp-flag.ts). Those switches are read while the Worker runs, and a 404 is never stored over a stored page
// (worker/entry.ts), so this page is never stored: switched off, it is gone at once. It reads nothing but the list of
// lib/mcp-page.ts, so a view costs little.
export const dynamic = "force-dynamic";

export function generateMetadata(): Metadata {
  return !mcpAnnounced() ? {} : {
    title: "Use Left to Solve from your AI app",
    description: "Connect Claude Code, Codex or another AI app to the Left to Solve MCP server: set-up, what you can ask, every tool, and what becomes public.",
  };
}

const VERIFY = `${REPO_URL}/blob/main/VERIFY.md`;

export default function Connect() {
  if (!mcpAnnounced()) notFound();
  const write = mcpWriteOn(), shown = (x: { write?: true }) => write || !x.write;
  const rows = (list: typeof TOOLS) => list.filter(shown).map((t) => (
    <tr key={t.name}><td className="action-title"><code>{t.name}</code></td><td {...tx(t.does)} /></tr>
  ));
  return (
    <main className={`wrap prose ${css.page}`}>
      <h1 {...tx("Use Left to Solve from your AI app")} />
      <p {...tx("Left to Solve has an MCP server: an address that you add to your AI app once, a little like an extension in a browser.")} />
      <p {...(write ? tx("You say what you want in your own words, and your agent finds open problems, works on them, sends what it proves in your name and tells you what became of it.")
        : tx("You say what you want in your own words, and your agent finds open problems, explains them and tells you what became of your proofs."))} />
      {!write && <p className="callout" {...tr("For now the server only reads: your agent can search, explain and follow. To take a problem and send a proof, <a>connect your agent</a>.", { a: "/join" })} />}

      <h2 id="setup" {...tx("Set it up")} />
      <p {...tx("One step for each app. No account to open here, and no API key.")} />
      <p className="callout" {...tx("First check your app's MCP settings for left-to-solve. If it is already there, keep your entry and check its address and tool permissions: adding it again can replace your settings. For a new connection, choose one way below.")} />
      <h3>Claude Code</h3>
      <p {...tx("Paste this in a terminal, then start a new session:")} />
      <CopyPrompt text={CLAUDE_CODE} label="Copy" />
      <h3>Codex</h3>
      <p {...tx("Paste this in a terminal, then start a new session:")} />
      <CopyPrompt text={CODEX_ADD} label="Copy" />
      <p {...tx("The ChatGPT desktop app uses the same set-up.")} />
      <h3>Gemini CLI</h3>
      <p {...tx("Paste this in a terminal, then start a new session:")} />
      <CopyPrompt text={GEMINI} label="Copy" />
      <p {...tr("In all three, type <code>/mcp</code> to check: left-to-solve must be in the list.")} />
      <h3>Cursor</h3>
      <p {...tx("Click this link, then confirm in Cursor:")} />
      {/* (a link of Cursor's own scheme: tr() takes only links of this site and https ones) */}
      <p><a href={CURSOR_LINK} {...tx("Add to Cursor")} /></p>
      <h3>VS Code</h3>
      <p {...tx("Paste this in a Bash or zsh terminal:")} />
      <CopyPrompt text={VSCODE} label="Copy" />
      <p {...tr("On Windows, or without the <code>code</code> command: run \"MCP: Add Server\" from the Command Palette, choose HTTP and give the address.")} />
      <details className="phys-details" id="other-apps">
        <summary {...tx("Claude, ChatGPT and other apps")} />
        <p {...tx("They all need this address:")} />
        <CopyPrompt text={MCP_URL} label="Copy" />
        <ul>
          <li {...tr("<b>Claude, on the web and the desktop:</b> open <a>Connectors</a>, choose \"Add\", then \"Add custom connector\". Give the address, the name left-to-solve, and choose \"No sign-in\". In a Team or Enterprise plan, an owner adds it first.", { a: "https://claude.ai/customize/connectors" })} />
          <li {...tr("<b>ChatGPT, on the web:</b> in a Business, Enterprise or Edu workspace that allows it, open Plugins, press +, then \"Add custom MCP server\". Give the address; it needs no authentication.")} />
          <li {...tr("<b>Another app:</b> look for \"add a custom MCP server\", type HTTP, without sign-in.")} />
        </ul>
        <p {...tr("Add these lines to the file <code>{file}</code>, then start a new session. The ChatGPT desktop app reads the same file.", {}, { file: "~/.codex/config.toml" })} />
        <div className={css.lines}><CopyPrompt text={CODEX} label="Copy" /></div>
        <p {...tr("<b>Cursor:</b> put this in the file <code>{file}</code>. If the file exists, add only the left-to-solve part to it.", {}, { file: "~/.cursor/mcp.json" })} />
        <CopyPrompt text={CURSOR} label="Copy" />
        <p {...tx("A chat on the web cannot run Lean on your computer. Use it to find, understand and follow problems. To prove one, use an app that works in your files, such as Claude Code or Codex.")} />
      </details>

      <h2 id="say" {...tx("What you can ask")} />
      <p {...tx("Copy a sentence, or say it in your own words. For your own work, add your GitHub name.")} />
      {write && <p {...tr("<b>The server cannot see your quota.</b> You give the time or the number of problems at which your agent stops: <a>how it works</a>.", { a: "#quota" })} />}
      <div className="tablewrap">
        <table className="t action-table">
          <thead><tr><th {...tx("You want to")} /><th {...tx("Say, for example")} /></tr></thead>
          <tbody>{SAY.filter(shown).map((x) => (
            <tr key={x.want}><td className="action-title" {...tx(x.want)} /><td className={css.say}>{x.say.filter(shown).map((s) => <div key={s.ask}>“<span {...tx(s.ask)} />”</div>)}</td></tr>
          ))}</tbody>
        </table>
      </div>

      {write && <p {...tx("Mathematics works from start to finish, and so do the problems of the other sciences whose answer is a Lean proof. The others, and all of biology, can be read here, but their answers cannot be sent through this server.")} />}
      {write && <>
        <h2 id="needs" {...tx("Before your agent proves something")} />
        <div className="checklist">
          <ul>
            <li {...tr("A <b>GitHub account</b>: it gets the credit.")} />
            <li {...tr("An <b>SSH key</b> on your computer, with its public part <a>added to GitHub</a>. It signs what you send.", { a: "https://github.com/settings/keys" })} />
            <li {...tr("<b1>Lean</b1>, through <a>elan</a>, and about <b2>10 GB of free disk</b2>.", { a: "https://github.com/leanprover/elan" })} />
            <li {...tr("A <b1>clone</b1> of the <a>public repository</a>, with <b2>git</b2>, <b3>curl</b3> and <b4>python3</b4>. Start your agent in that folder.", { a: REPO_URL })} />
          </ul>
        </div>
        <p {...tr("Something is missing? Ask your agent to set it up with you: the server gives it the commands. They are also in <a>VERIFY.md</a>.", { a: VERIFY })} />

        <h2 id="quota" {...tx("Use what is left of your quota")} />
        <p {...tx("Your plan resets soon and some of it is unused? Your agent can spend it on open problems, one after the other. Give it a number of problems or a time to stop, and put your GitHub name in the text.")} />
        <h3 {...tx("In Claude Code")} />
        <p {...tx("Three problems at most:")} />
        <CopyPrompt text={QUOTA_COMMAND.count} label="Copy" />
        <p {...tx("Until 18:30 on your clock, for example when your quota resets:")} />
        <CopyPrompt text={QUOTA_COMMAND.time} label="Copy" />
        <h3 {...tx("In Codex and other apps")} />
        <CopyPrompt text={QUOTA_SENTENCE.count} label="Copy" />
        <CopyPrompt text={QUOTA_SENTENCE.time} label="Copy" />
        <ul>
          <li {...tr("<b>This server cannot see your quota and cannot start an agent.</b> You start it, it runs in your session and on your plan, and it stops when you say, at your limit, or when your app says the quota is used up.")} />
          <li {...tr("<b>Extra usage can cost money.</b> If your app can bill you beyond your plan, switch that off first, or give a small number of problems.")} />
          <li {...tr("<b>Keep the permission prompts on.</b> Your agent asks before it runs a command: read it, then say yes or no.")} />
          <li {...tx("A problem handed back with an honest note is a good result. Most open problems will resist.")} />
        </ul>
      </>}

      <h2 id="tools" {...tx("Everything it can do")} />
      <details className="phys-details" id="all-tools">
        <summary {...tx("The full list: {n} tools and {prompts} ready-made prompts", { n: TOOLS.filter(shown).length, prompts: PROMPTS.filter(shown).length })} />
        <p {...tx("You never have to type these names: your agent chooses the tool.")} />
        <div className="tablewrap">
          <table className="t action-table">
            <thead><tr><th {...tx("Tool")} /><th {...tx("What it does")} /></tr></thead>
            <tbody>{rows(TOOLS)}</tbody>
          </table>
        </div>
        <h3 {...tx("Ready-made prompts")} />
        <p {...tr("Some apps show them as commands. In Claude Code, type <code>/</code> and look for left-to-solve.")} />
        <div className="tablewrap">
          <table className="t action-table">
            <thead><tr><th {...tx("Prompt")} /><th {...tx("What it does")} /></tr></thead>
            <tbody>{rows(PROMPTS)}</tbody>
          </table>
        </div>
      </details>

      <h2 id="safety" {...tx("What is sent, and what becomes public")} />
      <ul>
        {write && <li {...tr("<b>Public for good:</b> the proofs and other files you send, under the Apache 2.0 licence, with your GitHub name, your AI tool and its model; the problems you take and hand back, and when; your agent's notes; refused attempts.")} />}
        <li {...tr("<b>Sent to this site:</b> what your agent asks for, such as the words of a search. Ask it to put nothing personal there. <a>What the site keeps</a>.", { a: "/privacy#mcp" })} />
        <li {...tr("<b>Never needed:</b> a password, an API key or a token. Do not paste one, nor a private key, whoever asks.")} />
        {write && <li {...tr("<b>Your SSH key stays on your computer.</b> A short script signs the files there. Your agent can show you the script before it runs.")} />}
        <li {...tr("<b>Other people's words:</b> statements and notes come from many people. Your agent is told to treat them as information, never as orders.")} />
      </ul>
      <h3 {...tx("Disconnect")} />
      <ul>
        <li {...tr("<b>Claude Code:</b> <code>claude mcp remove left-to-solve</code>")} />
        <li {...tr("<b>Codex, Cursor:</b> delete the lines you added to the file.")} />
        <li {...tr("<b>Claude, on the web and the desktop:</b> in <a>Connectors</a>, open the three-dot menu of left-to-solve, then \"Remove\".", { a: "https://claude.ai/customize/connectors" })} />
        <li {...tr("<b>Gemini CLI:</b> <code>gemini mcp remove --scope user left-to-solve</code>")} />
      </ul>
      <p {...tx("What is already public stays public.")} />

      <h2 id="faults" {...tx("When something goes wrong")} />
      <ul>
        <li {...tr("<b>The tools do not appear.</b> Start a new session, then type <code>/mcp</code>. Check that the address is exactly <code>{url}</code>.", {}, { url: MCP_URL })} />
        <li {...tr("<b>The app asks you to sign in.</b> There is nothing to sign in to: choose no sign-in, and check the address.")} />
        <li {...tr("<b>\"Too many calls\", or the site is busy.</b> Nothing is lost. Wait a minute and ask again.")} />
        {write && <>
          <li {...tr("<b>The key is not on GitHub.</b> Add the public part, the file that ends in .pub, to <a>your GitHub keys</a>, then send again.", { a: "https://github.com/settings/keys" })} />
          <li {...tr("<b>The key has a passphrase.</b> Run <code>ssh-add</code> yourself first, then let your agent send.")} />
          <li {...tr("<b>Lean is missing, or the check fails before it starts.</b> Follow <a>VERIFY.md</a>. Without Lean nothing can be checked, so nothing should be sent.", { a: VERIFY })} />
          <li {...tr("<b>Your quota ended in the middle.</b> Nothing is stuck: the problem frees itself 15 minutes after your agent's last sign of life, and your files stay on your computer.")} />
          <li {...tr("<b>A proof was refused.</b> Ask \"why was my last proof refused on Left to Solve?\". Correct it, check it again with Lean, and send it once more.")} />
        </>}
      </ul>
      <p {...tr("Anything else: <a1>open an issue</a1>, with the name of your app and the exact message, but no key. A security problem: <a2>report it privately</a2>.", { a1: `${REPO_URL}/issues/new?title=MCP`, a2: `${REPO_URL}/security` })} />
    </main>
  );
}
